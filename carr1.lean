import Mathlib

theorem diff_of_squares (a b : ℝ) : a ^ 2 - b ^ 2 = (a-b) * (a+b) := by
  calc
    a ^ 2 - b ^ 2 = a ^ 2 - b ^ 2 + 0 := by ring
    a ^ 2 - b ^ 2 + 0 = a ^ 2 - b ^ 2 + a * b - a * b := by ring
    a ^ 2 - b ^ 2 + a * b - a * b = a * (a + b) - b * (a + b) := by ring
    a * (a + b) - b * (a + b) = (a - b)*(a + b) := by ring

theorem diff (a b : ℝ) : (a - b) * (a + b) = a ^ 2 - b ^ 2 := by
  calc
   (a - b) * (a + b) = a * a - b * a + a * b - b * b := by ring
   a * a - b * a + a * b - b * b = a * a - b * b := by ring
   a * a - b * b = a ^ 2 - b ^ 2 := by ring
