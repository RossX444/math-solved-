import Mathlib

theorem cub_cubes (a b : ℝ) : a ^ 3 - b ^ 3 = (a-b) * (a ^ 2 + a * b + b ^ 2) := by
 calc
  a ^ 3 - b ^ 3 = a * a ^ 2 - b * b ^ 2 := by ring
  _ = a * a ^ 2 - b * b ^ 2 + 0 + 0 := by ring
  _ = a * a ^ 2 - b * b ^ 2 + (a ^ 2) * b - (a ^ 2) * b + a * b ^ 2 - a * b ^ 2 := by ring
  _ = (a * a ^ 2 - a * b ^ 2) + (a ^ 2 * b - b * b ^ 2) + (a * b ^ 2 - b * a ^ 2) := by ring
  _ = a * (a ^ 2 - b ^ 2) + b * (a ^ 2 - b ^ 2) - a * b * (a - b) := by ring
  _ = a * (a + b)*(a - b) + b * (a + b)*(a - b) - a * b * (a - b) := by ring
  _ = (a - b) * (a * (a + b) + b * (a + b) - a * b) := by ring
  _ = (a - b)* ( a ^ 2 + a * b + a * b + b ^ 2 - a * b ) := by ring
  _ = (a - b) * ( a ^ 2 + a * b + b ^ 2) := by ring

theorem cub_cubes2 (a b : ℝ) : (a - b) * (a ^ 2 + a * b + b ^ 2) = a ^ 3 - b ^ 3:= by
  calc
  (a - b) * (a ^ 2 + a * b + b ^ 2) = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  _ = (a ^ 3 + b * a ^ 2 + a * b ^ 2 - b * a ^ 2 - a * b ^ 2 -b ^ 3) := by ring
  _ = a ^ 3 - b ^ 3:= by ring
