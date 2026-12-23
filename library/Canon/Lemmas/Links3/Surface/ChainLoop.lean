import Canon.Lemmas.Braid.BlockSum
import Canon.Lemmas.Links3.Surface.BoundaryAut

/-!
# The loops that join neighbouring handles

The loop `chainLoop k` runs through the handles `k` and `k + 1` of a surface with one boundary
circle. A twist about it is given on the standard generators by `chainImage k y`, where `y` is a
power of the loop. It fixes the loop and the boundary word.
-/

open FreeGroup (of)

open commutatorElement

namespace Published3.BoundaryAut

variable {g : ℕ}

/-- The loop `b_k a_k⁻¹ b_k⁻¹ a_{k+1}`, which runs through the handles `k` and `k + 1`. -/
def chainLoop (k : Fin (g - 1)) : FreeGroup (Fin g × Fin 2) :=
  of (⟨k, by omega⟩, 1) * (of (⟨k, by omega⟩, 0))⁻¹ * (of (⟨k, by omega⟩, 1))⁻¹ *
    of (⟨k + 1, by omega⟩, 0)

/-- The images of the generators under a twist about the loop `chainLoop k`, where `y` is a power of
this loop: `b_k ↦ y b_k`, `a_{k+1} ↦ y a_{k+1} y⁻¹` and `b_{k+1} ↦ b_{k+1} y⁻¹`. -/
def chainImage (k : Fin (g - 1)) (y : FreeGroup (Fin g × Fin 2)) (x : Fin g × Fin 2) :
    FreeGroup (Fin g × Fin 2) :=
  if x = (⟨k, by omega⟩, 1) then y * of x
  else if x = (⟨k + 1, by omega⟩, 0) then y * of x * y⁻¹
  else if x = (⟨k + 1, by omega⟩, 1) then of x * y⁻¹
  else of x

/-- The two handles of a chain loop are different. -/
theorem chain_ne (k : Fin (g - 1)) : (⟨k, by omega⟩ : Fin g) ≠ ⟨k + 1, by omega⟩ :=
  Fin.ne_of_val_ne (by simp)

/-- The twist fixes the loop. -/
theorem lift_chainImage_chainLoop (k : Fin (g - 1)) {y : FreeGroup (Fin g × Fin 2)}
    (hy : Commute y (chainLoop k)) :
    FreeGroup.lift (chainImage k y) (chainLoop k) = chainLoop k := by
  have h : FreeGroup.lift (chainImage k y) (chainLoop k) = y * chainLoop k * y⁻¹ := by
    simp only [chainLoop, map_mul, map_inv, FreeGroup.lift_apply_of, chainImage]
    simp [chain_ne k, (chain_ne k).symm, mul_assoc]
  rw [h, hy.eq, mul_inv_cancel_right]

/-- The twist by a power of the loop is inverse to that by the inverse power. -/
theorem lift_chainImage (k : Fin (g - 1)) {y : FreeGroup (Fin g × Fin 2)}
    (hy : FreeGroup.lift (chainImage k y) y = y) (x : Fin g × Fin 2) :
    FreeGroup.lift (chainImage k y) (chainImage k y⁻¹ x) = of x := by
  rw [chainImage, inv_inv]
  split_ifs with h1 h2 h3
  · rw [map_mul, map_inv, hy, FreeGroup.lift_apply_of, chainImage, if_pos h1, inv_mul_cancel_left]
  · rw [map_mul, map_mul, map_inv, hy, FreeGroup.lift_apply_of, chainImage, if_neg h1, if_pos h2]
    group
  · rw [map_mul, hy, FreeGroup.lift_apply_of, chainImage, if_neg h1, if_neg h2, if_pos h3,
      inv_mul_cancel_right]
  · rw [FreeGroup.lift_apply_of, chainImage, if_neg h1, if_neg h2, if_neg h3]

/-- The twist keeps the product of the commutators. -/
theorem prod_chainImage (k : Fin (g - 1)) {y : FreeGroup (Fin g × Fin 2)}
    (hy : Commute y (chainLoop k)) :
    (List.ofFn fun i : Fin g => ⁅chainImage k y (i, 0), chainImage k y (i, 1)⁆).prod =
      (List.ofFn fun i : Fin g => ⁅of (i, (0 : Fin 2)), of (i, 1)⁆).prod := by
  refine Braid.prod_ofFn_eq_of_mul_eq k.val (by omega) _ _ (fun i h₀ h₁ => ?_) ?_
  · simp [chainImage, Fin.ext_iff, h₀, h₁]
  · have h (a b c d : FreeGroup (Fin g × Fin 2)) (h : y * (b * a⁻¹ * b⁻¹ * c) * y⁻¹ =
        b * a⁻¹ * b⁻¹ * c) : ⁅a, y * b⁆ * ⁅y * c * y⁻¹, d * y⁻¹⁆ = ⁅a, b⁆ * ⁅c, d⁆ :=
      calc ⁅a, y * b⁆ * ⁅y * c * y⁻¹, d * y⁻¹⁆
          = a * (y * (b * a⁻¹ * b⁻¹ * c) * y⁻¹) * (d * c⁻¹ * d⁻¹) := by
            simp only [commutatorElement_def]; group
        _ = ⁅a, b⁆ * ⁅c, d⁆ := by rw [h]; simp only [commutatorElement_def]; group
    have h' := h _ _ _ (of (⟨k + 1, by omega⟩, 1)) (by
      rw [show _ * _ * _ * _ = chainLoop k from rfl, hy.eq, mul_inv_cancel_right])
    simpa [chainImage, chain_ne k, (chain_ne k).symm] using h'

end Published3.BoundaryAut
