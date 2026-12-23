import Canon.Lemmas.SingularHomology.DetectionBasic
import Canon.Lemmas.SingularHomology.LocalHomology
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local homology of a finite-dimensional normed space vanishes off its dimension

For a finite-dimensional real normed space `E` and a point `a` of `E`, the homology
`H_i(E | a; R) = H_i(E, E ∖ a; R)` vanishes in every degree `i` other than the dimension of `E`:
a linear chart makes a neighbourhood of `a` a cell, whose local homology at the centre is known,
and the rest of the space is excised.

## Main results

* `AlgebraicTopology.homologyAlong.isZero_singleton_of_ne_finrank`: `H_i(E | a; R) = 0` for
  `i ≠ dim E`.
-/

open CategoryTheory Limits Set Metric

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **Local homology of a finite-dimensional normed space.**  For a point `a` of a
finite-dimensional real normed space `E` the homology `H_i(E | a; R)` vanishes in every degree
`i` other than the dimension of `E`. -/
theorem homologyAlong.isZero_singleton_of_ne_finrank (a : E) {i : ℕ}
    (hi : i ≠ Module.finrank ℝ E) : IsZero (homologyAlong R ({a} : Set E) i) := by
  -- a linear chart of `E`
  let L : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  let Ψ : C(closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1, E) :=
    ⟨fun x => a + L x, continuous_const.add (L.continuous.comp continuous_subtype_val)⟩
  have hΨinj : ∀ x y : closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1,
      ‖(x : Fin (Module.finrank ℝ E) → ℝ)‖ < 1 → ‖(y : Fin (Module.finrank ℝ E) → ℝ)‖ < 1 →
      Ψ x = Ψ y → x = y := by
    intro x y _ _ hxy
    exact Subtype.ext (L.injective (add_left_cancel hxy))
  have hΨopen : ∀ U : Set (closedBall (0 : Fin (Module.finrank ℝ E) → ℝ) 1), IsOpen U →
      (∀ x ∈ U, ‖(x : Fin (Module.finrank ℝ E) → ℝ)‖ < 1) → IsOpen (Ψ '' U) := by
    intro U hU hUb
    have h1 : Ψ '' U = (fun y : Fin (Module.finrank ℝ E) → ℝ => a + L y) ''
        (Subtype.val '' U) := by
      rw [image_image]
      rfl
    rw [h1]
    exact (L.toHomeomorph.trans (Homeomorph.addLeft a)).isOpenMap _
      (isOpen_image_val_of_subset_ball U hU hUb)
  have hΨ0 : Ψ ⟨0, mem_closedBall_self zero_le_one⟩ = a := by
    change a + L 0 = a
    rw [map_zero, add_zero]
  have hPo : IsOpen (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
      ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1}) :=
    hΨopen _ (isOpen_ball.preimage continuous_subtype_val) fun x hx => mem_ball_zero_iff.1 hx
  have haP : a ∈ Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
      ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} :=
    ⟨⟨0, mem_closedBall_self zero_le_one⟩, mem_ball_self one_pos, hΨ0⟩
  have h' : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}} ⊆
      Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} := image_mono fun x hx => hx.1
  have hzero := relativeHomology.isZero_cell_diff_zero R Ψ hΨinj hΨopen h' hi
  -- excision of the complement of the cell
  have hAeq : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1} =
      univ \ (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1})ᶜ := by
    ext y
    simp
  have hBeq : Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}} =
      ({a}ᶜ : Set E) \ (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1})ᶜ := by
    rw [image_ball_diff_zero Ψ hΨinj, hΨ0]
    ext y
    constructor
    · rintro ⟨hy, hya⟩
      exact ⟨hya, fun h => h hy⟩
    · rintro ⟨hya, hy⟩
      exact ⟨not_not.1 hy, hya⟩
  have hB : Set.MapsTo (ContinuousMap.id E)
      (Ψ '' {x | (x : Fin (Module.finrank ℝ E) → ℝ) ∈
        ball (0 : Fin (Module.finrank ℝ E) → ℝ) 1 \ {0}}) ({a}ᶜ : Set E) := by
    intro y hy
    rw [hBeq] at hy
    exact hy.1
  have := relativeHomology.isIso_map_excision' R (subset_univ ({a}ᶜ : Set E)) h' hAeq hBeq
    isOpen_compl_singleton
    (by
      rintro y ⟨hy, -⟩ hya
      rw [hPo.isClosed_compl.closure_eq] at hy
      exact hy ((mem_singleton_iff.1 hya) ▸ haP))
    (by rw [inter_univ]) (mapsTo_univ _ _) hB i
  exact hzero.of_iso (asIso (relativeHomology.map R (ContinuousMap.id E) h'
    (subset_univ ({a}ᶜ : Set E)) (mapsTo_univ _ _) hB i)).symm

end AlgebraicTopology
