/-
The splitting of the coordinates of a tuple into orbit, slice and relator coordinates.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Splitting coordinates

A bijection of index sets splits the coordinates of a tuple of vectors into three vectors, by a
linear map that preserves the Lebesgue measure.

## Main statements

* `WittenVolume.measurePreserving_coordSplit`: the measure is preserved.
-/

open MeasureTheory

namespace WittenVolume

variable {I ν κ : Type*} [Fintype I] [Fintype ν] [Fintype κ]

/-- The splitting of the coordinates of a tuple of vectors along a bijection of index sets. -/
noncomputable def coordSplit (e : (ν ⊕ κ) ⊕ ν ≃ I × ν) :
    (I → ν → ℝ) ≃L[ℝ] (ν → ℝ) × (κ → ℝ) × (ν → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (fun c => v (e (.inl (.inl c))).1 (e (.inl (.inl c))).2,
        fun c => v (e (.inl (.inr c))).1 (e (.inl (.inr c))).2,
        fun c => v (e (.inr c)).1 (e (.inr c)).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p i c => Sum.elim (Sum.elim p.1 p.2.1) p.2.2 (e.symm (i, c))
      left_inv := fun v => by
        funext i c
        obtain ⟨q, hq⟩ := e.surjective (i, c)
        show Sum.elim (Sum.elim _ _) _ (e.symm (i, c)) = v i c
        rw [← hq, e.symm_apply_apply]
        rcases q with (q | q) | q <;> simp [hq]
      right_inv := fun p => by simp }

omit [Fintype κ] in
/-- The value of the inverse of the splitting at an index. -/
theorem coordSplit_symm_apply (e : (ν ⊕ κ) ⊕ ν ≃ I × ν) (p : (ν → ℝ) × (κ → ℝ) × (ν → ℝ))
    (i : I) (c : ν) :
    (coordSplit e).symm p i c = Sum.elim (Sum.elim p.1 p.2.1) p.2.2 (e.symm (i, c)) :=
  rfl

/-- Uncurrying preserves the Lebesgue measure. -/
theorem measurePreserving_uncurry :
    MeasurePreserving (MeasurableEquiv.curry I ν ℝ).symm volume volume := by
  refine ⟨(MeasurableEquiv.measurable _), ?_⟩
  refine (Measure.pi_eq (μ := fun _ : I × ν => (volume : Measure ℝ)) fun s hs => ?_).symm
  rw [Measure.map_apply (MeasurableEquiv.measurable _) (MeasurableSet.univ_pi hs)]
  have h : (MeasurableEquiv.curry I ν ℝ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun i => Set.univ.pi fun c => s (i, c) := by
    ext v
    simp [MeasurableEquiv.curry, Function.uncurry, Prod.forall]
  rw [h, volume_pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ => volume_pi_pi _

/-- The splitting preserves the Lebesgue measure. -/
theorem measurePreserving_coordSplit (e : (ν ⊕ κ) ⊕ ν ≃ I × ν) :
    MeasurePreserving (coordSplit e) volume volume := by
  have h₁ := (volume_measurePreserving_piCongrLeft (fun _ : I × ν => ℝ) e).symm
  have h₂ := volume_measurePreserving_sumPiEquivProdPi (fun _ : (ν ⊕ κ) ⊕ ν => ℝ)
  have h₃ := volume_measurePreserving_sumPiEquivProdPi (fun _ : ν ⊕ κ => ℝ)
  have h₄ := h₃.prod (MeasurePreserving.id (volume : Measure (ν → ℝ)))
  have h₅ := (measurePreserving_prodAssoc (volume : Measure (ν → ℝ)) (volume : Measure (κ → ℝ))
    (volume : Measure (ν → ℝ)))
  have := h₅.comp (h₄.comp (h₂.comp (h₁.comp (measurePreserving_uncurry (I := I) (ν := ν)))))
  exact this

end WittenVolume
