/-
Complex structures of the linearised monopole equations which are multiplications.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VectorStructures
import Canon.Lemmas.SeibergWitten.VortexSurface.SwitchedLine

/-!
# Unit vector fields give complex structures

In terms of quaternions the symbol of the linearised monopole equations multiplies from the left. So
the multiplication by a unit vector field from the right is a complex structure.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isTurnStructure`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Manifold MonopoleFloer WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot SeibergWitten SeibergWitten.VortexSurface

/-- A quaternion as a function and a one-form. -/
private def quaternionForm (q : ℍ[ℝ]) : WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) :=
  toLp 2 (-q.re, toLp 2 ![q.imI, q.imJ, q.imK])

/-- The product of quaternions in terms of forms. -/
private theorem sliceProduct_quaternionForm (q : ℍ[ℝ]) (w : Fin 3 → ℝ) :
    sliceProduct ℝ (toLp 2 w) (quaternionForm q) = quaternionForm (-(q * imQ w)) := by
  have h1 : fieldForm (toLp 2 w) = toLp 2 ![0, w 0, w 1, w 2] :=
    PiLp.ext fun i => by fin_cases i <;> rfl
  have h2 (q : ℍ[ℝ]) : quaternionForm q =
      (consForm 3 ℝ).symm (toLp 2 ![-q.re, q.imI, q.imJ, q.imK]) := rfl
  rw [h2, h2, sliceProduct_symm, h1]
  refine congrArg _ (PiLp.ext fun i => ?_)
  rw [formProduct_apply]
  fin_cases i <;> simp [productMatrix, Fin.sum_univ_four, symbolMatrix, imQ_re, imQ_imI, imQ_imJ,
    imQ_imK] <;> ring

variable {D : SliceDatum}

/-- **Unit vector fields** give complex structures which are multiplications. -/
theorem exists_isTurnStructure {v : D.Slice → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) :
    ∃ G, IsComplexField D.pairs slicePairSymbol (structureOf G) ∧ D.IsTurnStructure G v := by
  have h1 : (MetricBundle.trivial D.metric ℝ).forms.IsSmooth fun y => toLp 2 (v y) := by
    have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (2 : ℝ) • v y :=
      (contDiff_const_smul (2 : ℝ)).contMDiff.comp hv
    have h3 : IsSmoothExtended (Y := D.Slice) (0, fun y => (2 : ℝ) • v y, 0) :=
      ⟨contMDiff_const, h2, contMDiff_const⟩
    have h4 := (MetricBundle.isSmooth_prod.1 (MetricBundle.isSmooth_prod.1
      (D.isSmooth_toSection h3)).1).2
    refine (funext fun y => PiLp.ext fun k => ?_ : (fun y => toLp 2 (v y)) = _) ▸ h4
    simp [toSection]
  have h2 (y : D.Slice) : ‖toLp 2 (v y)‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2, one_pow, ← hv1 y]
    exact Finset.sum_congr rfl fun k _ => (sq_abs _).trans (sq _)
  refine ⟨_, isComplexField_sliceProduct h1 h2, fun V p => ?_⟩
  have h3 (V : ℝ → D.Slice → SpinorPair) : slicePair (D.quaternionPath V p) =
      toLp 2 (quaternionForm (V p.1 p.2).fst, toSpinor D.isLocalFrameOn D.contMDiff_field
        D.field_ne_zero (fun y => (V p.1 y).snd) p.2) := by
    rw [quaternionPath, slicePair_pathEquiv]
    refine ofLp_injective 2 (Prod.ext (ofLp_injective 2 (Prod.ext rfl (PiLp.ext fun i => ?_))) rfl)
    fin_cases i <;> simp [toSection, extendedSection, quaternionForm]
  have h4 : phase Complex.I (toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
      (fun y => (V p.1 y).snd) p.2) = toSpinor D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
        (fun y => -((V p.1 y).snd * imQ (direction D.isLocalFrameOn D.field y))) p.2 := by
    rw [phase_toSpinor]
    congr 1
    funext y
    simp [spinorSMul]
  rw [h3, h3]
  exact ofLp_injective 2 (Prod.ext (sliceProduct_quaternionForm _ _) h4)

end FurtherProofs.MonopoleKnot.SliceDatum
