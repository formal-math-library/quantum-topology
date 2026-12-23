/-
The right invariant derivative of a map to the unit quaternions is its right Maurer–Cartan form.
-/
import Canon.Lemmas.Links3.LieGroup.MaurerCartan
import Canon.Lemmas.SeibergWitten.SpinorConjugation

/-!
# The right invariant derivative of a map to the unit quaternions

`SeibergWitten.mulFrameVec e g i` is the vector of `(e i g) * star g`; the official
`Published3.pullbackRightMaurerCartan` is the one-form `dg g⁻¹` of a map to a Lie group.  For a map
to the unit quaternions, as a map to the invertible ones, the first is the value of the second on
the frame.

## Main result

* `Published3.Links.imQ_mulFrameVec`
-/

open Quaternion SeibergWitten
open scoped Manifold ContDiff

namespace Published3.Links

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The right invariant derivative.**  For a smooth map to the unit quaternions the vector
`mulFrameVec e g i`, as an imaginary quaternion, is the value of `dg g⁻¹` on the field `e i`. -/
theorem imQ_mulFrameVec {g : M → ℍ[ℝ]ˣ} (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g)
    (hg1 : ∀ x, normSq (g x : ℍ[ℝ]) = 1) (i : Fin 3) (x : M) :
    imQ (mulFrameVec e (fun y => (g y : ℍ[ℝ])) i x) =
      pullbackRightMaurerCartan I 𝓘(ℝ, ℍ[ℝ]) g x ![e i x] := by
  rw [pullbackRightMaurerCartan_units_apply (hg.mdifferentiableAt (by simp)),
    Units.eq_mul_inv_iff_mul_eq]
  exact (frameDeriv_eq_imQ_mulFrameVec_mul (Units.contMDiff_val.comp hg) hg1 i x).symm

end Published3.Links
