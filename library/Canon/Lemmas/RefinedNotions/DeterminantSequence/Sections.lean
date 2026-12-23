/-
The product of sections over composite surfaces is the determinant of a Mayer–Vietoris sequence.
-/
import Canon.Lemmas.RefinedNotions.DeterminantSequence.Uniqueness
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Products

/-!
# Products of sections and the Mayer–Vietoris sequence

## Main statements

* `RefinedNotions.DeterminantSequence.isGlued_iff_isMayerVietoris`: sections over composite surfaces
  are multiplied by the determinant of the Mayer–Vietoris sequence.
-/

open ChainFactorization StatementNotions.OpenModuli TwistedSimplex
open scoped TensorProduct

universe u

namespace RefinedNotions.DeterminantSequence

variable {L K : Type u} [CommRing K] {d e e' e'' : ℤ} {n : ℕ} {α β γ : OpenBoundary L}
  {x : TwistedSimplex (det K d α β) n e} {y : TwistedSimplex (det K d β γ) n e'}
  {z : TwistedSimplex (det K d α γ) n e''} {i : ExtendedSimplex n → x.1.carrier → z.1.carrier}
  {j : ExtendedSimplex n → y.1.carrier → z.1.carrier}

/-- The simplex `z` of composite surfaces is glued from `x` and `y` if its section is the image of
the product of theirs under the isomorphism that the Mayer–Vietoris sequence gives. -/
theorem isGlued_iff_isMayerVietoris (h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j) :
    IsGlued x y z i j ↔ ∃ φ, IsMayerVietoris (isPairGluing_composite h) (isPairGluing_part h) φ ∧
      φ ((y.2 : y.1.detSections K d e').1 ⊗ₜ (x.2 : x.1.detSections K d e).1) =
        (z.2 : z.1.detSections K d e'').1 := by
  refine ⟨fun H => ⟨_, isMayerVietoris_composite K d h, ?_⟩, fun H => H.elim fun φ hφ =>
    .composite h ((LinearEquiv.congr_fun ((isMayerVietoris_iff h).1 hφ.1) _).symm.trans hφ.2)⟩
  exact x.exists_line_eq.elim fun _ ho => ho.elim fun _ hr => y.exists_line_eq.elim fun _ ho' =>
    ho'.elim fun _ hr' => (exists_line_eq_of_glues H.glues hr hr').elim fun _ H' =>
      z.1.relativeEquiv.injective ((h.relativeEquiv_lineEquiv H'.1 hr hr').trans H'.2.symm)

end RefinedNotions.DeterminantSequence
