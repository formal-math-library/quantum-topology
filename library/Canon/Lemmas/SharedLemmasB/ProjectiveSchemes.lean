import Canon.AlgebraicGeometry.CautisKamnitzer.Variety
import Canon.ClassicalLanglands.IndScheme

/-!
# Projective schemes over the complex numbers

A scheme over the complex numbers is projective, `AlgebraicGeometry.IsProjectiveOverComplex`, when
its structure morphism is projective relative to the base,
`AlgebraicGeometry.IsProjectiveOver`: the projective space over the point is projective space.

## Main results

* `SharedLemmasB.ProjectiveSchemes.isProjectiveOver_iff`: the two notions agree.
-/

namespace SharedLemmasB.ProjectiveSchemes

open CategoryTheory Limits AlgebraicGeometry

/-- A complex scheme is projective when it is a closed subscheme of the projective space that
serves relative to any base ring. -/
theorem isProjectiveOverComplex_iff {Y : Scheme.{0}} (p : Y ⟶ Spec (.of ℂ)) :
    IsProjectiveOverComplex p ↔ ∃ (n : ℕ) (i : Y ⟶ projectiveSpaceRing n ℂ),
      IsClosedImmersion i ∧ i ≫ projectiveSpaceToBase n ℂ = p :=
  Iff.rfl

/-- A scheme over the complex numbers is projective relative to the base exactly when it is a
closed subscheme of some complex projective space. -/
theorem isProjectiveOver_iff {Z : Over (Spec (.of ℂ))} (q : Z ⟶ Over.mk (𝟙 (Spec (.of ℂ)))) :
    IsProjectiveOver q ↔ IsProjectiveOverComplex Z.hom := by
  have hq : q.left = Z.hom := by simpa using Over.w q
  rw [isProjectiveOverComplex_iff]
  constructor
  · rintro ⟨n, i, hi, h⟩
    let s := pullback.snd (𝟙 (Spec (.of ℂ))) (projectiveSpaceToBase n ℂ)
    have : IsClosedImmersion (i ≫ s) := inferInstance
    refine ⟨n, i ≫ s, this, ?_⟩
    rw [← hq, ← h, Category.assoc]
    exact congrArg (i ≫ ·) (pullback.condition.symm.trans (Category.comp_id _))
  · rintro ⟨n, i, hi, h⟩
    let s := pullback.snd (𝟙 (Spec (.of ℂ))) (projectiveSpaceToBase n ℂ)
    have : IsClosedImmersion (i ≫ inv s) := inferInstance
    refine ⟨n, i ≫ inv s, this, ?_⟩
    rw [hq, ← h, Category.assoc]
    refine congrArg (i ≫ ·) ((IsIso.inv_comp_eq s).2 ?_)
    exact (Category.comp_id _).symm.trans pullback.condition

end SharedLemmasB.ProjectiveSchemes
