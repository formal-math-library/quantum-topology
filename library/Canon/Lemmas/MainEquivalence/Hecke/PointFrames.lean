import Canon.Lemmas.MainEquivalence.Hecke.PointDisc

/-!
# Sections of bundles on discs at a moving point

A section of a bundle on the curve over the disc at a moving point gives one of every bundle on a
disc at base changes of this point that maps to the bundle on the curve.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointSection.frame`: the section of a bundle on a disc.
* `SatakeTheory.MainEquivalence.PointSection.frame_naturality`: it commutes with maps of discs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.MainEquivalence.PointSection

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : BunPoint X G} {x : testScheme P.algebra ⟶ X} (σ : PointSection P x)
  {D : PuncturedDiscData X} {φ : P.algebra ⟶ D.algebra} (h : ∀ q ∈ D.points, q = testHom φ ≫ x)
  {N : SchemeTorsor G (testScheme (functionsFunctor.obj D))}
  {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme P.algebra}
  (T : MapOver b N P.torsor) (hb : IsDiscToCurve D φ b)

include hb in
/-- The section over a disc lies over the inclusion of the disc. -/
theorem comp_proj : (functionsTestHom X (pointDiscHom φ h) ≫ σ.hom) ≫ P.torsor.proj = b :=
  (Category.assoc _ _ _).trans (discToCurve_eq
    (Eq.mp (congrArg (IsDiscToCurve D · _) (Category.id_comp φ))
      (σ.isDiscToCurve.functionsTestHom_comp (pointDiscHom φ h))) hb)

/-- **The section of a bundle on a disc** that maps to a bundle on the curve. -/
def frame : testScheme (functionsFunctor.obj D) ⟶ N.tot :=
  T.isPullback.lift (functionsTestHom X (pointDiscHom φ h) ≫ σ.hom) (𝟙 _)
    ((σ.comp_proj h hb).trans (Category.id_comp b).symm)

/-- It is that on the curve. -/
theorem frame_hom : σ.frame h T hb ≫ T.hom = functionsTestHom X (pointDiscHom φ h) ≫ σ.hom :=
  T.isPullback.lift_fst _ _ _

theorem frame_proj : σ.frame h T hb ≫ N.proj = 𝟙 _ :=
  T.isPullback.lift_snd _ _ _

variable {D' : PuncturedDiscData X} {φ' : P.algebra ⟶ D'.algebra}
  (h' : ∀ q ∈ D'.points, q = testHom φ' ≫ x)
  {N' : SchemeTorsor G (testScheme (functionsFunctor.obj D'))}
  {b' : testScheme (functionsFunctor.obj D') ⟶ X ⊗ testScheme P.algebra}
  (T' : MapOver b' N' P.torsor) (hb' : IsDiscToCurve D' φ' b') {f : D ⟶ D'}
  (τ : MapOver (functionsTestHom X f) N' N)

/-- **The sections commute with maps of discs.** -/
theorem frame_naturality (hφ : φ ≫ f.map = φ') (hτ : τ.hom ≫ T.hom = T'.hom) :
    σ.frame h' T' hb' ≫ τ.hom = functionsTestHom X f ≫ σ.frame h T hb := by
  refine T.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hτ, frame_hom, Category.assoc, frame_hom, ← Category.assoc,
      ChainPoint.functionsTestHom_comp _ _ (pointDiscHom φ' h') hφ]
  · rw [Category.assoc, τ.isPullback.w, ← Category.assoc, frame_proj, Category.id_comp,
      Category.assoc, frame_proj, Category.comp_id]

end SatakeTheory.MainEquivalence.PointSection

end
