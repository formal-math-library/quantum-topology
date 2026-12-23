import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# Sections of a bundle on the curve over the disc at a point

A bundle on the curve over an algebra may have a section over the disc at a rational point.  It
gives one of every bundle on a disc at this point that maps to the bundle on the curve.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscSection x P`: the sections of a bundle.
* `SatakeTheory.CoarseFunctor.DiscSection.frame`: the section of a bundle on a disc.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- A rational point over an algebra. -/
abbrev constPoint (R : CommAlgCat.{u} k) : testScheme R ⟶ X :=
  testHom (CommAlgCat.ofHom (Algebra.ofId k R)) ≫ x

/-- Its base changes are the point. -/
theorem testHom_constPoint {R S : CommAlgCat.{u} k} (φ : R ⟶ S) :
    testHom φ ≫ constPoint x R = constPoint x S := by
  rw [← Category.assoc, ← PuncturedDiscData.testHom_comp]
  exact congrArg (testHom · ≫ x) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The disc at a rational point. -/
@[reducible] def discAt (R : CommAlgCat.{u} k) : PuncturedDiscData X where
  algebra := R
  points := {constPoint x R}
  punctured := ∅
  punctured_subset := Finset.empty_subset _

variable {x} in
/-- A disc at the point is that at the point. -/
def discAtHom {R : CommAlgCat.{u} k} {D : PuncturedDiscData X} (φ : R ⟶ D.algebra)
    (h : ∀ q ∈ D.points, q = constPoint x D.algebra) : discAt x R ⟶ D where
  map := φ
  exists_eq q hq := ⟨constPoint x R, Finset.mem_singleton_self _,
    (testHom_constPoint x φ).trans (h q hq).symm⟩
  mem_punctured p hp := (Finset.notMem_empty p hp).elim

section Section

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A section of a bundle on the curve over the disc at a rational point. -/
structure DiscSection (P : BunPoint X G) where
  /-- The section. -/
  hom : testScheme (functionsFunctor.obj (discAt x P.algebra)) ⟶ P.torsor.tot
  isDiscToCurve : IsDiscToCurve (discAt x P.algebra) (𝟙 P.algebra) (hom ≫ P.torsor.proj)

end Section

namespace DiscSection

variable {x} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {P : BunPoint X G} (σ : DiscSection x P) {D : PuncturedDiscData X}
  {φ : P.algebra ⟶ D.algebra} (h : ∀ q ∈ D.points, q = constPoint x D.algebra)
  {N : SchemeTorsor G (testScheme (functionsFunctor.obj D))}
  {b : testScheme (functionsFunctor.obj D) ⟶ X ⊗ testScheme P.algebra}
  (T : MapOver b N P.torsor) (hb : IsDiscToCurve D φ b)

include hb in
/-- The section over a disc lies over the inclusion of the disc. -/
theorem comp_proj : (functionsTestHom X (discAtHom φ h) ≫ σ.hom) ≫ P.torsor.proj = b :=
  (Category.assoc _ _ _).trans (discToCurve_eq
    (Eq.mp (congrArg (IsDiscToCurve D · _) (Category.id_comp φ))
      (σ.isDiscToCurve.functionsTestHom_comp (discAtHom φ h))) hb)

/-- **The section of a bundle on a disc** that maps to a bundle on the curve. -/
def frame : testScheme (functionsFunctor.obj D) ⟶ N.tot :=
  T.isPullback.lift (functionsTestHom X (discAtHom φ h) ≫ σ.hom) (𝟙 _)
    ((σ.comp_proj h hb).trans (Category.id_comp b).symm)

/-- It is that on the curve. -/
theorem frame_hom : σ.frame h T hb ≫ T.hom = functionsTestHom X (discAtHom φ h) ≫ σ.hom :=
  T.isPullback.lift_fst _ _ _

theorem frame_proj : σ.frame h T hb ≫ N.proj = 𝟙 _ :=
  T.isPullback.lift_snd _ _ _

/-- A section is that of the curve when its image is. -/
theorem eq_frame {r : testScheme (functionsFunctor.obj D) ⟶ N.tot} (hr : r ≫ N.proj = 𝟙 _)
    (hr' : r ≫ T.hom = functionsTestHom X (discAtHom φ h) ≫ σ.hom) : r = σ.frame h T hb :=
  T.isPullback.hom_ext (hr'.trans (σ.frame_hom h T hb).symm)
    (hr.trans (σ.frame_proj h T hb).symm)

variable {D' : PuncturedDiscData X} {φ' : P.algebra ⟶ D'.algebra}
  (h' : ∀ q ∈ D'.points, q = constPoint x D'.algebra)
  {N' : SchemeTorsor G (testScheme (functionsFunctor.obj D'))}
  {b' : testScheme (functionsFunctor.obj D') ⟶ X ⊗ testScheme P.algebra}
  (T' : MapOver b' N' P.torsor) (hb' : IsDiscToCurve D' φ' b') {f : D ⟶ D'}
  (τ : MapOver (functionsTestHom X f) N' N)

/-- **The sections commute with maps of discs.** -/
theorem frame_naturality (hφ : φ ≫ f.map = φ') (hτ : τ.hom ≫ T.hom = T'.hom) :
    σ.frame h' T' hb' ≫ τ.hom = functionsTestHom X f ≫ σ.frame h T hb := by
  refine T.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, hτ, frame_hom, Category.assoc, frame_hom, ← Category.assoc,
      ChainPoint.functionsTestHom_comp _ _ (discAtHom φ' h') hφ]
  · rw [Category.assoc, τ.isPullback.w, ← Category.assoc, frame_proj, Category.id_comp,
      Category.assoc, frame_proj, Category.comp_id]

end DiscSection

end SatakeTheory.CoarseFunctor
end
