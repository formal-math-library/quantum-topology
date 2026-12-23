import Canon.Lemmas.LanglandsTheory.ChartDetect.SmoothSectionCover
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.PositionDegree

/-!
# The disc at a moving point of the curve

A point of the curve with values in an algebra has a disc, functorially in the algebra.  A bundle on
the curve may have a section over this disc.  It gives one of every base change, and every bundle
has such a section on a smooth covering of its base.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.3.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pointDisc`: the disc at a point.
* `SatakeTheory.MainEquivalence.PointSection`: the sections of a bundle over it.
* `SatakeTheory.MainEquivalence.PointSection.map`: their base changes.
* `SatakeTheory.MainEquivalence.PointSection.exists_of_smooth`: they exist smooth locally.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- **The disc at a point** of the curve with values in an algebra. -/
@[reducible] def pointDisc {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) : PuncturedDiscData X where
  algebra := R
  points := {x}
  punctured := ∅
  punctured_subset := Finset.empty_subset _

/-- The disc at a point maps to every disc at base changes of the point. -/
def pointDiscHom {R : CommAlgCat.{u} k} {x : testScheme R ⟶ X} {D : PuncturedDiscData X}
    (φ : R ⟶ D.algebra) (h : ∀ q ∈ D.points, q = testHom φ ≫ x) : pointDisc x ⟶ D where
  map := φ
  exists_eq q hq := ⟨x, Finset.mem_singleton_self _, (h q hq).symm⟩
  mem_punctured p hp := (Finset.notMem_empty p hp).elim

section Section

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- **The sections of a bundle on the curve over the disc at a point** with values in its base. -/
structure PointSection (P : BunPoint X G) (x : testScheme P.algebra ⟶ X) where
  /-- The section. -/
  hom : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ P.torsor.tot
  isDiscToCurve : IsDiscToCurve (pointDisc x) (𝟙 P.algebra) (hom ≫ P.torsor.proj)

end Section

namespace PointSection

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))}
  [GrpObj G] {P Q : BunPoint X G} {x : testScheme P.algebra ⟶ X}

/-- The map of discs of a base change of the point. -/
abbrev discMap {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : testScheme R ⟶ X} {y : testScheme S ⟶ X}
    (h : y = testHom φ ≫ x) : pointDisc x ⟶ pointDisc y :=
  pointDiscHom (D := pointDisc y) φ fun _ hq => (Finset.mem_singleton.1 hq).trans h

/-- The discs map to the curve compatibly. -/
theorem discMap_comp {R S : CommAlgCat.{u} k} (φ : R ⟶ S) {x : testScheme R ⟶ X}
    {y : testScheme S ⟶ X} (h : y = testHom φ ≫ x)
    {b : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ X ⊗ testScheme R}
    (hb : IsDiscToCurve (pointDisc x) (𝟙 R) b)
    {b' : testScheme (functionsFunctor.obj (pointDisc y)) ⟶ X ⊗ testScheme S}
    (hb' : IsDiscToCurve (pointDisc y) (𝟙 S) b') :
    functionsTestHom X (discMap φ h) ≫ b = b' ≫ X ◁ testHom φ := by
  have h₁ := hb.functionsTestHom_comp (discMap φ h)
  have h₂ := hb'.comp_testHom φ
  rw [Category.id_comp] at h₁
  rw [Category.comp_id] at h₂
  exact discToCurve_eq h₁ h₂

/-- A section of a bundle gives one of each base change. -/
def map (σ : PointSection P x) (m : P ⟶ Q) {y : testScheme Q.algebra ⟶ X}
    (h : y = testHom m.map ≫ x) : PointSection Q y :=
  let b := (exists_isDiscToCurve (pointDisc y)).choose
  let hb := (exists_isDiscToCurve (pointDisc y)).choose_spec
  { hom := m.torsor.isPullback.lift (functionsTestHom X (discMap m.map h) ≫ σ.hom) b
      ((Category.assoc _ _ _).trans (discMap_comp m.map h σ.isDiscToCurve hb))
    isDiscToCurve := by
      rw [m.torsor.isPullback.lift_snd]
      exact hb }

/-- It maps to the section of the bundle. -/
theorem map_hom (σ : PointSection P x) (m : P ⟶ Q) {y : testScheme Q.algebra ⟶ X}
    (h : y = testHom m.map ≫ x) :
    (σ.map m h).hom ≫ m.torsor.hom = functionsTestHom X (discMap m.map h) ≫ σ.hom :=
  m.torsor.isPullback.lift_fst _ _ _

variable [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- **Every bundle has a section over the disc at a point on a smooth covering of its base.** -/
theorem exists_of_smooth (P : BunPoint X (hopfGroup k H)) (x : testScheme P.algebra ⟶ X) :
    ∃ (Q : BunPoint X (hopfGroup k H)) (m : P ⟶ Q), m.map.hom.toRingHom.Smooth ∧
      Function.Surjective (PrimeSpectrum.comap m.map.hom.toRingHom) ∧
      Nonempty (PointSection Q (testHom m.map ≫ x)) := by
  obtain ⟨b, hb⟩ := exists_isDiscToCurve (pointDisc x)
  let N := P.torsor.pullback b
  obtain ⟨W, ι, hι, hι', h⟩ := LanglandsTheory.exists_section_after_smooth_cover (pointDisc x) rfl N
  obtain ⟨s, hs⟩ := h (pointDisc (testHom ι ≫ x)) (discMap ι rfl) rfl (𝟙 W) (Category.comp_id ι)
  obtain ⟨b', hb'⟩ := exists_isDiscToCurve (pointDisc (testHom ι ≫ x))
  let T : MapOver b N P.torsor := .ofPullback _ _
  let m : P ⟶ ⟨W, P.torsor.pullback (X ◁ testHom ι)⟩ := { map := ι, torsor := .ofPullback _ _ }
  have hw : (s ≫ T.hom) ≫ P.torsor.proj = b' ≫ X ◁ testHom ι := by
    rw [Category.assoc, T.isPullback.w, ← Category.assoc, hs]
    exact discMap_comp ι rfl hb hb'
  refine ⟨_, m, hι, hι', ⟨⟨m.torsor.isPullback.lift (s ≫ T.hom) b' hw, ?_⟩⟩⟩
  rw [m.torsor.isPullback.lift_snd]
  exact hb'

end PointSection

end SatakeTheory.MainEquivalence

end
