import Canon.LanglandsStatement.GlobalChain
import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.CutMorphisms
import Canon.Lemmas.MainEquivalence.Hecke.PointCharts
import Canon.Lemmas.MainEquivalence.Hecke.TorsorSpans

/-!
# Classes of chains at a point

A chain of modifications on discs has a first and a last bundle, which agree off its labels.  At the
disc of a point they have a class: the first bundle has a section there, which trivialises the last
one off the point.  A modification on the curve has classes in the same way.  They do not change
along maps of chains.

## Main definitions and results

* `SatakeTheory.MainEquivalence.PointClass`: the classes at a point.
* `SatakeTheory.MainEquivalence.HasDiscClass`: the class of a chain on discs.
* `SatakeTheory.MainEquivalence.HasCurveClass`: the class of a modification on the curve.
* `SatakeTheory.MainEquivalence.hasRelativeClass_restrict_iff`: maps of chains.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode)
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.PointFibre (puncture allPunctured)

namespace SatakeTheory.MainEquivalence

section Maps

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A B : ChainPoint.{u, w} X G}

/-- **Maps of chains keep the classes** of two bundles of a chain with a common restriction. -/
theorem hasRelativeClass_restrict_iff (f : ChainPoint.Hom A B)
    {m₀ m' m₁ : ChainNode A.operation} {n₀ n' n₁ : ChainNode B.operation} (a₀ : m₀ ≤ m')
    (a₁ : m₁ ≤ m') (b₀ : n₀ ≤ n') (b₁ : n₁ ≤ n') (h₀ : m₀ ≤ n₀.lift f.operation)
    (h' : m' ≤ n'.lift f.operation) (h₁ : m₁ ≤ n₁.lift f.operation) {D D' : PuncturedDiscData X}
    {i : D ⟶ D'} {d₀ : n₀.disc B.points ⟶ D} {d' : n'.disc B.points ⟶ D'}
    {d₁ : n₁.disc B.points ⟶ D} {e₀ : m₀.disc A.points ⟶ D} {e' : m'.disc A.points ⟶ D'}
    {e₁ : m₁.disc A.points ⟶ D} (hd₀ : d₀.map ≫ i.map = d'.map) (hd₁ : d₁.map ≫ i.map = d'.map)
    (he₀ : f.map ≫ d₀.map = e₀.map) (he' : f.map ≫ d'.map = e'.map)
    (he₁ : f.map ≫ d₁.map = e₁.map) {c : TrivialisedTorsor.Class G (functionsTestHom X i)} :
    HasRelativeClass (A.restrict a₀).hom (A.restrict a₁).hom (functionsTestHom X e₀)
      (functionsTestHom X e') (functionsTestHom X e₁) c ↔
    HasRelativeClass (B.restrict b₀).hom (B.restrict b₁).hom (functionsTestHom X d₀)
      (functionsTestHom X d') (functionsTestHom X d₁) c := by
  have key {m : ChainNode A.operation} {n : ChainNode B.operation} (h : m ≤ n.lift f.operation)
      {E : PuncturedDiscData X} {d : n.disc B.points ⟶ E} {e : m.disc A.points ⟶ E}
      (he : f.map ≫ d.map = e.map) : functionsTestHom X d ≫
        functionsTestHom X (ChainPoint.liftDiscHom f.operation f.map f.points_eq n) ≫
          functionsTestHom X (ChainNode.discHom A.disjoint h) = functionsTestHom X e := by
    rw [ChainPoint.functionsTestHom_comp _ _ (ChainNode.discHom A.disjoint h ≫
      ChainPoint.liftDiscHom f.operation f.map f.points_eq n) rfl]
    exact ChainPoint.functionsTestHom_comp _ _ _
      ((congrArg (· ≫ d.map) (Category.id_comp _)).trans he)
  rw [← key h₀ he₀, ← key h' he', ← key h₁ he₁]
  have hn {m m' : ChainNode A.operation} {n n' : ChainNode B.operation} (a : m ≤ m') (b : n ≤ n')
      (h : m ≤ n.lift f.operation) (h' : m' ≤ n'.lift f.operation) :
      (B.restrict b).hom ≫ (f.torsor n).hom ≫ (A.restrict h).hom =
        ((f.torsor n').hom ≫ (A.restrict h').hom) ≫ (A.restrict a).hom := by
    rw [← Category.assoc, f.naturality b, Category.assoc, Category.assoc, A.restrict_trans,
      A.restrict_trans]
  have hi {n n' : ChainNode B.operation} (b : n ≤ n') {d : n.disc B.points ⟶ D}
      {d' : n'.disc B.points ⟶ D'} (hd : d.map ≫ i.map = d'.map) : functionsTestHom X d' ≫
        functionsTestHom X (ChainNode.discHom B.disjoint b) =
          functionsTestHom X i ≫ functionsTestHom X d :=
    (ChainPoint.functionsTestHom_comp _ _ (d ≫ i) ((Category.id_comp _).trans hd.symm)).trans
      (ChainPoint.functionsTestHom_comp _ _ _ rfl).symm
  exact hasRelativeClass_iff_of_mapOver ((f.torsor n₀).comp (A.restrict h₀))
    ((f.torsor n').comp (A.restrict h')) ((f.torsor n₁).comp (A.restrict h₁)) (hn a₀ b₀ h₀ h')
    (hn a₁ b₁ h₁ h') (B.restrict b₀).isPullback.w (B.restrict b₁).isPullback.w (hi b₀ hd₀)
    (hi b₁ hd₁)

end Maps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

variable (G) in
/-- The classes of torsors on the disc at a point with a section off the point. -/
abbrev PointClass {R : CommAlgCat.{u} k} (x : testScheme R ⟶ X) : Type (u + 1) :=
  TrivialisedTorsor.Class G (functionsTestHom X (puncture (pointDisc x)))

/-- A chain on discs *has the class* `c` at a point over an algebra under that of the chain: its
first bundle has a section on the disc at the point whose image in the last bundle has this
class. -/
def HasDiscClass (A : ChainPoint.{u, u + 1} X G) (h : (colour A.operation).isHecke = true)
    {R : CommAlgCat.{u} k} (φ : A.algebra ⟶ R) {x : testScheme R ⟶ X} (c : PointClass G x) : Prop :=
  ∃ (d₀ : (aroundAll (ChainPoint.startNode h) ∅).disc A.points ⟶ pointDisc x)
    (d' : (topNode h).disc A.points ⟶ allPunctured (pointDisc x))
    (d₁ : (aroundAll (ChainPoint.endNode h) ∅).disc A.points ⟶ pointDisc x),
      (d₀.map = φ ∧ d'.map = φ ∧ d₁.map = φ) ∧
      HasRelativeClass (A.restrict (le_topNode h (ChainPoint.startNode h) ∅)).hom
        (A.restrict (le_topNode h (ChainPoint.endNode h) ∅)).hom (functionsTestHom X d₀)
        (functionsTestHom X d') (functionsTestHom X d₁) c

/-- A modification on the curve *has the class* `c` at a point over an algebra under its own: the
first bundle has a section on the disc at the point whose image in the second one has this class. -/
def HasCurveClass {I : Type u} [Fintype I] (C : HeckePoint X G I) {R : CommAlgCat.{u} k}
    (φ : C.algebra ⟶ R) {x : testScheme R ⟶ X} (c : PointClass G x) : Prop :=
  ∃ (y : testScheme (functionsFunctor.obj (pointDisc x)) ⟶ X ⊗ testScheme C.algebra)
    (v : testScheme (functionsFunctor.obj (allPunctured (pointDisc x))) ⟶
      graphsComplement C.points), IsDiscToCurve (pointDisc x) φ y ∧
      v ≫ graphsComplementι C.points = functionsTestHom X (puncture (pointDisc x)) ≫ y ∧
      HasRelativeClass (C.source.pullbackFst (graphsComplementι C.points))
        (C.modification.hom.hom ≫ C.target.pullbackFst (graphsComplementι C.points)) y v y c

end SatakeTheory.MainEquivalence

end
