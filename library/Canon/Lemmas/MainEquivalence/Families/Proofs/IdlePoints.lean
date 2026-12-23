import Canon.Lemmas.MainEquivalence.Families.ChainPoints
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleTuples
import Canon.Lemmas.LanglandsTheory.Family.Proofs.GlobalUniversalEdges
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport

/-!
# Bundles with points as points over operations

Let the labels of some operations by which no Hecke colour acts be among `m` labels.  Then a bundle
with a root and `m` points is a chain of each of these operations, in which nothing is modified.
This is one functor, and it is natural in the operations and in the labels.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IdleLabels`: such operations.
* `SatakeTheory.MainEquivalence.IdleLabels.chains`: the functor.
* `SatakeTheory.MainEquivalence.IdleLabels.points`: the points of the space over the operations.
* `SatakeTheory.MainEquivalence.IdleLabels.map_points`: they are natural.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

/-- The maps of algebras of the two components of a map of points of a product agree. -/
theorem map_fst_eq {k : Type u} [CommRing k] {Y Z : ClassicalPrestack k} {a b : (Y.prod Z).obj}
    (f : a ⟶ b) : eqToHom a.base_eq ≫ Y.p.map f.fst = Z.p.map f.snd ≫ eqToHom b.base_eq := by
  have := ClassicalPrestack.FiberProductPoint.isHomLift_snd f
  have h := IsHomLift.fac' Z.p (Y.p.map f.fst) f.snd
  simp [h]

/-- Operations by which no Hecke colour acts, with their labels among `m` labels. -/
structure IdleLabels (I : Type*) [Category* I] (m : ℕ) where
  /-- The operations. -/
  operation : I ⥤ ModuleOperation.{u + 1}
  isIdle (i : I) : IsIdle (operation.obj i)
  /-- The labels. -/
  label (i : I) : Fin (operation.obj i).tgt.size → Fin m
  label_map {i j : I} (f : i ⟶ j) (a) :
    label j a = label i (ModuleOperation.labelMap (operation.map f) a)

namespace IdleLabels

section Tuples

variable {I I' : Type*} [Category* I] [Category* I'] {m m' : ℕ} (Λ : IdleLabels.{u} I m)

/-- The operations of some of the indices. -/
@[simps]
def along (T : I' ⥤ I) : IdleLabels.{u} I' m where
  operation := T ⋙ Λ.operation
  isIdle _ := Λ.isIdle _
  label _ := Λ.label _
  label_map f := Λ.label_map (T.map f)

/-- Other labels. -/
@[simps]
def relabel (q : Fin m → Fin m') : IdleLabels.{u} I m' where
  operation := Λ.operation
  isIdle := Λ.isIdle
  label i a := q (Λ.label i a)
  label_map f a := congrArg q (Λ.label_map f a)

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (L : StackLine (bunStack X G))

/-- **The tuples of the operations** of bundles with roots and `m` points. -/
def tuples : I × ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).obj ⥤
    IdleTuple L where
  obj z := ⟨Λ.operation.obj z.1, Λ.isIdle z.1, z.2.fst, fun a =>
    testHom (eqToHom z.2.base_eq) ≫ z.2.snd.2 ⟨Λ.label z.1 a⟩⟩
  map {z z'} f := ⟨Λ.operation.map f.1, f.2.fst, fun a => by
    have h₁ : eqToHom z.2.base_eq ≫ f.2.fst.point.map = f.2.snd.val ≫ eqToHom z'.2.base_eq :=
      map_fst_eq f.2
    have h₂ : z'.2.snd.2 ⟨Λ.label z'.1 a⟩ = testHom f.2.snd.val ≫ z.2.snd.2 ⟨Λ.label z'.1 a⟩ :=
      (congrFun f.2.snd.2 _).symm
    refine (congrArg (_ ≫ ·) (h₂.trans (congrArg (fun b => testHom f.2.snd.val ≫ z.2.snd.2 ⟨b⟩)
      (Λ.label_map f.1 a)))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ?_).trans (Category.assoc _ _ _))
    exact (PuncturedDiscData.testHom_comp _ _).symm.trans
      ((congrArg testHom h₁.symm).trans (PuncturedDiscData.testHom_comp _ _))⟩
  map_id z := IdleTuple.Hom.ext (Λ.operation.map_id _) rfl
  map_comp f g := IdleTuple.Hom.ext (Λ.operation.map_comp _ _) rfl

end Tuples

section Chains

variable {I I' : Type (u + 1)} [Category.{0} I] [Category.{0} I'] {m m' : ℕ}
  (Λ : IdleLabels.{u} I m) {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The chains of the operations** of bundles with roots and `m` points. -/
@[reducible] def chains : I × ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).obj ⥤
    HeckeChain χ hχ :=
  Λ.tuples L ⋙ IdleTuple.chains L ⋙ Collage.inclLeft

/-- They lie over the operations and the algebras. -/
theorem chains_comp : Λ.chains χ hχ ⋙ HeckeChain.toBase χ hχ =
    (Λ.operation ⋙ ModuleOperation.toOperation).prod
      ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin m)))).p :=
  congrArg (Λ.tuples L ⋙ · ⋙ ModuleOperation.toOperation.prod (𝟭 _)) 
    (IdleTuple.chains_comp_base (L := L))

/-- **Their points.** -/
@[reducible] def points := chainPoints (isPullback_globalChains χ hχ) (Λ.chains_comp χ hχ)

/-- Points at other labels are the points of other operations. -/
theorem map_points (T : I' ⥤ I) (q : Fin m → Fin m') :
    (nerveMap T ⊗ₘ Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
        (SatakeTheory.ModuleFibre.relabel L (ULift.map.{0, 0, u, u} q)))) ≫ Λ.points χ hχ =
      ((Λ.along T).relabel q).points χ hχ :=
  map_chainPoints _ _ T _ _ rfl rfl

end Chains

end IdleLabels

end SatakeTheory.MainEquivalence
