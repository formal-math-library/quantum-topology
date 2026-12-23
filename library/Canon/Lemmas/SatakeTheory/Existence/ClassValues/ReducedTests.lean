import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Points.ReductionPoints
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.MovedFunctors
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.PartTests

/-!
# Classical points in reductions as test points

Let a category `C` be cofibred in groupoids over the operations and the commutative algebras, and
let a space over the operations have as points the objects of `C` over the reduced components of
animated algebras.  Then algebras with an object of `C` over their reductions are test points for
the operations: each has a dg point over the semifree resolution of its algebra, and over each part
of its operation one such point.

## Main definitions and results

* `SatakeTheory.ReducedTest q`: the test points.
* `SatakeTheory.exists_reducedTests`: the dg points over the parts.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry LanglandsTheory LanglandsSpectral

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {C : Type (u + 1)} [Category.{u} C]
  (q : C ⥤ Operation π × CommAlgCat.{u} k)

/-- An algebra with an object and a map of its algebra to the reduction of the given one. -/
@[reducible] def ReducedTest : Type (u + 1) :=
  Comma (q ⋙ CategoryTheory.Prod.snd _ _) (resolvedReduction k)

namespace ReducedTest

/-- The operations of the test points. -/
@[reducible] def operation : ReducedTest q ⥤ Operation π :=
  Comma.fst _ _ ⋙ q ⋙ CategoryTheory.Prod.fst _ _

/-- The resolved algebras of the test points. -/
def algebras : nerve (ReducedTest q) ⟶ DGAlgebra k :=
  nerveMap (Comma.snd _ _) ≫ resolvedPoints k

variable (k) in
/-- The map of an algebra to the reduction of its resolution. -/
def toResolved : 𝟭 (CommAlgCat.{u} k) ⟶ resolvedReduction k :=
  CommAlgCat.toReduction k ≫ (resolvedReductionIso k).inv

/-- An object as a test point over its algebra. -/
def ofObject : C ⥤ ReducedTest q where
  obj c := ⟨c, (q.obj c).2, (toResolved k).app (q.obj c).2⟩
  map f := ⟨f, (q.map f).2, (toResolved k).naturality (q.map f).2⟩

end ReducedTest

variable {q}

/-- A map out of a nerve followed by another is the nerve of a functor, also after two functors. -/
theorem nerveMap_comp_of_eq {A B D E : Type (u + 1)} [Category.{u} A] [Category.{u} B]
    [Category.{u} D] [Category.{u} E] (F : A ⥤ B) (G : B ⥤ D) {H : D ⥤ E} {N : SSet.{u + 1}}
    {r : nerve D ⟶ N} {s : N ⟶ nerve E} (h : r ≫ s = nerveMap H) :
    (nerveMap F ≫ nerveMap G ≫ r) ≫ s = nerveMap (F ⋙ G ⋙ H) :=
  ((Category.assoc _ _ _).trans (congrArg (nerveMap F ≫ ·) (Category.assoc _ _ _))).trans
    (congrArg (nerveMap F ≫ nerveMap G ≫ ·) h)

/-- **The objects are test points**: an object has a dg point over its resolved algebra for each
part of its operation, functorially, whose object is the one moved to the part. -/
theorem exists_reducedTests
    (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
      ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ)
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
      q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g)
    {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
    (hc : IsPullback c (lift ω a)
      (lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)))
      (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k)) :
    ∃ (P : OperationTest (ReducedTest.operation q) ⥤ C)
      (m : Comma.fst (ReducedTest.operation q) (𝟭 (Operation π)) ⋙ Comma.fst _ _ ⟶ P)
      (G : (nerve (OperationTest (ReducedTest.operation q)) : SSet.{u + 1}) ⟶
        pullback a (toAnimated k)),
      G ≫ pullback.fst _ _ ≫ ω =
        smallNerveMap (Comma.snd (ReducedTest.operation q) (𝟭 (Operation π))) ∧
      G ≫ pullback.snd _ _ =
        nerveMap (Comma.fst (ReducedTest.operation q) (𝟭 (Operation π))) ≫
          ReducedTest.algebras q ∧
      G ≫ pullback.fst _ _ ≫ c = nerveMap P ∧
      ∀ z, ∃ h : (q.obj (P.obj z)).1 = z.right, (q.map (m.app z)).1 = z.hom ≫ eqToHom h.symm := by
  let o := ReducedTest.operation q
  let F : OperationTest o ⥤ Operation π × CommAlgCat.{u} k :=
    (Comma.snd _ (𝟭 _)).prod' (Comma.fst _ (𝟭 _) ⋙ Comma.snd _ _ ⋙ resolvedReduction k)
  let γ : (Comma.fst o (𝟭 _) ⋙ Comma.fst _ _) ⋙ q ⟶ F :=
    { app z := Prod.mkHom z.hom z.left.hom
      naturality {z z'} f := Prod.ext f.w f.left.w }
  obtain ⟨P, h, m, hm⟩ := exists_movedFunctor hlift hfac (Comma.fst o (𝟭 _) ⋙ Comma.fst _ _) γ
  let b : (nerve (OperationTest o) : SSet.{u + 1}) ⟶ DGAlgebra k :=
    nerveMap (Comma.fst o (𝟭 (Operation π))) ≫ ReducedTest.algebras q
  have hb : b ≫ ClosedSupport.dgReducedPiZero k =
      nerveMap (Comma.fst o (𝟭 _) ⋙ Comma.snd _ _ ⋙ resolvedReduction k) :=
    nerveMap_comp_of_eq _ _ (resolvedPoints_reducedPiZero k)
  have hP : nerveMap P ≫ lift (smallNerveMap (q ⋙ CategoryTheory.Prod.fst _ _))
        (nerveMap (q ⋙ CategoryTheory.Prod.snd _ _)) =
      lift (smallNerveMap (Comma.snd o (𝟭 (Operation π)))) (b ≫ toAnimated k) ≫
        nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
      change smallNerveMap ((P ⋙ q) ⋙ CategoryTheory.Prod.fst _ _) = _
      rw [h]
      rfl
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd, lift_snd_assoc]
      refine Eq.trans ?_ hb.symm
      change nerveMap ((P ⋙ q) ⋙ CategoryTheory.Prod.snd _ _) = _
      rw [h]
      rfl
  let L := hc.lift _ _ hP
  have h₂ : L ≫ lift ω a =
      lift (smallNerveMap (Comma.snd o (𝟭 (Operation π)))) (b ≫ toAnimated k) :=
    hc.lift_snd _ _ hP
  have hω : L ≫ ω = smallNerveMap (Comma.snd o (𝟭 (Operation π))) :=
    (congrArg (L ≫ ·) (lift_fst ω a).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ fst _ _) h₂).trans (lift_fst _ _)))
  have ha : L ≫ a = b ≫ toAnimated k :=
    (congrArg (L ≫ ·) (lift_snd ω a).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ snd _ _) h₂).trans (lift_snd _ _)))
  refine ⟨P, m, pullback.lift L b ha, (pullback.lift_fst_assoc _ _ _ _).trans hω,
    pullback.lift_snd _ _ _, (pullback.lift_fst_assoc _ _ _ _).trans (hc.lift_fst _ _ hP),
    fun z => ⟨congrArg Prod.fst (Functor.congr_obj h z), ?_⟩⟩
  rw [hm]
  simp [γ]

end SatakeTheory
