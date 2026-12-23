import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.ResolutionSlice
import Canon.LanglandsStatement.Hecke.Stack
import Canon.Lemmas.DerivedGeometry.ReducedPoints.RanIndexContractible
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.DeRhamPresentable

/-!
# Crystals on the tuples of points are presentable

Tuples of points of a separated scheme locally of finite type over a field descend to subalgebras
of finite type, uniquely over reduced algebras, so crystals on the prestack of tuples form a
presentable infinity-category.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.1.

## Main results

* `SatakeTheory.exists_isPresentable_qcoh_deRham_pointsStack`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat AlgebraicGeometry DerivedGeometry
  LanglandsStatement ReducedPoints

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The points of a functor to sets over an algebra form an essentially small groupoid. -/
theorem essentiallySmall_fiber_ofFunctor (F : CommAlgCat.{u} k ⥤ Type u) (R : CommAlgCat.{u} k) :
    EssentiallySmall.{u} ((ClassicalPrestack.ofFunctor F).p.Fiber R) := by
  have hl : LocallySmall.{u} ((ClassicalPrestack.ofFunctor F).p.Fiber R) := ⟨fun a b =>
    small_of_injective (β := a.1.1 ⟶ b.1.1) (f := fun f => f.1.val)
      fun f g h => Functor.Fiber.hom_ext (CategoryOfElements.ext _ _ _ h)⟩
  have hs : Small.{u} (Skeleton ((ClassicalPrestack.ofFunctor F).p.Fiber R)) :=
    small_of_surjective (f := fun x : F.obj R => toSkeleton
      (Functor.Fiber.mk (p := (ClassicalPrestack.ofFunctor F).p) (a := ⟨R, x⟩) (S := R) rfl))
        fun z => by
      obtain ⟨⟨⟨A, x⟩, hA⟩, rfl⟩ := Quotient.mk_surjective z
      obtain rfl : A = R := hA
      exact ⟨x, rfl⟩
  exact (essentiallySmall_iff _).2 ⟨hs, hl⟩

variable (X : Over (Spec (CommRingCat.of k))) {ι : Type u}

/-- Tuples of points descend to subalgebras of finite type. -/
theorem exists_tuple_descends [LocallyOfFiniteType X.hom] [Finite ι] (A : CommAlgCat.{u} k)
    (t : ι → (Prestack.algebraPoints X).obj A) :
    ∃ (S : FGSubalgebra A) (s : ι → (Prestack.algebraPoints X).obj ((diagram A).obj S)),
      ∀ i, (Prestack.algebraPoints X).map ((cocone A).ι.app S) (s i) = t i := by
  choose T s hs using fun i => exists_algebraPoints_descends X A (t i)
  obtain ⟨T', hT'⟩ := Finite.exists_le T
  refine ⟨T', fun i => (Prestack.algebraPoints X).map ((diagram A).map (homOfLE (hT' i))) (s i),
    fun i => ?_⟩
  rw [← Functor.map_comp_apply, (cocone A).w]
  exact hs i

variable (ι) [IsSeparated X.hom]

/-- Tuples of points over a subalgebra of finite type of a reduced algebra are determined by their
values over the algebra. -/
theorem injective_pointsStack_map (A : CommAlgCat.{u} k) [IsReduced A] (S : FGSubalgebra A) :
    Function.Injective (((algSpec (CommRingCat.of k)).rightOp ⋙
      ClassicalLanglands.markedPoints X ι).map ((cocone A).ι.app S)) := fun s s' h =>
  let s₁ : ι → (Prestack.algebraPoints X).obj ((diagram A).obj S) := s
  let s₂ : ι → (Prestack.algebraPoints X).obj ((diagram A).obj S) := s'
  funext fun i => injective_algebraPoints_map X A S (a₁ := s₁ i) (a₂ := s₂ i) (congrFun h i)

/-- **Crystals on the tuples of points of a scheme form a presentable infinity-category.** -/
theorem exists_isPresentable_qcoh_deRham_pointsStack [CharZero k] [LocallyOfFiniteType X.hom]
    [Finite ι] :
    ∃ h : Quasicategory (Prestack.QCoh (pointsStack X ι).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh (pointsStack X ι).deRham : SSet.{u + 1}) h :=
  ClassicalPrestack.exists_isPresentable_qcoh_deRham (k := k) (pointsStack X ι)
    (essentiallySmall_fiber_ofFunctor _)
    fun _ _ hy => isContractible_conePoints_of_descends (k := k) _ _
      (fun t => let ⟨S, s, hs⟩ := exists_tuple_descends X _ t; ⟨S, s, funext hs⟩)
      (injective_pointsStack_map X ι _) hy

end SatakeTheory
