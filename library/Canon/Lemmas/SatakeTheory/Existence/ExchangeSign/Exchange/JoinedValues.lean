import Canon.Lemmas.SatakeTheory.Existence.ClassValues.MarkedTests
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignDiagram

/-!
# Values of joins of two steps on classes

Two steps with their joins over an algebra are test points at which a join takes classes at the
steps to a class at the output.

## Main definitions and results

* `SatakeTheory.JoinedChains.Value`: the value of a join.
* `SatakeTheory.JoinedChains.Value.map`: it moves along maps of steps and joins.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry LanglandsStatement LanglandsStatement.FactorisationOperad LanglandsTheory
  LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- Algebras with a chain over their reductions. -/
@[reducible] def ChainTest : Type (u + 1) := ReducedTest (RootedChainPoint.toBase k H X)

variable (k H X) in
/-- Chains as test points. -/
@[reducible] def chainTests : RootedChainPoint.{u, u + 1} k H X ⥤ ChainTest k H X :=
  ReducedTest.ofObject (RootedChainPoint.toBase k H X)

namespace JoinedChains

variable {R R' : CommAlgCat.{u} k} (C : JoinedChains k H X R) {C' : JoinedChains k H X R'}
  {φ : R ⟶ R'}

omit [CharZero k] in
theorem obj_step (a : Fin 2) :
    (RootedChainPoint.toBase k H X).obj (C.step a) = (partAt (𝟙 (steps 2)) a, R) :=
  have := C.isMapOver_toStep 0 a
  IsHomLift.codomain_eq _ (Prod.mkHom (joinToStep 0 a) (𝟙 R)) (C.toStep 0 a)

omit [CharZero k] in
theorem obj_join (i : Fin 2) (b : Fin 1) : (RootedChainPoint.toBase k H X).obj (C.join i) =
    (partAt (SatakeTheory.join i) b, R) := by
  obtain rfl := Subsingleton.elim 0 b
  have := C.isMapOver_toTwo i
  exact IsHomLift.domain_eq _ (Prod.mkHom (joinToTwo i) (𝟙 R)) (C.toTwo i)

omit [CharZero k] in
theorem obj_two (b : Fin 1) : (RootedChainPoint.toBase k H X).obj C.two =
    (partAt (𝟙 (single twoLabels)) b, R) := by
  obtain rfl := Subsingleton.elim 0 b
  have := C.isMapOver_toTwo 0
  exact IsHomLift.codomain_eq _ (Prod.mkHom (joinToTwo 0) (𝟙 R)) (C.toTwo 0)

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A J : SheafHo ω β}

/-- **The value of a join** of two steps on classes at the steps. -/
def Value (i : Fin 2) (a : A ⟶ J) (ξ : Fin 2 → ClassTuple k) (y : ClassTuple k) : Prop :=
  SpanValue hG (SatakeTheory.join i) a (b := (0 : Fin 1)) (ReducedTest.mark (C.obj_join i 0))
    (fun b => ReducedTest.mark (C.obj_step b)) (ReducedTest.mark (C.obj_two 0))
    (fun b _ => (chainTests k H X).map (C.toStep i b)) ((chainTests k H X).map (C.toTwo i)) ξ y

variable {C} {hG} {i : Fin 2} {a : A ⟶ J} {ξ ξ' : Fin 2 → ClassTuple k} {y y' : ClassTuple k}

/-- **Values of joins move** along maps of steps and joins. -/
theorem Value.map (h : C.Value hG i a ξ y) (f : C.Hom C' φ)
    (hξ : ∀ b, ReducedTest.Moves hG A (f.step b) (C.obj_step b) (C'.obj_step b) (ξ b) (ξ' b))
    (hy : ReducedTest.Moves hG J f.two (C.obj_two 0) (C'.obj_two 0) y y') :
    C'.Value hG i a ξ' y' := by
  refine SpanValue.map h ((chainTests k H X).map (f.join i)) ?_ (fun b _ => ?_) ?_
    (fun b _ => ?_) ?_
  · exact (ReducedTest.map_mark (f.isMapOver_join i) _ _).trans (Category.comp_id _)
  · exact ReducedTest.map_mark (C'.isMapOver_toStep i b) _ _
  · exact ReducedTest.map_mark (C'.isMapOver_toTwo i) _ _
  · obtain ⟨w, h⟩ := hξ b
    exact ⟨_, w, (Functor.map_comp _ _ _).symm.trans ((congrArg _ (f.toStep_comm i b)).trans
      (Functor.map_comp _ _ _)), h⟩
  · obtain ⟨w, h⟩ := hy
    exact ⟨_, w, (Functor.map_comp _ _ _).symm.trans ((congrArg _ (f.toTwo_comm i)).trans
      (Functor.map_comp _ _ _)), h⟩

/-- The degree of the value of a join. -/
theorem Value.degree (h : C.Value hG i a ξ y) {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n) (q) :
    (y.cls q).1 = n + n :=
  (SpanValue.degree h (fun b _ => hn b) (fun b => iff_of_true (Finset.mem_univ b)
    (index_join i b)) q).trans (Fin.sum_univ_two fun _ => n)

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))

include hα

/-- **Joins have values** on classes at the steps. -/
theorem exists_value (C : JoinedChains k H X R)
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (SatakeTheory.join i) a] (hξ : ∀ b, IsClassAt hG A (ReducedTest.mark (C.obj_step b)) (ξ b)) :
    ∃ y, C.Value hG i a ξ y :=
  exists_spanValue hα (fun b _ => ReducedTest.keepsAlgebra_map (C.isMapOver_toStep i b)) hξ
    (fun b _ => ReducedTest.map_mark (C.isMapOver_toStep i b) _ _)
    (ReducedTest.map_mark (C.isMapOver_toTwo i) _ _)

/-- The value of a join is unique. -/
theorem Value.unique (h : C.Value hG i a ξ y) (h' : C.Value hG i a ξ y') : y = y' := by
  refine SpanValue.unique hα (fun b _ => ?_) h h'
  exact ReducedTest.keepsAlgebra_map (C.isMapOver_toStep i b)

end JoinedChains

end SatakeTheory
