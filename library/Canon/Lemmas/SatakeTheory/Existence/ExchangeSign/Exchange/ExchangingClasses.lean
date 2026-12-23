import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.ConvolvedValues
import Canon.Lemmas.SatakeTheory.Existence.StepMaps

/-!
# Classes at two steps that are exchanged

Let two arrows out of a sheaf over two steps, one for each step, be taken to each other by an
exchange of the steps.  If the classes at the steps have the same value, the exchange takes them to
each other.

## Main results

* `SatakeTheory.SignDiagram.isExchanging_of_values`: classes with one value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry DerivedGeometry.Koszul LanglandsStatement LanglandsStatement.FactorisationOperad
  LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory

/-- A step of exchanged steps is the other one. -/
theorem swapSteps_singleStep (b : Fin 2) :
    swapSteps.{u + 1} ≫ singleStep b = singleStep (Equiv.swap 0 1 b) := by
  have key (b : Fin 2) : singleStep.{u + 1} b = positionMap (steps 2) b :=
    selectSteps_eq_positionMap _
  rw [key, key]
  exact swapSteps_positionMap b

namespace SignDiagram

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  (D : SignDiagram k H X d) {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
  [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X)) {A B : SheafHo ω β} {s : A ⟶ A}
  {φ : Fin 2 → (A ⟶ B)}
  [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift swapSteps s]
  [∀ b, (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
    (singleStep b) (φ b)]
  (hs : ∀ b, s ≫ φ b = φ (Equiv.swap 0 1 b))
  -- the chain of one step and the chains of the two steps as such
  {Z : RootedChainPoint.{u, u + 1} k H X}
  {hZ : (RootedChainPoint.toBase k H X).obj Z = (partAt (𝟙 (steps 1)) (0 : Fin 1), D.point)}
  {E : Fin 2 → RootedChainPoint.{u, u + 1} k H X}
  {hE : ∀ b, (RootedChainPoint.toBase k H X).obj (E b) =
    (partAt (singleStep b) (0 : Fin 1), D.point)}
  {i : ∀ (b a : Fin 2), InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) a =
    some (0 : Fin 1) → (E b ⟶ D.atPoint.step a)}
  (hi : ∀ b a ha, IsMapOverParts (toInputAt ha) (𝟙 D.point) (i b a ha)) {o : ∀ b, E b ⟶ Z}
  (ho : ∀ b, IsMapOverParts (toOutput (singleStep b) (0 : Fin 1)) (𝟙 D.point) (o b))
  {e : ∀ b, E (Equiv.swap 0 1 b) ⟶ E b}
  (he : ∀ b, IsMapOverParts (toSecond (swapSteps_singleStep b) (0 : Fin 1)) (𝟙 D.point) (e b))
  (hei : ∀ b ha ha', e b ≫ i b b ha = i (Equiv.swap 0 1 b) (Equiv.swap 0 1 b) ha' ≫ D.swapTo b)
  (heo : ∀ b, e b ≫ o b = o (Equiv.swap 0 1 b))

include hα hs hi ho he hei heo

/-- **The exchange of two steps takes classes with one value to each other.** -/
theorem isExchanging_of_values {ξ : Fin 2 → ClassTuple k} {x : ClassTuple k} {n : ℤ}
    (hξ : ∀ a, IsClassAt hG A (ReducedTest.mark (D.atPoint.obj_step a)) (ξ a))
    (hn : ∀ b q, ((ξ b).cls q).1 = n)
    (hx : ∀ b, SpanValue hG (singleStep b) (φ b) (b := (0 : Fin 1)) (ReducedTest.mark (hE b))
      (fun a : Fin 2 => ReducedTest.mark (D.atPoint.obj_step a)) (ReducedTest.mark hZ)
      (fun a ha => (chainTests k H X).map (i b a ha)) ((chainTests k H X).map (o b)) ξ x)
    (hφ : ∀ b {ξ ξ' : Fin 2 → ClassTuple k} {x : ClassTuple k},
      SpanValue hG (singleStep b) (φ b) (b := (0 : Fin 1)) (ReducedTest.mark (hE b))
        (fun a : Fin 2 => ReducedTest.mark (D.atPoint.obj_step a)) (ReducedTest.mark hZ)
        (fun a ha => (chainTests k H X).map (i b a ha)) ((chainTests k H X).map (o b)) ξ x →
      SpanValue hG (singleStep b) (φ b) (b := (0 : Fin 1)) (ReducedTest.mark (hE b))
        (fun a : Fin 2 => ReducedTest.mark (D.atPoint.obj_step a)) (ReducedTest.mark hZ)
        (fun a ha => (chainTests k H X).map (i b a ha)) ((chainTests k H X).map (o b)) ξ' x →
      ξ b = ξ' b) :
    D.IsExchanging hG s ξ := by
  have hv (b : Fin 2) : (ReducedTest.operation (RootedChainPoint.toBase k H X)).map
      ((chainTests k H X).map (D.swapTo b)) ≫ ReducedTest.mark (D.atPoint.obj_step b) =
        (ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b) ≫
          toOutput swapSteps _ := by
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    match b with
    | 0 =>
      refine (ReducedTest.map_mark (D.isMapOver_swapStep 1) (D.atPoint.obj_step 1)
        (D.atPoint.obj_step 0)).trans (congrArg _ (Operation.Hom.ext ?_ ?_))
      exacts [(Category.id_comp _).symm, (Category.id_comp _).symm]
    | 1 =>
      refine (ReducedTest.map_mark (D.isMapOver_swapStep 0) (D.atPoint.obj_step 0)
        (D.atPoint.obj_step 1)).trans (congrArg _ (Operation.Hom.ext ?_ ?_))
      exacts [(Category.id_comp _).symm, (Category.id_comp _).symm]
  choose η hη using fun b : Fin 2 => exists_arrowValue (hG := hG) (f := swapSteps) (φ := s) (b := b)
    (g := ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b) (ξ := ξ) hα
    fun a ha => by
      obtain rfl := swap_of_index.{u} ha
      exact (D.mark_inputOfSwap ha).symm ▸ hξ _
  choose y hy using fun b => (hη b).isClassAt_output.exists_movesTo
    ((chainTests k H X).map (D.swapTo b)) (hv b)
  refine fun b => ⟨η b, hη b, hv b, ?_⟩
  have hb (b : Fin 2) : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) b =
      some (0 : Fin 1) := (index_selectSteps.{u + 1} _).2 rfl
  have hb₁ {b a : Fin 2} (h : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) a =
      some (0 : Fin 1)) : b = a := (index_selectSteps.{u + 1} _).1 h
  have hc {b a : Fin 2} (h : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep b) a =
      some (0 : Fin 1)) : InfinityCat.positionMap toFinPtd.{u + 1} (singleStep (Equiv.swap 0 1 b))
        (Equiv.swap (0 : Fin 2) 1 a) = some (0 : Fin 1) := by
    obtain rfl := hb₁ h
    exact hb _
  obtain ⟨x', hx'⟩ := exists_spanValue (hG := hG) (f := singleStep b) (φ := φ b) (b := (0 : Fin 1))
    (g := ReducedTest.mark (hE b)) (gs := fun a : Fin 2 => ReducedTest.mark (D.atPoint.obj_step a))
    (gt := ReducedTest.mark hZ) (u := fun a ha => (chainTests k H X).map (i b a ha))
    (v := (chainTests k H X).map (o b)) (ξ := y) hα
    (fun a ha => ReducedTest.keepsAlgebra_map (hi b a ha)) (fun a => (hy a).target)
    (fun a ha => ReducedTest.map_mark (hi b a ha) _ _) (ReducedTest.map_mark (ho b) _ _)
  have key := SpanValue.comp (f := swapSteps) (f' := singleStep b) (c := (0 : Fin 1)) hα
    (swapSteps_singleStep b) (φ := s) (ψ := φ b)
    (j := fun b => (chainTests k H X).obj (D.atPoint.step (Equiv.swap 0 1 b)))
    (t := fun b => (chainTests k H X).obj (D.atPoint.step b))
    (g := fun b => ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b)
    (gs := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (gt := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (u := fun b a ha => eqToHom (congrArg (fun a => (chainTests k H X).obj (D.atPoint.step a))
      (swap_of_index.{u} ha)))
    (v := fun b => (chainTests k H X).map (D.swapTo b))
    (g'' := ReducedTest.mark (hE (Equiv.swap 0 1 b))) (ξ := ξ) (y := y) (z := x')
    (u'' := fun a ha => (chainTests k H X).map (i (Equiv.swap 0 1 b) a ha))
    (v'' := (chainTests k H X).map (o (Equiv.swap 0 1 b))) (d := fun _ => n)
    (fun b' _ => ?_) hx' (fun b' h => (chainTests k H X).map (i (Equiv.swap 0 1 b)
      (Equiv.swap 0 1 b') (hc h))) ((chainTests k H X).map (e b))
    (fun b' _ => ReducedTest.keepsAlgebra_map (hi _ _ _))
    (fun b' _ => ReducedTest.keepsAlgebra_map (hi _ _ _)) (fun b' hb' => ?_)
    (ReducedTest.map_mark (he b) _ _) (fun b' hb' => ?_) (fun b' hb' a ha ha' => ?_) ?_
    (fun b' _ => hn b') (I := {Equiv.swap 0 1 b}) fun a => ?_
  · have e := key.of_crossing (c := b) fun a ha => by
      obtain rfl := Finset.mem_singleton.1 ha
      exact congrArg some (Equiv.swap_apply_self _ _ b)
    rw [hs b] at e
    have e' : x' = x := by
      refine SpanValue.unique hα (fun a ha => ?_) e (hx (Equiv.swap 0 1 b))
      exact ReducedTest.keepsAlgebra_map (hi _ a ha)
    subst e'
    exact hφ b hx' (hx b) ▸ hy b
  · refine ⟨ξ, η b', hη b', fun a ha => ?_, hv b', hy b'⟩
    obtain rfl := swap_of_index.{u} ha
    exact ⟨_, ((hη b').isClassAt_input ha).movesTo_id
      ((Functor.map_id_comp _ _).trans (D.mark_inputOfSwap ha).symm)⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inputOfSwap b') (ReducedTest.map_mark
      (hi _ _ (hc hb')) (hE _) (D.atPoint.obj_step _))).trans ((Category.assoc _ _ _).trans
        (congrArg _ (Operation.Hom.ext ?_ ?_))))
    · exact Category.id_comp _
    · exact (swapSteps_singleStep _).trans (congrArg singleStep (Equiv.swap_apply_self _ _ b))
  · obtain rfl := hb₁ hb'
    exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ (hei b _ _).symm).trans
      (Functor.map_comp _ _ _))
  · obtain rfl := swap_of_index.{u} ha'
    exact (Category.comp_id _).symm
  · exact (congrArg _ (heo b).symm).trans (Functor.map_comp _ _ _)
  · exact Finset.mem_singleton.trans ⟨fun h => h ▸ hb _, fun h => (hb₁ h).symm⟩

end SignDiagram

end SatakeTheory
