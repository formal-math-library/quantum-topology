import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.JoinedValues

/-!
# Joins of two steps with labels brought together

At the point of the diagram the joins of two steps, with their labels brought together, are the
convolutions of the steps in both orders.

## Main results

* `SatakeTheory.SignDiagram.convolvedValue_of_value`: the values of the joins, with labels together.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands InfinityCat
  DerivedGeometry DerivedGeometry.Koszul LanglandsStatement LanglandsStatement.FactorisationOperad
  LanglandsTheory LanglandsSpectral
open LanglandsTheory.UnitAssociative (steps)
open SSet (Quasicategory)

namespace SatakeTheory.SignDiagram

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {d : ℤ}
  (D : SignDiagram k H X d)

omit [CharZero k] in
theorem obj_convolved : (RootedChainPoint.toBase k H X).obj D.convolved =
    (partAt (convolveSteps 1) (0 : Fin 1), D.point) :=
  have := D.isMapOver_convolvedToJoin 0
  IsHomLift.domain_eq _ (Prod.mkHom (convolveToJoin 0) (𝟙 D.point)) (D.convolvedToJoin 0)

omit [CharZero k] in
theorem obj_merged : (RootedChainPoint.toBase k H X).obj D.merged =
    (partAt (mergeLabels 1) (0 : Fin 1), D.point) :=
  have := D.isMapOver_mergedToTwo
  IsHomLift.domain_eq _ (Prod.mkHom mergeToTwo (𝟙 D.point)) D.mergedToTwo

omit [CharZero k] in
theorem obj_one (b : Fin 1) : (RootedChainPoint.toBase k H X).obj D.one =
    (partAt (𝟙 (steps 1)) b, D.point) := by
  obtain rfl := Subsingleton.elim 0 b
  have := D.isMapOver_mergedToOne
  exact IsHomLift.codomain_eq _ (Prod.mkHom mergeToOne (𝟙 D.point)) D.mergedToOne

/-- The exchange of the steps, to a given step. -/
def swapTo (b : Fin 2) : D.atPoint.step (Equiv.swap 0 1 b) ⟶ D.atPoint.step b :=
  match b with
  | 0 => D.swapStep 1
  | 1 => D.swapStep 0

omit [CharZero k] in
theorem convolvedToJoin_swapTo (b : Fin 2) :
    D.convolvedToJoin 1 ≫ D.atPoint.toStep 1 (Equiv.swap 0 1 b) ≫ D.swapTo b =
      D.convolvedToJoin 0 ≫ D.atPoint.toStep 0 b := by
  match b with
  | 0 => exact D.convolvedToJoin_toStep 1
  | 1 => exact D.convolvedToJoin_toStep 0

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A J E : SheafHo ω β}

theorem swap_of_index {a b : Fin 2} (h : swapSteps.{u + 1}.index a = some b) :
    Equiv.swap (0 : Fin 2) 1 b = a := by
  rw [← Option.some_injective _ h]
  exact Equiv.swap_apply_self _ _ a

/-- Exchanging two classes of one degree has the sign of its square. -/
theorem crossing_swapSteps {I : Finset (Fin 2)} (hI : ∀ a, a ∈ I) (n : ℤ) :
    crossing swapSteps.{u + 1}.index I (fun _ => n) = n * n := by
  rw [Finset.eq_univ_iff_forall.2 hI]
  change crossing (fun a : Fin 2 => some (Equiv.swap (0 : Fin 2) 1 a)) Finset.univ (fun _ => n) = _
  simp [crossing, Fin.sum_univ_two, Crosses]

/-- A step as the input of the exchange of two steps at the other one. -/
def inputOfSwap (b : Fin 2) :
    partAt (𝟙 (steps.{u + 1} 2)) (Equiv.swap (0 : Fin 2) 1 b) ⟶ partAt swapSteps b :=
  ⟨𝟙 _, swapSteps, (Category.id_comp _).trans swapSteps_swapSteps, rfl⟩

theorem mark_inputOfSwap {b : Fin 2} (h : InfinityCat.positionMap toFinPtd.{u + 1} swapSteps
    (Equiv.swap (0 : Fin 2) 1 b) = some b) :
    (ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b) ≫ toInputAt h =
      ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) :=
  (Category.assoc _ _ _).trans ((congrArg _ (Operation.Hom.ext (Category.comp_id _)
    swapSteps_swapSteps)).trans (Category.comp_id _))

/-- The exchange `s` of a pair takes the classes at the steps to each other. -/
def IsExchanging (s : A ⟶ A) (ξ : Fin 2 → ClassTuple k) : Prop :=
  ∀ b : Fin 2, ∃ η, ArrowValue hG swapSteps s b
      (ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b) ξ η ∧
    ∃ w, MovesTo hG A (R := steps 2) (a := b) ((chainTests k H X).map (D.swapTo b))
      (g := (ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b) ≫
        toOutput swapSteps _) (g' := ReducedTest.mark (D.atPoint.obj_step b)) w η (ξ b)

/-- The value of bringing labels together. -/
def MergedValue (δ : J ⟶ E) (y z : ClassTuple k) : Prop :=
  SpanValue hG (mergeLabels 1) δ (b := (0 : Fin 1)) (ReducedTest.mark D.obj_merged)
    (fun b : Fin 1 => ReducedTest.mark (D.atPoint.obj_two b)) (ReducedTest.mark (D.obj_one 0))
    (fun _ _ => (chainTests k H X).map D.mergedToTwo)
    ((chainTests k H X).map D.mergedToOne) (fun _ => y) z

/-- The value of a convolution of the steps, perhaps reordered. -/
def ConvolvedValue (i : Fin 2) {f : steps 2 ⟶ steps 1}
    (g : partAt (convolveSteps 1) (0 : Fin 1) ⟶ partAt f (0 : Fin 1)) (φ : A ⟶ E)
    (ξ : Fin 2 → ClassTuple k) (z : ClassTuple k) : Prop :=
  SpanValue hG f φ (b := (0 : Fin 1)) (ReducedTest.mark D.obj_convolved ≫ g)
    (fun b : Fin 2 => ReducedTest.mark (D.atPoint.obj_step b)) (ReducedTest.mark (D.obj_one 0))
    (fun b _ => (chainTests k H X).map (D.convolvedToJoin i ≫ D.atPoint.toStep i b))
    ((chainTests k H X).map (D.convolvedToMerged i ≫ D.mergedToOne)) ξ z

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  {hG} {a : A ⟶ J} {δ : J ⟶ E} {ξ : Fin 2 → ClassTuple k} {y z : ClassTuple k} {i : Fin 2}

include hα

/-- Classes have values with labels brought together. -/
theorem exists_mergedValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (mergeLabels 1) δ] (h : IsClassAt hG J (ReducedTest.mark (D.atPoint.obj_two 0)) y) :
    ∃ z, D.MergedValue hG δ y z := by
  refine exists_spanValue (f := mergeLabels 1) hα
    (fun _ _ => ReducedTest.keepsAlgebra_map D.isMapOver_mergedToTwo) (fun b : Fin 1 => ?_)
    (fun (b : Fin 1) _ => ?_) (ReducedTest.map_mark D.isMapOver_mergedToOne _ _)
  all_goals obtain rfl := Subsingleton.elim 0 b
  exacts [h, ReducedTest.map_mark D.isMapOver_mergedToTwo _ _]

/-- The value of a join, with labels brought together. -/
theorem convolvedValue_of_value
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (SatakeTheory.join i) a]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (mergeLabels 1) δ] (h : D.atPoint.Value hG i a ξ y) (h' : D.MergedValue hG δ y z)
    {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n) {f : steps 2 ⟶ steps 1}
    (w : SatakeTheory.join i ≫ mergeLabels 1 = f)
    {g : partAt (convolveSteps 1) (0 : Fin 1) ⟶ partAt f (0 : Fin 1)} (hg : g.pre = reorder i)
    (hg' : g.post = 𝟙 _) : D.ConvolvedValue hG i g (a ≫ δ) ξ z := by
  have key := SpanValue.comp (f := SatakeTheory.join i) (f' := mergeLabels 1) (c := (0 : Fin 1)) hα
    w (φ := a) (ψ := δ) (j := fun _ => (chainTests k H X).obj _)
    (t := fun _ => (chainTests k H X).obj _)
    (g := fun b => ReducedTest.mark (D.atPoint.obj_join i b))
    (gs := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (gt := fun b => ReducedTest.mark (D.atPoint.obj_two b))
    (u := fun _ b _ => (chainTests k H X).map (D.atPoint.toStep i b))
    (v := fun _ => (chainTests k H X).map (D.atPoint.toTwo i))
    (g'' := ReducedTest.mark D.obj_convolved ≫ g) (ξ := ξ) (y := fun _ => y) (z := z)
    (u'' := fun b _ => (chainTests k H X).map (D.convolvedToJoin i ≫ D.atPoint.toStep i b))
    (v'' := (chainTests k H X).map (D.convolvedToMerged i ≫ D.mergedToOne))
    (d := fun _ => n)
    (fun b _ => ?_) h' (fun _ _ => (chainTests k H X).map (D.convolvedToJoin i))
    ((chainTests k H X).map (D.convolvedToMerged i))
    (fun _ _ => ReducedTest.keepsAlgebra_map (D.isMapOver_convolvedToJoin i))
    (fun _ _ => ReducedTest.keepsAlgebra_map D.isMapOver_mergedToTwo) (fun b _ => ?_)
    ?_ (fun _ _ => ?_)
    (fun _ _ _ _ _ => Functor.map_comp _ _ _) (Functor.map_comp _ _ _) (fun b _ => hn b)
    (I := Finset.univ) fun b => iff_of_true (Finset.mem_univ b)
      (w ▸ comp_eq_some (index_join.{u + 1} i b) rfl)
  · exact key.of_crossing (c := (0 : Fin 1)) fun b _ => index_join i b
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    exact h
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    refine (ReducedTest.map_mark (D.isMapOver_convolvedToJoin i) D.obj_convolved _).trans ?_
    rw [Category.assoc]
    refine congrArg _ (Operation.Hom.ext ?_ ?_)
    · exact hg.symm.trans (Category.comp_id _).symm
    · exact ((congrArg _ hg').trans (Category.comp_id _)).symm
  · refine (ReducedTest.map_mark (D.isMapOver_convolvedToMerged i) D.obj_convolved _).trans ?_
    rw [Category.assoc]
    refine congrArg _ (Operation.Hom.ext ?_ ?_)
    · exact (congrArg (· ≫ SatakeTheory.join i) hg).symm
    · exact ((congrArg _ hg').trans (Category.comp_id _)).symm
  · exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ (D.convolvedToJoin_toTwo i)).trans
      (Functor.map_comp _ _ _))

/-- The value of the convolution of exchanged steps, with the sign of their degrees. -/
theorem convolvedValue_swap {s : A ⟶ A} {m : A ⟶ E}
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift swapSteps s]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (convolveSteps 1) m] (hs : D.IsExchanging hG s ξ) (h : D.ConvolvedValue hG 0 (𝟙 _) m ξ y)
    {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n) {f : steps 2 ⟶ steps 1}
    (w : swapSteps ≫ convolveSteps 1 = f)
    {g : partAt (convolveSteps 1) (0 : Fin 1) ⟶ partAt f (0 : Fin 1)} (hg : g.pre = reorder 1)
    (hg' : g.post = 𝟙 _) : D.ConvolvedValue hG 1 g (s ≫ m) ξ (y.smul (n * n).negOnePow) := by
  have hu (i b : Fin 2) := ReducedTest.isHomLift_comp (D.isMapOver_convolvedToJoin i)
    (D.atPoint.isMapOver_toStep i b)
  have key := SpanValue.comp (f := swapSteps) (f' := convolveSteps 1) (c := (0 : Fin 1)) hα
    w (φ := s) (ψ := m) (j := fun b => (chainTests k H X).obj (D.atPoint.step (Equiv.swap 0 1 b)))
    (t := fun b => (chainTests k H X).obj (D.atPoint.step b))
    (g := fun b => ReducedTest.mark (D.atPoint.obj_step (Equiv.swap 0 1 b)) ≫ inputOfSwap b)
    (gs := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (gt := fun b => ReducedTest.mark (D.atPoint.obj_step b))
    (u := fun b a ha => eqToHom (congrArg (fun a => (chainTests k H X).obj (D.atPoint.step a))
      (swap_of_index.{u} ha)))
    (v := fun b => (chainTests k H X).map (D.swapTo b))
    (g'' := ReducedTest.mark D.obj_convolved ≫ g) (ξ := ξ) (y := ξ) (z := y)
    (u'' := fun b _ => (chainTests k H X).map (D.convolvedToJoin 1 ≫ D.atPoint.toStep 1 b))
    (v'' := (chainTests k H X).map (D.convolvedToMerged 1 ≫ D.mergedToOne))
    (d := fun _ => n)
    (fun b _ => ?_) h (fun b _ => (chainTests k H X).map (D.convolvedToJoin 1 ≫
      D.atPoint.toStep 1 (Equiv.swap 0 1 b))) (𝟙 _)
    (fun b _ => ReducedTest.keepsAlgebra_map (hu 1 (Equiv.swap 0 1 b)))
    (fun b _ => ReducedTest.keepsAlgebra_map (hu 0 b)) (fun b _ => ?_)
    ?_ (fun b _ => ?_)
    (fun b _ a ha ha' => ?_) ?_ (fun b _ => hn b)
    (I := Finset.univ) fun b => iff_of_true (Finset.mem_univ b)
      (w ▸ comp_eq_some (f := swapSteps.{u + 1}.index) rfl rfl)
  · refine (congrArg (fun e : ℤ => D.ConvolvedValue hG 1 g (s ≫ m) ξ (y.smul e.negOnePow))
      (crossing_swapSteps.{u} Finset.mem_univ n)).mp key
  · obtain ⟨η, hη, w, hs⟩ := hs b
    refine ⟨ξ, η, hη, fun a ha => ?_, w, hs⟩
    obtain rfl := swap_of_index.{u} ha
    exact ⟨_, (hη.isClassAt_input ha).movesTo_id
      ((Functor.map_id_comp _ _).trans (D.mark_inputOfSwap ha).symm)⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ inputOfSwap b) (ReducedTest.map_mark
      (hu 1 (Equiv.swap 0 1 b)) D.obj_convolved _)).trans ?_)
    simp only [Category.assoc]
    refine congrArg _ (Operation.Hom.ext ?_ ?_)
    · exact (congrArg (reorder 1 ≫ ·) (Category.id_comp _)).trans (congrArg (· ≫ 𝟙 _) hg.symm)
    · exact (Category.assoc _ _ _).trans ((reorder_join_mergeLabels 1).trans
        ((congrArg (convolveSteps 1 ≫ ·) hg').trans (Category.comp_id _)).symm)
  · rw [Category.assoc]
    refine (Functor.map_id_comp _ _).trans (congrArg _ (Operation.Hom.ext ?_ ?_))
    · exact ((congrArg (· ≫ swapSteps) hg).trans swapSteps_swapSteps).symm
    · exact ((Category.id_comp _).trans hg').symm
  · refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ ?_).trans (Category.id_comp _).symm)
    exact (Category.assoc _ _ _).trans (D.convolvedToJoin_swapTo b)
  · obtain rfl := swap_of_index.{u} ha'
    exact (Category.comp_id _).symm
  · exact (congrArg _ D.convolvedToMerged_toOne).trans (Category.id_comp _).symm

end SatakeTheory.SignDiagram
