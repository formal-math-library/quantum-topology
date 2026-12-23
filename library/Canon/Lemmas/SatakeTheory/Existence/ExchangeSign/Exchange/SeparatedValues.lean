import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.JoinedValues

/-!
# Joins of two steps with labels apart

Where the labels are apart both orders of a join of two steps agree, up to automorphisms of the
steps and the sign of the output.  So the values of the joins differ by this sign.

## Main results

* `SatakeTheory.SignDiagram.eq_of_separated`: the values of the joins with labels apart.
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
theorem obj_apart :
    (RootedChainPoint.toBase k H X).obj D.apart = (partAt joinApart (0 : Fin 1), D.punctured) :=
  have := D.isMapOver_apartToJoined 0
  IsHomLift.domain_eq _ (Prod.mkHom (apartToJoin 0) (𝟙 D.punctured)) (D.apartToJoined 0)

omit [CharZero k] in
theorem obj_separated : (RootedChainPoint.toBase k H X).obj D.separated =
    (partAt (separateLabels 1) (0 : Fin 1), D.punctured) :=
  have := D.isMapOver_separatedToTwo
  IsHomLift.domain_eq _ (Prod.mkHom separateToTwo (𝟙 D.punctured)) D.separatedToTwo

omit [CharZero k] in
theorem obj_output : (RootedChainPoint.toBase k H X).obj D.output =
    (partAt (𝟙 (single apartLabels)) (0 : Fin 1), D.punctured) :=
  have := D.isMapOver_separatedToOutput
  IsHomLift.codomain_eq _ (Prod.mkHom separateToApart (𝟙 D.punctured)) D.separatedToOutput

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {β : W ⟶ DGAlgebra k}
  {G : nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) ⟶ W}
  (hG : G ≫ ω = smallNerveMap (Comma.snd _ _)) {A J J' : SheafHo ω β}

/-- The value of a restriction to labels apart. -/
def SeparatedValue (ρ : J ⟶ J') (y z : ClassTuple k) : Prop :=
  SpanValue hG (separateLabels 1) ρ (b := (0 : Fin 1)) (ReducedTest.mark D.obj_separated)
    (fun b : Fin 1 => ReducedTest.mark (D.offPoint.obj_two b)) (ReducedTest.mark D.obj_output)
    (fun _ _ => (chainTests k H X).map D.separatedToTwo)
    ((chainTests k H X).map D.separatedToOutput) (fun _ => y) z

/-- The value of a join with labels apart. -/
def ApartValue (i : Fin 2) (φ : A ⟶ J') (ξ : Fin 2 → ClassTuple k) (z : ClassTuple k) : Prop :=
  SpanValue hG joinApart φ (b := (0 : Fin 1)) (ReducedTest.mark D.obj_apart)
    (fun b : Fin 2 => ReducedTest.mark (D.offPoint.obj_step b)) (ReducedTest.mark D.obj_output)
    (fun b _ => (chainTests k H X).map (D.apartToJoined i ≫ D.offPoint.toStep i b))
    ((chainTests k H X).map (D.apartToSeparated i ≫ D.separatedToOutput)) ξ z

variable [Quasicategory (correspondenceFamily ω β (moduleFamilyProj k))]
  (hα : G ≫ β = nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  {hG} {a : A ⟶ J} {ρ : J ⟶ J'} {ξ : Fin 2 → ClassTuple k} {y z : ClassTuple k} {i : Fin 2}

include hα

/-- Classes have values with labels apart. -/
theorem exists_separatedValue
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (separateLabels 1) ρ] (h : IsClassAt hG J (ReducedTest.mark (D.offPoint.obj_two 0)) y) :
    ∃ z, D.SeparatedValue hG ρ y z := by
  refine exists_spanValue (f := separateLabels 1) hα
    (fun _ _ => ReducedTest.keepsAlgebra_map D.isMapOver_separatedToTwo) (fun b : Fin 1 => ?_)
    (fun (b : Fin 1) _ => ?_) (ReducedTest.map_mark D.isMapOver_separatedToOutput _ _)
  all_goals obtain rfl := Subsingleton.elim 0 b
  exacts [h, ReducedTest.map_mark D.isMapOver_separatedToTwo _ _]

/-- The value of a join, restricted to labels apart. -/
theorem apartValue_of_value
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (SatakeTheory.join i) a]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (separateLabels 1) ρ] (h : D.offPoint.Value hG i a ξ y) (h' : D.SeparatedValue hG ρ y z)
    {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n) : D.ApartValue hG i (a ≫ ρ) ξ z := by
  have key := SpanValue.comp (f := SatakeTheory.join i) (f' := separateLabels 1) (c := (0 : Fin 1)) hα
    (join_separateLabels i) (φ := a) (ψ := ρ) (j := fun _ => (chainTests k H X).obj _)
    (t := fun _ => (chainTests k H X).obj _)
    (g := fun b => ReducedTest.mark (D.offPoint.obj_join i b))
    (gs := fun b => ReducedTest.mark (D.offPoint.obj_step b))
    (gt := fun b => ReducedTest.mark (D.offPoint.obj_two b))
    (u := fun _ b _ => (chainTests k H X).map (D.offPoint.toStep i b))
    (v := fun _ => (chainTests k H X).map (D.offPoint.toTwo i))
    (g'' := ReducedTest.mark D.obj_apart) (ξ := ξ) (y := fun _ => y) (z := z)
    (u'' := fun b _ => (chainTests k H X).map (D.apartToJoined i ≫ D.offPoint.toStep i b))
    (v'' := (chainTests k H X).map (D.apartToSeparated i ≫ D.separatedToOutput))
    (d := fun _ => n)
    (fun b _ => ?_) h' (fun _ _ => (chainTests k H X).map (D.apartToJoined i))
    ((chainTests k H X).map (D.apartToSeparated i))
    (fun _ _ => ReducedTest.keepsAlgebra_map (D.isMapOver_apartToJoined i))
    (fun _ _ => ReducedTest.keepsAlgebra_map D.isMapOver_separatedToTwo) (fun b _ => ?_)
    (ReducedTest.map_mark (D.isMapOver_apartToSeparated i) _ _) (fun _ _ => ?_)
    (fun _ _ _ _ _ => Functor.map_comp _ _ _) (Functor.map_comp _ _ _) (fun b _ => hn b)
    (I := Finset.univ) fun b => iff_of_true (Finset.mem_univ b)
      (comp_eq_some (index_join.{u + 1} 0 b) rfl)
  · exact key.of_crossing (c := (0 : Fin 1)) fun b _ => index_join i b
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    exact h
  · obtain rfl := Subsingleton.elim (α := Fin 1) 0 b
    exact ReducedTest.map_mark (D.isMapOver_apartToJoined i) _ _
  · exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ (D.apartToJoined_toTwo i)).trans
      (Functor.map_comp _ _ _))

/-- **The values of the joins differ by the sign of the output**, if the automorphisms of the steps
keep the classes. -/
theorem eq_of_separated {a : Fin 2 → (A ⟶ J)}
    [∀ i, (indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (SatakeTheory.join i) (a i)]
    [(indexFunctor (correspondenceFamily.proj ω β (moduleFamilyProj k))).IsHomLift
      (separateLabels 1) ρ] (hρ : a 0 ≫ ρ = a 1 ≫ ρ) {y z : Fin 2 → ClassTuple k}
    {z' : ClassTuple k}
    (h : ∀ i, D.offPoint.Value hG i (a i) ξ (y i)) (h' : ∀ i, D.SeparatedValue hG ρ (y i) (z i))
    {n : ℤ} (hn : ∀ b q, ((ξ b).cls q).1 = n)
    (ht : ∀ b, ReducedTest.Moves hG A (D.turn b) (D.offPoint.obj_step b) (D.offPoint.obj_step b)
      (ξ b) (ξ b))
    (hs : ReducedTest.Moves hG J' D.sign D.obj_output D.obj_output (z 0) z') : z 1 = z' := by
  have h₀ := D.apartValue_of_value hα (h 0) (h' 0) hn
  have h₁ := D.apartValue_of_value hα (h 1) (h' 1) hn
  rw [hρ] at h₀
  have hu (b : Fin 2) := ReducedTest.isHomLift_comp (D.isMapOver_apartToJoined 1)
    (D.offPoint.isMapOver_toStep 1 b)
  have hv := ReducedTest.isHomLift_comp (D.isMapOver_apartToSeparated 1)
    D.isMapOver_separatedToOutput
  have hm {C₁ C₂ C₃ C₄ : RootedChainPoint.{u, u + 1} k H X} {f : C₁ ⟶ C₂} {g : C₂ ⟶ C₃}
      {h : C₃ ⟶ C₄} {e : C₁ ⟶ C₄} (w : e = f ≫ g ≫ h) : (chainTests k H X).map (f ≫ g) ≫
        (chainTests k H X).map h = 𝟙 _ ≫ (chainTests k H X).map e := by
    rw [w, Category.id_comp, ← Functor.map_comp, Category.assoc]
  refine SpanValue.unique hα (fun b _ => ?_) h₁
    (SpanValue.map h₀ (𝟙 _) (Functor.map_id_comp _ _) (fun b hb => ?_) ?_ (fun b _ => ?_) ?_)
  · exact ReducedTest.keepsAlgebra_map (hu b)
  · exact (ReducedTest.map_mark (hu b) _ _).trans (congrArg _ (toFirst_toInputAt
      (join_separateLabels 1) _ _ hb))
  · exact (ReducedTest.map_mark hv _ _).trans (congrArg _ (toSecond_toOutput
      (join_separateLabels 1) _))
  · obtain ⟨w, ht⟩ := ht b
    exact ⟨_, w, hm (D.apartToJoined_toStep b), ht⟩
  · obtain ⟨w, hs⟩ := hs
    exact ⟨_, w, hm D.apartToSeparated_toOutput, hs⟩

end SatakeTheory.SignDiagram
