import Canon.Lemmas.InfinityCat.Operators.ProductHomotopy
import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres

/-!
# Families of objects of full simplicial subsets

An equivalence with a product restricts to one with the product of full simplicial subsets of the
factors.

## Main results

* `SatakeTheory.isEquivalence_piLift_fullMap`
-/

universe w

open CategoryTheory Limits SSet Simplicial Opposite InfinityCat LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- **An equivalence with a product** restricts to the objects whose components are in given sets
and the product of these sets. -/
theorem isEquivalence_piLift_fullMap {V : SSet.{w}} {I : Type} {S : I → SSet.{w}} {F : ∀ i, V ⟶ S i}
    (h : IsEquivalence (Pi.lift F)) {P : Set (V _⦋0⦌)} {Q : ∀ i, Set ((S i) _⦋0⦌)}
    (hQ : ∀ i a b (g : Edge a b), InfinityCat.IsInvertibleEdge g → b ∈ Q i → a ∈ Q i)
    (hP : ∀ v, v ∈ P ↔ ∀ i, (F i).app _ v ∈ Q i) :
    IsEquivalence
      (Pi.lift fun i => fullMap (P := P) (Q := Q i) (F i) fun v hv => (hP v).1 hv i) := by
  let j := Limits.Pi.map fun i => (InfinityCat.fullSubcomplex (S i) (Q i)).ι
  have hj : ∀ i, j ≫ Pi.π _ i = Pi.π _ i ≫ (InfinityCat.fullSubcomplex (S i) (Q i)).ι :=
    fun i => Pi.map_π _ i
  have hv : ∀ i (v : V _⦋0⦌), (Pi.π S i).app _ ((Pi.lift F).app _ v) = (F i).app _ v := fun i v =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (Pi.lift_π F i) _) v
  refine isEquivalence_of_range_eq_fullSubcomplex h
    (Q := {y | ∀ i, (Pi.π S i).app _ y ∈ Q i})
    (fun a b g hg hb i => hQ i _ _ _ (hg.map (Pi.π S i)) (hb i)) j ?_ (Set.ext fun v => ?_) ?_
  · refine le_antisymm (range_le_fullSubcomplex _ fun y i => ?_) fun d y hy => ?_
    · rw [← NatTrans.comp_app_apply, hj]
      exact (vertex_mem_fullSubcomplex_iff _).1
        ((Pi.π (fun i => (InfinityCat.fullSubcomplex (S i) (Q i) : SSet.{w})) i).app _ y).2
    · induction d using Opposite.rec with | op d
      induction d using SimplexCategory.rec with | _ n
      let z : ∀ i, (InfinityCat.fullSubcomplex (S i) (Q i) : SSet.{w}) _⦋n⦌ := fun i =>
        ⟨(Pi.π S i).app _ y, fun v => by rw [← NatTrans.naturality_apply]; exact hy v i⟩
      refine ⟨Operators.piSimplex z, Operators.piSimplex_ext fun i => ?_⟩
      rw [← NatTrans.comp_app_apply, hj, NatTrans.comp_app_apply, Operators.π_piSimplex]
      rfl
  · rw [hP]
    exact forall_congr' fun i => by rw [← hv]
  · refine Pi.hom_ext _ _ fun i => ?_
    simp only [Category.assoc, hj, Pi.lift_π, Pi.lift_π_assoc, fullMap_ι]

end SatakeTheory

end
