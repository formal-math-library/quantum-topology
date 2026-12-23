import Canon.Lemmas.LanglandsTheory.Hecke.OutputPart
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.LiftedChainMaps
import Canon.Lemmas.MainEquivalence.Isogeny.ReachedChains
import Canon.Lemmas.MainEquivalence.Isogeny.TwoSteps

/-!
# Two steps, one of which is induced

Let a chain of two modifications at a point be given over an algebraically closed field, for the
second group of a homomorphism along which arcs split.  Suppose that the chain of its ends is
induced by one for the first group, and so is one of the two steps.  Then moves that come from the
first group lead from the first bundle to the two others.

## Main results

* `MainEquivalence.IsReached.cut`: the bundles of an induced part.
* `MainEquivalence.exists_forall_isReached`: the three bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral FactorisationOperation
open LanglandsTheory (aroundAll)
open LanglandsTheory.Hecke (topNode le_topNode lift_startNode lift_endNode)
open LanglandsTheory.ChainMoves (Disc)

namespace MainEquivalence

section Nodes

variable {ρ ρ' : FactorisationOperation.{u + 1}}

/-- Nodes around all labels with the inputs of a lift. -/
theorem aroundAll_eq_lift {f : ρ ⟶ ρ'} (hf : Function.Surjective (labelMap f)) {c : ChainNode ρ'}
    {n : ChainNode ρ} (h : n.inputs = ((aroundAll c ∅).lift f).inputs) :
    aroundAll n ∅ = (aroundAll c ∅).lift f :=
  ChainNode.ext (Set.image_univ.trans hf.range_eq).symm (Set.image_empty _).symm h

/-- The discs of an operation with one label have one point. -/
theorem card_points_disc {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
    [Subsingleton (Label ρ)] {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
    {n : ChainNode ρ} (hn : n.support.Nonempty) : (n.disc x).points.card = 1 := by
  obtain ⟨j, hj⟩ := hn
  refine Finset.card_eq_one.2 ⟨x j, Finset.ext fun q => ?_⟩
  rw [Finset.mem_singleton]
  refine ⟨fun hq => ?_, fun hq => (ChainNode.mem_pointsAt _).2 ⟨j, hj, hq.symm⟩⟩
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact congrArg x (Subsingleton.elim _ _)

/-- A cut of a part is reached when this holds for all nodes with the inputs of its lift. -/
theorem isReached_iff_forall {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁]
    [CommRing H₂] [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))}
    [IsProper X.hom] {A : ChainPoint.{u, u + 1} X (hopfGroup k H₂)} {l N : ChainNode A.operation}
    {hl : l ≤ N} {r : Disc A l ⟶ (A.torsor l).tot} {hr : r ≫ (A.torsor l).proj = 𝟙 _}
    {f : A.operation ⟶ ρ} (hf : Function.Surjective (labelMap f)) {c : ChainNode ρ}
    {U : Set (Fin A.operation.src.index.card)} (hU : ((aroundAll c ∅).lift f).inputs = U) :
    IsReached φ hl hr ((aroundAll c ∅).lift f) ↔
      ∀ n : ChainNode A.operation, n.inputs = U → IsReached φ hl hr (aroundAll n ∅) := by
  subst hU
  exact ⟨fun h n hn => aroundAll_eq_lift hf hn ▸ h, fun h =>
    aroundAll_eq_lift hf (n := (aroundAll c ∅).lift f) rfl ▸ h _ rfl⟩

end Nodes

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [Algebra.FiniteType k H₁] [CommRing H₂] [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (hφ : SplitsArcs φ X)
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  {A : ChainPoint.{u, u + 1} X (hopfGroup k H₂)} [Subsingleton (Label A.operation)]
  (e : A.algebra ≅ CommAlgCat.of k K) {l N : ChainNode A.operation} {hl : l ≤ N}
  {r : Disc A l ⟶ (A.torsor l).tot} {hr : r ≫ (A.torsor l).proj = 𝟙 _}

include hφ e

/-- **The cuts of an induced part are reached together** over algebraically closed fields. -/
theorem IsReached.cut (hN : N.punctured = Set.univ) {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
    {T : InducedBundles φ F} (m : ChainPoint.Hom A T.chain) (hm : IsIso m.map)
    {c c' : ChainNode F.operation} (hc : IsReached φ hl hr ((aroundAll c ∅).lift m.operation)) :
    IsReached φ hl hr ((aroundAll c' ∅).lift m.operation) := by
  have hs (c : ChainNode F.operation) := exists_section_of_isAlgClosed
    (D := (aroundAll c ∅).disc F.points) (by simp [ChainNode.pointsAt])
      ((asIso m.map).symm ≪≫ e) (F.torsor (aroundAll c ∅))
  obtain ⟨s, hs₁⟩ := hs c
  obtain ⟨s', hs₂⟩ := hs c'
  exact hc.step m (le_topNode c.isHecke c ∅) (le_topNode c.isHecke c' ∅)
    ⟨fun j _ => ⟨(0 : Fin ((colour F.operation).size + 1)), trivial, Subsingleton.elim _ _⟩,
      fun j _ _ => hN.ge trivial, fun _ _ j _ _ => hN.ge trivial⟩
    (fun a => by
      obtain ⟨b, z, hb, hz⟩ := hφ (by simp [ChainNode.pointsAt, ChainNode.lift])
        (card_points_disc A.points ((Set.univ_nonempty).image _)) e a
      exact ⟨b, z, (MonObj.comp_mul _ _ _).symm.trans (congrArg (_ ≫ ·) hb), hz _⟩) hs₁ hs₂

/-- **All cuts of a chain of two steps are reached** from the first one if the chain of the ends and
one of the steps are induced. -/
theorem exists_forall_isReached [Algebra.FiniteType k H₂] (hA : A.operation = twoSteps)
    (hA' : (colour A.operation).isHecke = true) {B : ChainPoint.{u, u + 1} X (hopfGroup k H₁)}
    {S : InducedBundles φ B} (t : ChainPoint.Hom A S.chain) (ht : IsIso t.map)
    (hB : (colour B.operation).isHecke = true)
    (hb : inputsBelow t.operation = heckeInputs A.operation)
    {F : ChainPoint.{u, u + 1} X (hopfGroup k H₁)} {T : InducedBundles φ F}
    (m : ChainPoint.Hom A T.chain) (hm : IsIso m.map) (hF : (colour F.operation).isHecke = true)
    {a : Fin A.operation.src.index.card} (ha : inputsBelow m.operation = {a}) :
    ∃ (l : ChainNode A.operation) (hl : l ≤ (topNode hA').lift (𝟙 _))
      (r : Disc A l ⟶ (A.torsor l).tot) (hr : r ≫ (A.torsor l).proj = 𝟙 _),
      ∀ c : ChainNode A.operation, IsReached φ hl hr ((aroundAll c ∅).lift (𝟙 _)) := by
  let l := aroundAll (ChainPoint.startNode hA') ∅
  have hl : l ≤ (topNode hA').lift (𝟙 _) :=
    (le_topNode hA' l ∅).trans (ChainNode.lift_id (topNode hA')).ge
  have hN : ((topNode hA').lift (𝟙 _)).punctured = Set.univ :=
    congrArg ChainNode.punctured (ChainNode.lift_id (topNode hA'))
  obtain ⟨r, hr⟩ := exists_section_of_isAlgClosed (D := l.disc A.points)
    (by simp [l, ChainNode.pointsAt]) e (A.torsor l)
  refine ⟨l, hl, r, hr, ?_⟩
  have hs {ρ : FactorisationOperation.{u + 1}} (f : A.operation ⟶ ρ) :
      Function.Surjective (labelMap f) := fun j =>
    ⟨(0 : Fin ((colour ρ).size + 1)), Subsingleton.elim _ _⟩
  let Q (U : Set (Fin A.operation.src.index.card)) : Prop :=
    ∀ n : ChainNode A.operation, n.inputs = U → IsReached φ hl hr (aroundAll n ∅)
  have q₀ : Q ∅ := fun n hn => (congrArg (IsReached φ hl hr)
    (ChainNode.ext rfl rfl hn : aroundAll n ∅ = l)).mpr (isReached_self φ hl hr)
  have q₁ : Q (heckeInputs A.operation) :=
    (isReached_iff_forall (hs t.operation) (c := ChainPoint.endNode hB)
      (congrArg ChainNode.inputs (lift_endNode hb (hs _) hB))).1
        (IsReached.cut hφ e hN t ht ((isReached_iff_forall (hs t.operation)
          (c := ChainPoint.startNode hB)
            (congrArg ChainNode.inputs (lift_startNode hb (hs _) hB))).2 q₀))
  have q₂ : Q (predecessors A.operation {a}) ↔ Q ({a} ∪ predecessors A.operation {a}) := by
    refine (isReached_iff_forall (hs m.operation) (c := ChainPoint.startNode hF) ?_).symm.trans
      (Iff.trans ⟨IsReached.cut hφ e hN m hm, IsReached.cut hφ e hN m hm⟩
        (isReached_iff_forall (hs m.operation) (c := ChainPoint.endNode hF) ?_))
    · change inputsOver m.operation ∅ ∪ _ = _
      rw [ha, Set.union_eq_right]
      exact fun _ h => h.2.elim fun _ h => h.1.elim
    · change inputsOver m.operation (heckeInputs F.operation) ∪ _ = _
      rw [ha, ← ha]
      refine congrArg (· ∪ _) (Set.Subset.antisymm (fun _ => mem_inputsBelow) ?_)
      exact fun b ⟨hk, b', _, hb, hr⟩ =>
        ⟨hk, b', ⟨m.operation.pre.hecke_of_meets hb hk, hr⟩, hb, hr⟩
  exact fun c => (ChainNode.lift_id (aroundAll c ∅)).symm ▸
    forall_inputs_twoSteps hA q₀ q₁ q₂ c.mem_of_precedes c rfl

end MainEquivalence
