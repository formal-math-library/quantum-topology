/-
The conjugation of a component pushes its base point.
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Conjugate
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Basepoints.Loop

/-!
# The conjugation of a component pushes its base point

An isotopy off the graph moves the base point of one closed component, along a way whose image in
`X` is a loop with some element of `G`.  For the conjugation of this component by this element the
conditions for the isomorphism `pushIso` hold.

## Main results

* `Supplements.GraphHQFT.exists_rep_conjugateOn`: the class of the maps.
* `Supplements.GraphHQFT.differsBy_weight`: the elements of the ways.
-/

open Set Topology TopologicalSpace CategoryTheory MonoidalCategory TensorCat RibbonGraphB Clasper
  FundamentalGroup
open FurtherTheory.GraphHQFT
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : Concat X x ≃* G}
  {Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {B : Basing Q.toXGraph h}
  {ψ : SupportedIsotopy (𝓡∂ (2 + 1)) Q.space.W} (hψ : Disjoint ψ.support Q.graph.support)
  (hp : ψ.toFun 1 '' Q.points = B.points) (hφ : HasPushes φ) {D : Clopens Q.space.W}
  (hD : ψ.support ⊆ D) {p : Q.Point} (hpD : ∀ q : Q.Point, (q : Q.space.W) ∈ D ↔ q = p)

include hφ hD hpD

/-- At the end of the isotopy the map is that of the conjugated graph. -/
theorem exists_rep_conjugateOn (hc : IsCollapsible p.1) :
    ∃ g : (Q.conjugateOn (φ (Concat.mk (slideLoop hψ hp p))) D).mapClass.Rep,
      ∀ w, g.1.1 w = h.1.1 (slideAt hψ 1 w) := by
  classical
  have h₁ := (hφ (φ (Concat.mk (slideLoop hψ hp p)))).2.comp h.1.1 (h.1.2 p.1 p.2)
  rw [φ.symm_apply_apply] at h₁
  have H := h₁.symm.trans (homotopicAlong_slide hψ hp p)
  rw [inv_mul_cancel] at H
  let g : HQFT.BasedMap X x ↥Q.graph.supportᶜ
      (Subtype.val ⁻¹' (boundaryPoints Q.space ∪ Q.points)) :=
    ⟨h.1.1.comp (slideAt hψ 1), fun w hw => B.map_eq _ (slidePoint hψ hp ⟨w, hw⟩).2⟩
  refine ⟨⟨g, Eq.trans (Quotient.sound ?_) (congrArg₂ (piecewiseClass (Q.offGraph D))
    (congrArg (compClass _) h.2) h.2)⟩, fun w => rfl⟩
  refine (homotopicRel_of_clopens (Q.offGraph D) (H.homotopicRel hc) (fun z hz hzD => ?_)
    (fun z hz => ?_) (fun z hz => rfl) fun z hz => ?_).symm
  · exact congrArg Subtype.val ((hpD ⟨z, hz⟩).1 hzD)
  · exact if_pos hz
  · refine (if_neg hz).trans (congrArg h.1.1 (Subtype.ext ?_))
    exact (ψ.fixed 1 _ fun h => hz (hD h)).symm

/-- The ways of the base points differ from constant paths by the elements that act on the
colours. -/
theorem differsBy_weight (q : Q.Point) :
    GGraph.DiffersBy φ B.graph.rep h (.refl (slidePoint hψ hp q).1) (way hψ hp q)
      (weight (φ (Concat.mk (slideLoop hψ hp p))) D q) := by
  classical
  have H := differsBy_way (φ := φ) hψ hp q
  by_cases hq : q = p
  · subst hq
    have hs : GGraph.side D q = true := decide_eq_true ((hpD q).2 rfl)
    rwa [weight, hs, pieceWeight, cond_true, (hφ _).1]
  · have hq' := mt (hpD q).1 hq
    have hs : GGraph.side D q = false := decide_eq_false hq'
    have hl : slideLoop hψ hp q = .refl x := Path.ext <| funext fun t =>
      (congrArg h.1.1 (Subtype.ext (ψ.fixed t _ fun h => hq' (hD h)))).trans (h.1.2 q.1 q.2)
    have h₁ : Concat.mk (.refl x) = 1 := rfl
    rwa [weight, hs, pieceWeight, cond_false, ← inv_one, ← map_one φ, ← h₁, ← hl]

end Supplements.GraphHQFT

end
