/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union

/-!
# Ribbon graphs with indexed strata

The arcs and coupons of a ribbon graph are numbered.  They are given here as families over finite
types.

## Main definitions

* `Supplements.GraphHQFT.indexedGraph`: the ribbon graph.
-/

open Set RibbonGraphB FurtherTheory.GraphHQFT
open scoped Manifold ContDiff

noncomputable section

namespace Supplements.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {W : HQFT.Cobordism.{0} 2} {ι κ : Type*} [Finite ι] [Finite κ]

theorem mem_map_equivFin {l : List (ι × Bool)} {r : Fin (Nat.card ι)} {e : Bool} :
    (r, e) ∈ l.map (Prod.map (Finite.equivFin ι) id) ↔ ((Finite.equivFin ι).symm r, e) ∈ l := by
  obtain ⟨r, rfl⟩ := (Finite.equivFin ι).surjective r
  rw [Equiv.symm_apply_apply]
  exact List.mem_map_of_injective ((Finite.equivFin ι).injective.prodMap Function.injective_id)
    (a := (r, e))

theorem forall_notMem_iff {legs : κ → Bool → List (ι × Bool)} {r : Fin (Nat.card ι)} {e : Bool} :
    (∀ c top, (r, e) ∉ (legs ((Finite.equivFin κ).symm c) top).map
      (Prod.map (Finite.equivFin ι) id)) ↔
        ∀ c top, ((Finite.equivFin ι).symm r, e) ∉ legs c top := by
  simp only [mem_map_equivFin]
  exact ((Finite.equivFin κ).symm.surjective.forall
    (p := fun c => ∀ top, ((Finite.equivFin ι).symm r, e) ∉ legs c top)).symm

/-- **The ribbon graph with the arcs `arc` and the coupons `coupon`**, which are numbered in any
way. -/
def indexedGraph (legs : κ → Bool → List (ι × Bool)) (arc : ι → ℝ × ℝ × ℝ → W.W)
    (coupon : κ → ℝ × ℝ × ℝ → W.W)
    (isThick_arc : ∀ r, IsThick W {e | ∀ c top, (r, e) ∉ legs c top} (arc r))
    (isThick_coupon : ∀ c, IsThick W ∅ (coupon c))
    (arc_eq_coupon : ∀ c top (i : Fin (legs c top).length), ∃ δ > 0,
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1, ∀ t : ℝ, |t| < δ →
        arc ((legs c top).get i).1 (s, level ((legs c top).get i).2 + t, z) =
          coupon c (joint (legs c top).length i ((legs c top).get i).2 top s t z))
    (coupon_disjoint : Pairwise fun c c' => Disjoint (coupon c '' box) (coupon c' '' box))
    (arc_disjoint : Pairwise fun r r' => Disjoint (arc r '' box) (arc r' '' box))
    (arc_coupon : ∀ r c, ∀ p ∈ box, ∀ q ∈ box, arc r p = coupon c q →
      ∃ e top, (r, e) ∈ legs c top ∧ p.2.1 = level e)
    (end_notMem : ∀ r e, (∀ c top, (r, e) ∉ legs c top) →
      arc r (1 / 2, level e, 0) ∉ boundaryPoints W) : RibbonGraph W where
  arcs := Nat.card ι
  coupons := Nat.card κ
  legs c top := (legs ((Finite.equivFin κ).symm c) top).map (Prod.map (Finite.equivFin ι) id)
  arc r := arc ((Finite.equivFin ι).symm r)
  coupon c := coupon ((Finite.equivFin κ).symm c)
  isThick_arc r := by
    simp only [forall_notMem_iff]
    exact isThick_arc _
  isThick_coupon c := isThick_coupon _
  arc_eq_coupon c top i := by
    have hl := List.length_map (as := legs ((Finite.equivFin κ).symm c) top)
      (Prod.map (Finite.equivFin ι) id)
    obtain ⟨δ, hδ, H⟩ := arc_eq_coupon _ top (i.cast hl)
    refine ⟨δ, hδ, fun s hs z hz t ht => ?_⟩
    rw [get_map, Prod.map_fst, Equiv.symm_apply_apply]
    exact (H s hs z hz t ht).trans (congrArg (fun n => coupon _ (joint n i _ top s t z)) hl.symm)
  coupon_disjoint c c' h := coupon_disjoint ((Finite.equivFin κ).symm.injective.ne h)
  arc_disjoint r r' h := arc_disjoint ((Finite.equivFin ι).symm.injective.ne h)
  arc_coupon r c p hp q hq h := by
    obtain ⟨e, top, hm, he⟩ := arc_coupon _ _ p hp q hq h
    exact ⟨e, top, mem_map_equivFin.2 hm, he⟩
  end_notMem r e h := end_notMem _ e (forall_notMem_iff.1 h)

end Supplements.GraphHQFT
