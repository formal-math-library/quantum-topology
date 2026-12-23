/-
The number of points of the bottom of a cutting to the left of the feet of a coupon.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord

/-!
# Counting the points to the left of the feet of a coupon

The bottom of a cutting of a ribbon diagram consists of the points of the bottom of the diagram
followed by the feet of the coupons, in the order of the cutting. Hence the points of the bottom
of the cutting that lie to the left of the leftmost foot of a coupon `c` are the points of the
bottom of the diagram and the feet of the coupons that come before `c`; their number is the
length of the word of the bottom of the diagram followed by the words of the feet of these
coupons (`RibbonGraphB.Diagram.Cutting.ncard_lt_foot`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V}

/-- The feet of a list of coupons are as many as the letters of the words of their feet. -/
theorem TailSystem.length_flatMap_footList {D : Diagram A B} (τ : D.TailSystem)
    (σ : List (Fin D.graph.coupons)) :
    (σ.flatMap τ.footList).length = (D.footWords σ).length := by
  induction σ with
  | nil => rfl
  | cons c σ ih =>
    rw [List.flatMap_cons, List.length_append, ih, footWords, List.length_append,
      ← τ.map_footList c, List.length_map]

/-- **The points to the left of the feet of a coupon.** Let the coupon `c` come after the
coupons of the list `σ₁` in the order of a cutting, and let `ℓ` be the leg of `c` with the
leftmost foot. The points of the bottom of the cutting to the left of this foot are as many as
the letters of the word of the bottom of the diagram followed by the words of the feet of the
coupons of `σ₁`. -/
theorem Cutting.ncard_lt_foot {W : Diagram A B} (X : W.Cutting) {c : Fin W.graph.coupons}
    {σ₁ σ₂ : List (Fin W.graph.coupons)} (hσ : X.order = σ₁ ++ c :: σ₂) (ℓ : W.graph.Leg)
    (hℓ : ℓ.coupon = c)
    (hmin : ∀ ℓ' : W.graph.Leg, ℓ'.coupon = c → (X.tails.foot ℓ).1.2 ≤ (X.tails.foot ℓ').1.2) :
    {a | a ∈ X.bottom.pts ∧ a.1.2 < (X.tails.foot ℓ).1.2}.ncard =
      (A.colWord ++ W.footWords σ₁).length := by
  classical
  have hord : X.tails.IsFootOrder (σ₁ ++ c :: σ₂) := hσ ▸ X.isFootOrder
  have hpl : X.bottom.pointList =
      (A.pointList ++ σ₁.flatMap X.tails.footList) ++
        (X.tails.footList c ++ σ₂.flatMap X.tails.footList) := by
    rw [X.tails.pointList_eq hord X.isRightFooted X.isCut.pts_eq, List.flatMap_append,
      List.flatMap_cons, List.append_assoc]
  obtain ⟨-, hp2, hp3⟩ := List.pairwise_append.1 hord.2
  have hfl : X.tails.footLeft c < (X.tails.foot ℓ).1.2 := by
    have h := X.tails.footLeft_lt_foot ℓ
    rwa [hℓ] at h
  -- the points to the left of the foot are the members of the first part of the list
  have hset : {a | a ∈ X.bottom.pts ∧ a.1.2 < (X.tails.foot ℓ).1.2} =
      ↑(A.pointList ++ σ₁.flatMap X.tails.footList).toFinset := by
    ext a
    rw [mem_ofPred_eq, ← X.bottom.mem_pointList, hpl, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨ha, hlt⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact ha
      · exfalso
        rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨ℓ', hℓ', rfl⟩ := X.tails.mem_footList.1 ha
          exact absurd hlt (not_lt.2 (hmin ℓ' hℓ'))
        · obtain ⟨c', hc', hac'⟩ := List.mem_flatMap.1 ha
          obtain ⟨ℓ', rfl, rfl⟩ := X.tails.mem_footList.1 hac'
          have h1 := (List.pairwise_cons.1 hp2).1 _ hc'
          have h2 := X.tails.footLeft_lt_foot ℓ'
          have h3 := X.tails.foot_lt_footRight ℓ
          rw [hℓ] at h3
          linarith
    · intro ha
      refine ⟨List.mem_append_left _ ha, ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact (X.isRightFooted a (A.mem_pointList.1 ha) c).trans hfl
      · obtain ⟨c', hc', hac'⟩ := List.mem_flatMap.1 ha
        obtain ⟨ℓ', rfl, rfl⟩ := X.tails.mem_footList.1 hac'
        have h1 := hp3 _ hc' c (List.mem_cons_self ..)
        have h2 := X.tails.foot_lt_footRight ℓ'
        linarith
  have hnd : (A.pointList ++ σ₁.flatMap X.tails.footList).Nodup := by
    have h1 : (A.pointList ++ σ₁.flatMap X.tails.footList).Pairwise Boundary.Before :=
      (List.pairwise_append.1 (hpl ▸ X.bottom.pairwise_pointList)).1
    refine h1.imp ?_
    rintro a b hab rfl
    rcases hab with h | ⟨-, h⟩
    · exact lt_irrefl _ h
    · exact lt_irrefl _ h
  rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnd, List.length_append,
    List.length_append, X.tails.length_flatMap_footList, Boundary.colWord, List.length_map]

end Diagram

end RibbonGraphB
