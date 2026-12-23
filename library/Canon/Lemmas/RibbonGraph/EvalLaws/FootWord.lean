/-
The word of colours of the bottom of a ribbon diagram cut along a system of tails.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue
import Canon.Lemmas.RibbonGraph.Tail.Chart

/-!
# The word of the bottom of a cut diagram

When a ribbon diagram is cut along a system of tails, the bottom of the diagram that is left
consists of the points of the bottom of the diagram and of the feet of the tails. If the feet
lie to the right of the points of the bottom, and the coupons are listed in the order of their
feet, then the points of the new bottom are read as the points of the old bottom followed by
the feet of the coupons of the list, and the feet of a coupon are read in the order of the
columns of its band: the ribbons of the bottom base in the reversed order, then the ribbons of
the top base. Hence the word of colours of the new bottom is the word of the old bottom followed
by the word of the feet of the list of coupons.

* `RibbonGraphB.Diagram.TailSystem.footList`: the feet of a coupon, from left to right.
* `RibbonGraphB.Diagram.TailSystem.pointList_eq`: the list of the points of the bottom of a
  cut diagram.
* `RibbonGraphB.Diagram.TailSystem.colWord_eq`: the word of the bottom of a cut diagram.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {D : Diagram A B}

namespace TailSystem

variable (τ : D.TailSystem)

/-- The position on the centre line of the foot of a leg. -/
theorem foot_fst_snd (ℓ : D.graph.Leg) :
    (τ.foot ℓ).1.2 = (τ ℓ.coupon).shift + τ.legColumn ℓ := rfl

/-- The feet of a coupon lie to the right of the left end of the interval of the coupon. -/
theorem footLeft_lt_foot (ℓ : D.graph.Leg) : τ.footLeft ℓ.coupon < (τ.foot ℓ).1.2 := by
  have h := (τ.legColumn_mem ℓ).1
  rw [foot_fst_snd, footLeft]
  linarith

/-- The feet of a coupon lie to the left of the right end of the interval of the coupon. -/
theorem foot_lt_footRight (ℓ : D.graph.Leg) : (τ.foot ℓ).1.2 < τ.footRight ℓ.coupon := by
  have h := (τ.legColumn_mem ℓ).2
  rw [foot_fst_snd, footRight]
  linarith

/-- **The feet of a coupon, from left to right**: the feet of the legs of the bottom base in the
reversed order, then the feet of the legs of the top base. -/
def footList (c : Fin D.graph.coupons) : List ((ℝ × ℝ) × (ℝ × ℝ) × V × Bool) :=
  (List.finRange (D.graph.legs c false).length).reverse.map (fun i => τ.foot ⟨c, false, i⟩) ++
    (List.finRange (D.graph.legs c true).length).map fun i => τ.foot ⟨c, true, i⟩

/-- The list of the feet of a coupon holds exactly the feet of its legs. -/
theorem mem_footList {c : Fin D.graph.coupons} {a : (ℝ × ℝ) × (ℝ × ℝ) × V × Bool} :
    a ∈ τ.footList c ↔ ∃ ℓ : D.graph.Leg, ℓ.coupon = c ∧ τ.foot ℓ = a := by
  constructor
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      exact ⟨⟨c, false, i⟩, rfl, rfl⟩
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 h
      exact ⟨⟨c, true, i⟩, rfl, rfl⟩
  · rintro ⟨⟨c, top, i⟩, rfl, rfl⟩
    cases top
    · exact List.mem_append_left _
        (List.mem_map.2 ⟨i, List.mem_reverse.2 (List.mem_finRange i), rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩)

/-- The feet of a coupon are listed from left to right. -/
theorem pairwise_footList (c : Fin D.graph.coupons) :
    (τ.footList c).Pairwise fun a a' => a.1.2 < a'.1.2 := by
  rw [footList, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    refine (List.pairwise_lt_finRange _).imp ?_
    intro i j hij
    exact (add_lt_add_iff_left _).2 (τ.legColumn_bottom_lt hij)
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp ?_
    intro i j hij
    exact (add_lt_add_iff_left _).2 (τ.legColumn_top_lt hij)
  · intro a ha a' ha'
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha'
    exact (add_lt_add_iff_left _).2 (τ.legColumn_bottom_lt_top i j)

/-- The colours and the directions of the feet of a coupon, from left to right, form the word
of the feet of the coupon. -/
theorem map_footList (c : Fin D.graph.coupons) :
    (τ.footList c).map (fun a => (a.2.2.1, a.2.2.2)) = D.footWord c := by
  have key : ∀ top : Bool,
      (List.finRange (D.graph.legs c top).length).map
        (fun i => ((τ.foot ⟨c, top, i⟩).2.2.1, (τ.foot ⟨c, top, i⟩).2.2.2)) =
      D.baseWord c top := by
    intro top
    have h := congrArg
      (List.map fun b : Fin D.graph.ribbons × Bool =>
        (D.colouring.ribbon b.1, D.graph.upward b false))
      (List.map_get_finRange (D.graph.legs c top))
    rw [List.map_map] at h
    exact h
  rw [footList, footWord, List.map_append, List.map_map, List.map_map, List.map_reverse,
    ← key false, ← key true]
  rfl

/-- **The points of the bottom of a cut diagram.** Let the feet of a system of tails lie to the
right of the points of the bottom `A` of the diagram, and let the list `σ` hold the coupons in
the order of their feet. A boundary whose points are the points of `A` and the feet is read as
the points of `A` followed by the feet of the coupons of `σ`, each from left to right. -/
theorem pointList_eq {σ : List (Fin D.graph.coupons)} (hσ : τ.IsFootOrder σ)
    (hr : τ.IsRightFooted) {A' : Boundary V} (h : A'.pts = A.pts ∪ τ.feet) :
    A'.pointList = A.pointList ++ σ.flatMap τ.footList := by
  refine (Boundary.eq_pointList A' ?_ ?_).symm
  · rw [List.pairwise_append]
    refine ⟨A.pairwise_pointList, ?_, ?_⟩
    · rw [List.pairwise_flatMap]
      refine ⟨fun c _ => (τ.pairwise_footList c).imp fun h => Or.inl h, ?_⟩
      refine hσ.2.imp ?_
      intro c c' hcc' a ha a' ha'
      obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 ha
      obtain ⟨ℓ', rfl, rfl⟩ := τ.mem_footList.1 ha'
      exact Or.inl (((τ.foot_lt_footRight ℓ).trans hcc').trans (τ.footLeft_lt_foot ℓ'))
    · intro a ha a' ha'
      obtain ⟨c, -, hc⟩ := List.mem_flatMap.1 ha'
      obtain ⟨ℓ, rfl, rfl⟩ := τ.mem_footList.1 hc
      exact Or.inl ((hr a (A.mem_pointList.1 ha) ℓ.coupon).trans (τ.footLeft_lt_foot ℓ))
  · intro a
    rw [h, List.mem_append, Boundary.mem_pointList, List.mem_flatMap, mem_union]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨c, -, hc⟩
      obtain ⟨ℓ, -, rfl⟩ := τ.mem_footList.1 hc
      exact mem_range_self ℓ
    · rintro ⟨ℓ, rfl⟩
      exact ⟨ℓ.coupon, hσ.1 ℓ.coupon, τ.mem_footList.2 ⟨ℓ, rfl, rfl⟩⟩

/-- **The word of the bottom of a cut diagram.** Let the feet of a system of tails lie to the
right of the points of the bottom `A` of the diagram, and let the list `σ` hold the coupons in
the order of their feet. The word of colours of a boundary whose points are the points of `A`
and the feet is the word of `A` followed by the word of the feet of the list `σ`. -/
theorem colWord_eq {σ : List (Fin D.graph.coupons)} (hσ : τ.IsFootOrder σ)
    (hr : τ.IsRightFooted) {A' : Boundary V} (h : A'.pts = A.pts ∪ τ.feet) :
    A'.colWord = A.colWord ++ D.footWords σ := by
  rw [Boundary.colWord, τ.pointList_eq hσ hr h, List.map_append, D.footWords_eq_flatten,
    List.flatMap_def, List.map_flatten, List.map_map]
  congr 2
  exact List.map_congr_left fun c _ => τ.map_footList c

end TailSystem

end Diagram

end RibbonGraphB

end
