/-
No point of the bottom of a cutting lies between the two feet of a mark.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.CutSite
import Canon.Lemmas.RibbonGraph.EvalLaws.CutValue

/-!
# The feet of a mark in the bottom of a cutting

The bottom of a cutting of a ribbon diagram consists of the points of the bottom of the diagram
and of the feet of the legs of the coupons. The points of the bottom of the diagram lie on the
left of all the feet, and the feet of two different coupons lie in disjoint intervals. A mark
has one leg on each base, so that it has two feet, and no other point of the bottom of the
cutting lies between them.

## Main results

* `RibbonGraphB.Diagram.TailSystem.footRight_lt_footLeft_or`: the feet of two different coupons
  of a system of tails with its feet in an order lie in disjoint intervals.
* `RibbonGraphB.Diagram.Cutting.forall_le_or_le_of_isMark`: no point of the bottom of a cutting
  lies strictly between the two feet of a mark.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V} {W : Diagram A B}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- The feet of two different coupons of a system of tails whose feet are in the order of a
list lie in disjoint intervals of the centre line: one of the intervals is on the left of the
other. -/
theorem TailSystem.IsFootOrder.footRight_lt_footLeft_or {τ : W.TailSystem}
    {σ : List (Fin W.graph.coupons)} (h : τ.IsFootOrder σ) {c c' : Fin W.graph.coupons}
    (hc : c ≠ c') :
    τ.footRight c < τ.footLeft c' ∨ τ.footRight c' < τ.footLeft c := by
  have : Std.Symm fun c₁ c₂ : Fin W.graph.coupons =>
      τ.footRight c₁ < τ.footLeft c₂ ∨ τ.footRight c₂ < τ.footLeft c₁ :=
    ⟨fun _ _ h' => h'.symm⟩
  exact (h.2.imp (S := fun c₁ c₂ =>
    τ.footRight c₁ < τ.footLeft c₂ ∨ τ.footRight c₂ < τ.footLeft c₁) Or.inl).forall
      (h.1 c) (h.1 c') hc

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- **No point of the bottom of a cutting lies between the two feet of a mark.** A point of
the bottom of a cutting lies on the foot of the leg at the bottom base of a mark or on its
left, or on the foot of the leg at the top base of the mark or on its right. -/
theorem Cutting.forall_le_or_le_of_isMark (X : W.Cutting) {c : Fin W.graph.coupons}
    {x₀ x₁ : ℝ} (hm : W.IsMark c x₀ x₁) (i : Fin (W.graph.legs c false).length)
    (j : Fin (W.graph.legs c true).length) :
    ∀ a ∈ X.bottom.pts, a.1.1 = 1 / 2 →
      a.1.2 ≤ (X.tails c).shift + X.tails.legColumn ⟨c, false, i⟩ ∨
        (X.tails c).shift + X.tails.legColumn ⟨c, true, j⟩ ≤ a.1.2 := by
  intro a ha _
  have hi := X.tails.legColumn_mem ⟨c, false, i⟩
  have hj := X.tails.legColumn_mem ⟨c, true, j⟩
  rw [X.isCut.pts_eq] at ha
  rcases ha with ha | ⟨ℓ, rfl⟩
  · -- a point of the bottom of the diagram is on the left of all the feet
    have h := X.isRightFooted a ha c
    unfold TailSystem.footLeft at h
    exact Or.inl (by linarith [hi.1])
  · obtain ⟨c', top, k⟩ := ℓ
    have hk := X.tails.legColumn_mem ⟨c', top, k⟩
    by_cases hc : c' = c
    · -- a foot of the mark is one of its two feet
      subst hc
      cases top
      · have e : k = i := Fin.ext (by have := hm.length_legs false; omega)
        rw [e]
        exact Or.inl le_rfl
      · have e : k = j := Fin.ext (by have := hm.length_legs true; omega)
        rw [e]
        exact Or.inr le_rfl
    · -- the feet of another coupon are on one side of the feet of the mark
      have hfoot : (X.tails.foot ⟨c', top, k⟩).1.2 =
          (X.tails c').shift + X.tails.legColumn ⟨c', top, k⟩ := rfl
      rw [hfoot]
      rcases X.isFootOrder.footRight_lt_footLeft_or hc with h | h
      · unfold TailSystem.footRight TailSystem.footLeft at h
        exact Or.inl (by linarith [hk.2, hi.1])
      · unfold TailSystem.footRight TailSystem.footLeft at h
        exact Or.inr (by linarith [hk.1, hj.2])

end Diagram

end RibbonGraphB

end
