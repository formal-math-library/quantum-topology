/-
Every ribbon diagram has a cutting.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.FootWord
import Canon.Lemmas.RibbonGraph.Tail.IsCut
import Canon.Lemmas.RibbonGraph.TailExists.Exists

/-!
# Existence of cuttings

Every ribbon diagram has a cutting (`RibbonGraphB.Diagram.nonempty_cutting`), and one with its feet
in any prescribed interval of the centre line of the bottom face to the right of all points of the
bottom of the diagram (`RibbonGraphB.Diagram.exists_cutting`), whose bands meet the square of no
coupon below their attaching edges (`RibbonGraphB.Diagram.exists_cutting_off_squares`): a system
of tails with these feet, in the order of the coupons (`RibbonGraphB.Diagram.exists_tailSystem`),
and the diagram cut along these tails (`RibbonGraphB.Diagram.TailSystem.exists_isCut_bottom`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

/-- The points of a boundary lie to the left of a line of the open square. -/
theorem Boundary.exists_forall_snd_lt {C : Type u} (A : Boundary C) :
    ∃ M : ℝ, 0 < M ∧ M < 1 ∧ ∀ p ∈ A.pts, p.1.2 < M := by
  rcases A.pts.eq_empty_or_nonempty with h | h
  · exact ⟨1 / 2, by norm_num, by norm_num, by simp [h]⟩
  · obtain ⟨p₀, hp₀, hmax⟩ := Set.exists_max_image A.pts (fun p => p.1.2) A.finite h
    have h₀ := (A.mem_openSquare p₀ hp₀).2
    exact ⟨(p₀.1.2 + 1) / 2, by linarith [h₀.1], by linarith [h₀.2],
      fun p hp => by linarith [hmax p hp, h₀.2]⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

namespace Diagram

variable {A B : Boundary V}

/-- **Existence of cuttings off the coupons.** Let `(a, b)` be an interval of the unit interval
to the right of the second coordinates of all points of the bottom of a ribbon diagram. The
diagram has a cutting with the feet of all coupons in the interval `(a, b)` of the centre line of
the bottom face, whose bands, below their attaching edges, meet the square of no coupon. -/
theorem exists_cutting_off_squares (D : Diagram A B) {a b : ℝ} (ha : ∀ p ∈ A.pts, p.1.2 < a)
    (hab : a < b) (hb0 : 0 < b) (hb : b < 1) :
    ∃ X : D.Cutting, (∀ c, a < X.tails.footLeft c ∧ X.tails.footRight c < b) ∧
      ∀ c c' (q : ℝ × ℝ), q ∈ (X.tails c).band → q.2 < 0 →
        (X.tails c).chart q ∉ D.plaque c' '' unitSquare := by
  -- an interval with a positive left end
  obtain ⟨a', ha', haa', ha'b⟩ : ∃ a' : ℝ, 0 < a' ∧ a ≤ a' ∧ a' < b :=
    ⟨max a (b / 2), lt_max_of_lt_right (half_pos hb0), le_max_left _ _,
      max_lt hab (half_lt_self hb0)⟩
  obtain ⟨τ, hfan, hcol, -, hmono, -, hfeet, hord, hoff⟩ := D.exists_tailSystem ha' ha'b hb
    (fun p hp y hy h => by
      have := ha p hp
      rw [h] at this
      exact absurd hy.1 (not_le.2 (this.trans_le haa')))
  have hsep := hfan.isClear.isSeparated
  have hr : τ.IsRightFooted := fun p hp c => ((ha p hp).trans_le haa').trans (hfeet c).1
  have hσ : τ.IsFootOrder (List.finRange D.graph.coupons) :=
    ⟨List.mem_finRange, (List.sortedLT_finRange _).pairwise.imp fun h => hord _ _ h⟩
  obtain ⟨E, hE⟩ := TailSystem.exists_isCut_bottom hsep
  exact ⟨⟨τ, List.finRange _, τ.bottom hsep, E, hfan, hmono, hcol, hr, hσ, hE,
    τ.colWord_eq hσ hr rfl⟩, fun c => ⟨haa'.trans_lt (hfeet c).1, (hfeet c).2⟩, hoff⟩

/-- **Existence of cuttings.** Let `(a, b)` be an interval of the unit interval to the right of
the second coordinates of all points of the bottom of a ribbon diagram. The diagram has a cutting
with the feet of all coupons in the interval `(a, b)` of the centre line of the bottom face. -/
theorem exists_cutting (D : Diagram A B) {a b : ℝ} (ha : ∀ p ∈ A.pts, p.1.2 < a) (hab : a < b)
    (hb0 : 0 < b) (hb : b < 1) :
    ∃ X : D.Cutting, ∀ c, a < X.tails.footLeft c ∧ X.tails.footRight c < b :=
  let ⟨X, hX, _⟩ := D.exists_cutting_off_squares ha hab hb0 hb
  ⟨X, hX⟩

/-- **Every ribbon diagram has a cutting.** -/
theorem nonempty_cutting (D : Diagram A B) : Nonempty D.Cutting := by
  obtain ⟨M, hM0, hM1, hM⟩ := A.exists_forall_snd_lt
  obtain ⟨X, -⟩ := D.exists_cutting hM (show M < (M + 1) / 2 by linarith) (by linarith)
    (by linarith)
  exact ⟨X⟩

end Diagram

end RibbonGraphB
