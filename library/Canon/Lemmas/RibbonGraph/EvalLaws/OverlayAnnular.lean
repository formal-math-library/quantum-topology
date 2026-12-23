import Canon.Lemmas.RibbonGraph.EvalLaws.PresentationStack
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# The halves of an overlay without annular ribbons

Let `H` be the overlay of two diagrams `P` and `Q`: below the height `1 / 2` its ribbon points
are those of `P`, above it those of `Q`, and near the height `1 / 2` both diagrams consist of the
vertical ribbons over the middle boundary.  If `H` has no annular ribbon, neither has `P`
(`RibbonGraphB.Diagram.annular_eq_false_of_overlay_lower`) nor `Q`
(`RibbonGraphB.Diagram.annular_eq_false_of_overlay_upper`).

A change of heights that is the identity below `1 / 2` and compresses the heights above `1 / 2`
into `[1 / 2, 1 / 2 + ε]` carries the ribbon points of `P` to ribbon points of `H`: a point of
`P` above `1 / 2` lies on a vertical ribbon, whose points at the heights between `1 / 2` and
`1 / 2 + ε` are points of `Q`.
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

namespace Diagram

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A M B A' B' : Boundary V}

/-- If a continuous injective change of heights carries every ribbon point of a diagram `X` to
the position of a ribbon point of a diagram `W` without annular ribbons, then `X` has no annular
ribbon. -/
theorem annular_eq_false_of_height_map (W : Diagram A B) (X : Diagram A' B') {g : ℝ → ℝ}
    (hg : Continuous g) (hgi : Function.Injective g)
    (h : ∀ z ∈ X.figure.1, ∃ z' ∈ W.figure.1, z'.1 = (z.1.1, z.1.2.1, g z.1.2.2))
    (hW : ∀ r, W.graph.annular r = false) (r : Fin X.graph.ribbons) :
    X.graph.annular r = false := by
  refine W.annular_eq_false_of_image_points_subset X
    (f := fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, g p.2.2)) (by fun_prop) ?_ ?_ hW r
  · rintro ⟨p1, p2, p3⟩ ⟨q1, q2, q3⟩ e
    simp only [Prod.mk.injEq] at e
    rw [e.1, e.2.1, hgi e.2.2]
  · intro z hz
    obtain ⟨z', hz', e⟩ := h z hz
    exact ⟨z', hz', e⟩

/-- The lower diagram of an overlay without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_of_overlay_lower {P : Diagram A M} {Q : Diagram M B} {H : Diagram A B}
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1))
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1))
    (hR : ∀ z, z ∈ H.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1)
    (hH : ∀ r, H.graph.annular r = false) (r : Fin P.graph.ribbons) :
    P.graph.annular r = false := by
  have hlow : ∀ t : ℝ, t ≤ 1 / 2 → min t (1 / 2) + 2 * ε * max (t - 1 / 2) 0 = t := fun t ht => by
    rw [min_eq_left ht, max_eq_right (by linarith), mul_zero, add_zero]
  have hhigh : ∀ t : ℝ, 1 / 2 ≤ t →
      min t (1 / 2) + 2 * ε * max (t - 1 / 2) 0 = 1 / 2 + 2 * ε * (t - 1 / 2) := fun t ht => by
    rw [min_eq_right ht, max_eq_left (by linarith)]
  refine H.annular_eq_false_of_height_map P
    (g := fun t => min t (1 / 2) + 2 * ε * max (t - 1 / 2) 0) (by fun_prop) ?_ ?_ hH r
  · refine StrictMono.injective fun s t hst => ?_
    show min s (1 / 2) + 2 * ε * max (s - 1 / 2) 0 < min t (1 / 2) + 2 * ε * max (t - 1 / 2) 0
    rcases le_total s (1 / 2) with hs | hs <;> rcases le_total t (1 / 2) with ht | ht
    · rw [hlow s hs, hlow t ht]
      exact hst
    · rw [hlow s hs, hhigh t ht]
      nlinarith
    · rw [hhigh s hs, hlow t ht]
      nlinarith
    · rw [hhigh s hs, hhigh t ht]
      nlinarith
  · intro z hz
    rcases le_or_gt z.1.2.2 (1 / 2) with ht | ht
    · exact ⟨z, (hR z).2 (Or.inl ⟨ht, hz⟩), by
        show z.1 = (z.1.1, z.1.2.1, min z.1.2.2 (1 / 2) + 2 * ε * max (z.1.2.2 - 1 / 2) 0)
        rw [hlow _ ht]⟩
    · obtain ⟨hI, hcol⟩ := (M.mem_cylinder_iff z).1 ((hP z (by linarith)).1 hz)
      have hg : min z.1.2.2 (1 / 2) + 2 * ε * max (z.1.2.2 - 1 / 2) 0 =
          1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) := hhigh _ ht.le
      have h1 : 1 / 2 ≤ 1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) := by nlinarith
      have h2 : 1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) ≤ 1 / 2 + ε := by nlinarith [hI.2]
      refine ⟨relevel (1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2)) 1 z, (hR _).2 (Or.inr ⟨h1, ?_⟩), by
        show _ = (z.1.1, z.1.2.1, min z.1.2.2 (1 / 2) + 2 * ε * max (z.1.2.2 - 1 / 2) 0)
        rw [hg]
        rfl⟩
      exact (hQ _ h2).2 ((M.relevel_mem_cylinder_iff one_pos z).2
        ⟨⟨by linarith, by linarith⟩, hcol⟩)

/-- The upper diagram of an overlay without annular ribbons has no annular ribbon. -/
theorem annular_eq_false_of_overlay_upper {P : Diagram A M} {Q : Diagram M B} {H : Diagram A B}
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1))
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1))
    (hR : ∀ z, z ∈ H.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1)
    (hH : ∀ r, H.graph.annular r = false) (r : Fin Q.graph.ribbons) :
    Q.graph.annular r = false := by
  have hhigh : ∀ t : ℝ, 1 / 2 ≤ t → max t (1 / 2) + 2 * ε * min (t - 1 / 2) 0 = t := fun t ht => by
    rw [max_eq_left ht, min_eq_right (by linarith), mul_zero, add_zero]
  have hlow : ∀ t : ℝ, t ≤ 1 / 2 →
      max t (1 / 2) + 2 * ε * min (t - 1 / 2) 0 = 1 / 2 + 2 * ε * (t - 1 / 2) := fun t ht => by
    rw [max_eq_right ht, min_eq_left (by linarith)]
  refine H.annular_eq_false_of_height_map Q
    (g := fun t => max t (1 / 2) + 2 * ε * min (t - 1 / 2) 0) (by fun_prop) ?_ ?_ hH r
  · refine StrictMono.injective fun s t hst => ?_
    show max s (1 / 2) + 2 * ε * min (s - 1 / 2) 0 < max t (1 / 2) + 2 * ε * min (t - 1 / 2) 0
    rcases le_total s (1 / 2) with hs | hs <;> rcases le_total t (1 / 2) with ht | ht
    · rw [hlow s hs, hlow t ht]
      nlinarith
    · rw [hlow s hs, hhigh t ht]
      nlinarith
    · rw [hhigh s hs, hlow t ht]
      nlinarith
    · rw [hhigh s hs, hhigh t ht]
      exact hst
  · intro z hz
    rcases le_or_gt (1 / 2) z.1.2.2 with ht | ht
    · exact ⟨z, (hR z).2 (Or.inr ⟨ht, hz⟩), by
        show z.1 = (z.1.1, z.1.2.1, max z.1.2.2 (1 / 2) + 2 * ε * min (z.1.2.2 - 1 / 2) 0)
        rw [hhigh _ ht]⟩
    · obtain ⟨hI, hcol⟩ := (M.mem_cylinder_iff z).1 ((hQ z (by linarith)).1 hz)
      have hg : max z.1.2.2 (1 / 2) + 2 * ε * min (z.1.2.2 - 1 / 2) 0 =
          1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) := hlow _ ht.le
      have h1 : 1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) ≤ 1 / 2 := by nlinarith
      have h2 : 1 / 2 - ε ≤ 1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2) := by nlinarith [hI.1]
      refine ⟨relevel (1 / 2 + 2 * ε * (z.1.2.2 - 1 / 2)) 1 z, (hR _).2 (Or.inl ⟨h1, ?_⟩), by
        show _ = (z.1.1, z.1.2.1, max z.1.2.2 (1 / 2) + 2 * ε * min (z.1.2.2 - 1 / 2) 0)
        rw [hg]
        rfl⟩
      exact (hP _ h2).2 ((M.relevel_mem_cylinder_iff one_pos z).2
        ⟨⟨by linarith, by linarith⟩, hcol⟩)

end Diagram

end RibbonGraphB
