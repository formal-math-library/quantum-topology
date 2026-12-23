/-
Lines of the Reeb flow that meet the link of a planar knot and a point off its plane.
-/
import Canon.Lemmas.KnotContact.FlowLines

/-!
# A planar knot and a point off its plane

A line of the Reeb flow through the fibre over a point off the plane of a knot meets the unit
conormal lift of the knot once at most.

## Main results

* `Supplements.encard_le_two_of_planar`: if no line meets the lift in three points, then none
  meets the union of the lift with the fibre in three points.
-/

namespace Supplements

open KnotContact

/-- If no line of the flow meets the unit conormal lift of a planar knot in three points, then none
meets its union with the unit fibre over a point off the plane in three points. -/
theorem encard_le_two_of_planar {K : SpaceKnot} {p : Space} (hK : ∀ s, K 0 s 2 = 0) (hp : p 2 ≠ 0)
    (h : ∀ x, (unitConormal K ∩ Set.range fun τ => reebFlow τ x).encard ≤ 2) (x : Phase) :
    ((unitConormal K ∪ {y | y.1 = p ∧ ‖y.2‖ = 1}) ∩
      Set.range fun τ => reebFlow τ x).encard ≤ 2 := by
  have hz (τ : ℝ) : (reebFlow τ x).1 2 = x.1 2 + τ * x.2 2 := by simp [reebFlow]
  by_cases hl : ∃ l, (reebFlow l x).1 = p
  · obtain ⟨l, hl⟩ := hl
    have h1 : (unitConormal K ∩ Set.range fun τ => reebFlow τ x).encard ≤ 1 := by
      refine Set.encard_le_one_iff.2 ?_
      rintro _ _ ⟨⟨s, hs, -⟩, a, rfl⟩ ⟨⟨t, ht, -⟩, b, rfl⟩
      have ha := (hz a).symm.trans (by rw [← hs, hK])
      have hb := (hz b).symm.trans (by rw [← ht, hK])
      have hx : x.2 2 ≠ 0 := fun h0 => hp (by rw [← hl, hz, h0]; simpa [h0] using ha)
      rw [mul_right_cancel₀ hx (add_left_cancel (ha.trans hb.symm))]
    have h2 : ({y : Phase | y.1 = p ∧ ‖y.2‖ = 1} ∩ Set.range fun τ => reebFlow τ x).encard ≤ 1 := by
      refine Set.encard_le_one_iff.2 ?_
      rintro _ _ ⟨⟨ha, -⟩, a, rfl⟩ ⟨⟨hb, -⟩, b, rfl⟩
      exact Prod.ext (ha.trans hb.symm) rfl
    rw [Set.union_inter_distrib_right]
    exact (Set.encard_union_le _ _).trans ((add_le_add h1 h2).trans_eq one_add_one_eq_two)
  · refine (Set.encard_le_encard ?_).trans (h x)
    rintro _ ⟨hy, τ, rfl⟩
    exact ⟨hy.resolve_right fun hy => hl ⟨τ, hy.1⟩, τ, rfl⟩

end Supplements
