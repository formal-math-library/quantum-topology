/-
Two families of curves, one of which begins at a wall.
-/
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Families at a wall

There is a curve for each time `t`, and on one side of the time zero there is one more.

## Main definitions

* `SkeinsOnBranes.Wall.moduli`: the curves at a time.
* `SkeinsOnBranes.Wall.half`: the curves of the second family.
-/

noncomputable section

open Set

namespace SkeinsOnBranes.Wall

/-- The curves at the time `t`: the curve `t` of the first family, and the curve `g` of the second one
with `t = e g`.  So the second family is there after the time zero for `e = 1`, and before it for
`e = -1`. -/
def moduli (e t : ℝ) : Set (ℝ ⊕ Ici (0 : ℝ)) :=
  {c | c.elim id (fun g => e * g) = t}

/-- The curve `g` of the second family, for `g ≤ 0` its first one. -/
def half (g : ℝ) : ℝ ⊕ Ici (0 : ℝ) :=
  Sum.inr ⟨max g 0, mem_Ici.2 (le_max_right _ _)⟩

theorem continuous_half : Continuous half :=
  continuous_inr.comp ((continuous_id.max continuous_const).subtype_mk _)

theorem inl_inter_moduli (e t : ℝ) : range Sum.inl ∩ moduli e t = {Sum.inl t} := by
  ext c
  constructor
  · rintro ⟨⟨τ, rfl⟩, hτ⟩
    exact congrArg Sum.inl hτ
  · rintro rfl
    exact ⟨mem_range_self _, rfl⟩

theorem inr_inter_moduli {e : ℝ} (he : e * e = 1) (t : ℝ) :
    range Sum.inr ∩ moduli e t = {c | c = half (e * t) ∧ 0 ≤ e * t} := by
  ext c
  constructor
  · rintro ⟨⟨g, rfl⟩, hg⟩
    have h : e * t = g := by rw [← show e * g = t from hg, ← mul_assoc, he, one_mul]
    exact ⟨congrArg Sum.inr (Subtype.ext (by rw [h]; exact (max_eq_left g.2).symm)), h ▸ g.2⟩
  · rintro ⟨rfl, ht⟩
    refine ⟨mem_range_self _, ?_⟩
    show e * max (e * t) 0 = t
    rw [max_eq_left ht, ← mul_assoc, he, one_mul]

end SkeinsOnBranes.Wall
