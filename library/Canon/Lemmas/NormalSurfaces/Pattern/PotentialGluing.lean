/-
Functions on overlapping pieces that differ by constants.
-/
import Mathlib.Algebra.Group.Basic
import Mathlib.Tactic.Abel

/-!
# Gluing potentials

Functions on pieces whose increments agree on every overlap become one function after constants
are added, provided that any two pieces and a fixed one have a common point.  For the four faces
of a tetrahedron this says that the boundary is simply connected.

## Main results

* `NormalSurfaces.exists_shift_eq_on_overlaps`: the constants.
-/

namespace NormalSurfaces

/-- **Constants that make the functions on the pieces agree.** -/
theorem exists_shift_eq_on_overlaps {ι P G : Type*} [AddCommGroup G] (mem : ι → P → Prop)
    (p : ι → P → G) (o : ι)
    (h : ∀ a b x y, mem a x → mem b x → mem a y → mem b y → p a x - p a y = p b x - p b y)
    (hc : ∀ a b, ∃ x, mem o x ∧ mem a x ∧ mem b x) :
    ∃ s : ι → G, ∀ a b x, mem a x → mem b x → p a x + s a = p b x + s b := by
  choose z hzo hza hzb using hc
  refine ⟨fun a => p o (z a a) - p a (z a a), fun a b x hxa hxb => ?_⟩
  have ha := h o a (z a a) (z a b) (hzo a a) (hza a a) (hzo a b) (hza a b)
  have hb := h o b (z b b) (z a b) (hzo b b) (hza b b) (hzo a b) (hzb a b)
  have hx := h a b x (z a b) hxa hxb (hza a b) (hzb a b)
  rw [sub_eq_sub_iff_sub_eq_sub] at ha hb hx
  dsimp only
  rw [ha, hb, sub_eq_add_neg, sub_eq_add_neg]
  have : p a x - p a (z a b) = p b x - p b (z a b) := by rwa [sub_eq_sub_iff_sub_eq_sub]
  calc p a x + (p o (z a b) + -p a (z a b)) = p o (z a b) + (p a x - p a (z a b)) := by abel
    _ = p o (z a b) + (p b x - p b (z a b)) := by rw [this]
    _ = p b x + (p o (z a b) + -p b (z a b)) := by abel

end NormalSurfaces
