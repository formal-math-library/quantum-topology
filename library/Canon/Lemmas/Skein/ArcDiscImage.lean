import Mathlib.Topology.Path
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Connected.Basic

/-!
# The rectangle over a path

A path `γ` in a space `X` gives the map `(s, t) ↦ (γ s, t)` from the rectangle
`[0, 1] × [-1, 1]` to `X × ℝ`.  Its image is `range γ × [-1, 1]`, the image of the frontier of
the rectangle consists of the two copies of `range γ` at the heights `-1` and `1` and of the
vertical segments over the two ends of the path, and for an injective path the map is injective
on the rectangle.  The path `t ↦ t` from `0` to `1` on the real line serves as an example.
-/

open Set

namespace Skein

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The frontier of the rectangle `[0, 1] × [-1, 1]` consists of its four sides. -/
theorem frontier_unit_rectangle :
    frontier (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      Icc (0 : ℝ) 1 ×ˢ {-1, 1} ∪ {0, 1} ×ˢ Icc (-1 : ℝ) 1 := by
  rw [frontier_prod_eq, closure_Icc, closure_Icc, frontier_Icc zero_le_one,
    frontier_Icc (by norm_num)]

/-- The image of the rectangle `[0, 1] × [-1, 1]` under `(s, t) ↦ (γ s, t)`. -/
theorem image_extend_rectangle (γ : Path x y) :
    (fun z : ℝ × ℝ => (γ.extend z.1, z.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) =
      range γ ×ˢ Icc (-1 : ℝ) 1 := by
  ext ⟨p, t⟩
  simp only [mem_image, mem_prod, Prod.exists, Prod.mk.injEq, mem_range]
  constructor
  · rintro ⟨s, t', ⟨hs, ht⟩, rfl, rfl⟩
    exact ⟨⟨⟨s, hs⟩, (γ.extend_apply hs).symm⟩, ht⟩
  · rintro ⟨⟨s, rfl⟩, ht⟩
    exact ⟨s, t, ⟨s.2, ht⟩, γ.extend_extends' s, rfl⟩

/-- The image of the frontier of the rectangle `[0, 1] × [-1, 1]` under `(s, t) ↦ (γ s, t)`. -/
theorem image_extend_frontier_rectangle (γ : Path x y) :
    (fun z : ℝ × ℝ => (γ.extend z.1, z.2)) '' frontier (Icc 0 1 ×ˢ Icc (-1) 1) =
      range γ ×ˢ {-1, 1} ∪ {x, y} ×ˢ Icc (-1 : ℝ) 1 := by
  rw [frontier_unit_rectangle]
  ext ⟨p, t⟩
  simp only [mem_image, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff, Prod.exists,
    Prod.mk.injEq, mem_range]
  constructor
  · rintro ⟨s, t', ⟨hs, ht⟩ | ⟨rfl | rfl, ht⟩, rfl, rfl⟩
    · exact Or.inl ⟨⟨⟨s, hs⟩, (γ.extend_apply hs).symm⟩, ht⟩
    · exact Or.inr ⟨Or.inl γ.extend_zero, ht⟩
    · exact Or.inr ⟨Or.inr γ.extend_one, ht⟩
  · rintro (⟨⟨s, rfl⟩, ht⟩ | ⟨rfl | rfl, ht⟩)
    · exact ⟨s, t, Or.inl ⟨s.2, ht⟩, γ.extend_extends' s, rfl⟩
    · exact ⟨0, t, Or.inr ⟨Or.inl rfl, ht⟩, γ.extend_zero, rfl⟩
    · exact ⟨1, t, Or.inr ⟨Or.inr rfl, ht⟩, γ.extend_one, rfl⟩

/-- For an injective path `γ` the map `(s, t) ↦ (γ s, t)` is injective on the rectangle
`[0, 1] × [-1, 1]`. -/
theorem injOn_extend_rectangle (γ : Path x y) (hγ : Function.Injective γ) :
    InjOn (fun z : ℝ × ℝ => (γ.extend z.1, z.2)) (Icc 0 1 ×ˢ Icc (-1) 1) := by
  rintro ⟨s, t⟩ ⟨hs, -⟩ ⟨s', t'⟩ ⟨hs', -⟩ h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have h3 : γ.extend s = γ.extend s' := h1
  rw [γ.extend_apply hs, γ.extend_apply hs'] at h3
  have h4 : s = s' := congrArg Subtype.val (hγ h3)
  exact Prod.ext h4 h2

/-- The path `t ↦ t` from `0` to `1` on the real line. -/
def unitPath : Path (0 : ℝ) 1 where
  toFun t := t
  continuous_toFun := continuous_subtype_val
  source' := rfl
  target' := rfl

/-- The path `t ↦ t` is injective. -/
theorem unitPath_injective : Function.Injective unitPath := fun _ _ h => Subtype.ext h

/-- The path `t ↦ t` runs through the unit interval. -/
theorem range_unitPath : range unitPath = Icc (0 : ℝ) 1 := by
  ext s
  constructor
  · rintro ⟨t, rfl⟩
    exact t.2
  · intro hs
    exact ⟨⟨s, hs⟩, rfl⟩

end Skein
