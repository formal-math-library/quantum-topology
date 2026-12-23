/-
The two halves of the bigon, as one map of two copies of the strip, cut it along its middle line.
-/
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Skein.BigonCoproductExists
import Canon.Lemmas.Skein.BigonSqueezeLifts

/-!
# The cut of the bigon along its middle line

The two halves `Skein.Bigon.IsCoproduct.half 0` and `Skein.Bigon.IsCoproduct.half 1` of the
bigon `[0, 1] × ℝ`, taken together, are one map
`Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)` from the disjoint union of two copies of
the strip onto the strip.  This file proves, for this map and the middle line `{1 / 2} × ℝ`, the
properties that make a map of surfaces a cut along a wall (the fields of `Skein.IsCutMap`, read
for the model `(𝓡∂ 1).prod 𝓘(ℝ, ℝ)` of the strip), and that the map carries the orientation of
the two copies to the orientation of the bigon.

## Main statements

* `Skein.Bigon.contMDiff_sumElim_half`, `Skein.Bigon.injective_mfderiv_sumElim_half`: the map is
  smooth and its differential is injective at every point.
* `Skein.Bigon.surjective_sumElim_half`, `Skein.Bigon.isClosedMap_sumElim_half`: it is onto and
  closed.
* `Skein.Bigon.sumElim_half_mem_midLine_iff`: a point goes to the middle line exactly when it is
  a boundary point whose image is not a boundary point.
* `Skein.Bigon.mem_boundary_of_sumElim_half_mem_boundary`: a point that goes to a boundary point
  is a boundary point.
* `Skein.Bigon.eq_or_mem_midLine_of_sumElim_half_eq`, `Skein.Bigon.sumElim_half_fibre_le_two`,
  `Skein.Bigon.eq_of_sumElim_half_eq_of_mem_component`: two different points have the same image
  only over the middle line, at most two points lie over one point, and the map is injective on
  every connected component of the boundary.
* `Skein.Bigon.preserves_sumElim_half`: the map preserves the orientation.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

namespace Bigon

/-- The two halves of the bigon, taken together as one map of two copies of the strip, are
smooth. -/
theorem contMDiff_sumElim_half :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
      (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) :=
  (contMDiff_half 0).sumElim (contMDiff_half 1)

/-- The differential of a half of the bigon is injective at every point. -/
theorem injective_mfderiv_half (i : Fin 2) (p : Icc (0 : ℝ) 1 × ℝ) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (IsCoproduct.half i) p) := by
  obtain ⟨A, hA, -⟩ := preserves_half i p
  intro v w hvw
  exact A.injective ((hA v).trans (hvw.trans (hA w).symm))

/-- The differential of the two halves of the bigon, taken together as one map of two copies of
the strip, is injective at every point. -/
theorem injective_mfderiv_sumElim_half (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) x) := by
  rcases x with p | p
  · have h := Manifold.mfderiv_comp_inl (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (I₂ := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) p
    rw [Sum.elim_comp_inl] at h
    exact h ▸ injective_mfderiv_half 0 p
  · have h := Manifold.mfderiv_comp_inr (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (I₂ := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) p
    rw [Sum.elim_comp_inr] at h
    exact h ▸ injective_mfderiv_half 1 p

/-- The two halves of the bigon, taken together, cover it. -/
theorem surjective_sumElim_half :
    Function.Surjective (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) := by
  intro z
  obtain ⟨i, x, hx⟩ := exists_half_eq z
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hx => ⟨Sum.inl x, hx⟩, fun hx => ⟨Sum.inr x, hx⟩⟩

/-- The two halves of the bigon, taken together, are a closed map. -/
theorem isClosedMap_sumElim_half :
    IsClosedMap (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) :=
  (isClosedEmbedding_half 0).isClosedMap.sumElim (isClosedEmbedding_half 1).isClosedMap

/-- The middle line of the strip is closed. -/
theorem isClosed_midLine : IsClosed midLine :=
  isClosed_vLine (1 / 2)

/-- A point of the left copy goes to the middle line exactly when it lies on the line `x = 1`. -/
theorem half_zero_mem_midLine_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    IsCoproduct.half 0 p ∈ midLine ↔ (p.1 : ℝ) = 1 := by
  have h : ((IsCoproduct.half 0 p).1 : ℝ) = (p.1 : ℝ) / 2 := by
    rw [(half_fst_snd 0 p).1]
    simp
  show ((IsCoproduct.half 0 p).1 : ℝ) = 1 / 2 ↔ _
  rw [h]
  constructor <;> intro h' <;> linarith

/-- A point of the right copy goes to the middle line exactly when it lies on the line
`x = 0`. -/
theorem half_one_mem_midLine_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    IsCoproduct.half 1 p ∈ midLine ↔ (p.1 : ℝ) = 0 := by
  have h : ((IsCoproduct.half 1 p).1 : ℝ) = ((p.1 : ℝ) + 1) / 2 := by
    rw [(half_fst_snd 1 p).1]
    simp
  show ((IsCoproduct.half 1 p).1 : ℝ) = 1 / 2 ↔ _
  rw [h]
  constructor <;> intro h' <;> linarith

/-- The boundary of two copies of the strip: a point of either copy is a boundary point exactly
when it is a boundary point of the copy. -/
theorem inl_mem_boundary_sum_strip_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    (Sum.inl p : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_disjointUnion, ← mem_boundary_strip_iff]
  simp

/-- The boundary of two copies of the strip, at a point of the right copy. -/
theorem inr_mem_boundary_sum_strip_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    (Sum.inr p : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_disjointUnion, ← mem_boundary_strip_iff]
  simp

/-- A point of the two copies of the strip goes to the middle line exactly when it is a boundary
point whose image is not a boundary point. -/
theorem sumElim_half_mem_midLine_iff (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) :
    Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x ∈ midLine ↔
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) ∧
        Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x ∉
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
  rcases x with p | p
  · rw [Sum.elim_inl, half_zero_mem_midLine_iff, inl_mem_boundary_sum_strip_iff,
      half_zero_mem_boundary_iff]
    constructor
    · intro h
      exact ⟨Or.inr h, by rw [h]; exact one_ne_zero⟩
    · rintro ⟨h | h, h0⟩
      · exact absurd h h0
      · exact h
  · rw [Sum.elim_inr, half_one_mem_midLine_iff, inr_mem_boundary_sum_strip_iff,
      half_one_mem_boundary_iff]
    constructor
    · intro h
      exact ⟨Or.inl h, by rw [h]; exact zero_ne_one⟩
    · rintro ⟨h | h, h1⟩
      · exact h
      · exact absurd h h1

/-- A point of the two copies of the strip that goes to a boundary point of the strip is a
boundary point. -/
theorem mem_boundary_of_sumElim_half_mem_boundary
    (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))
    (hx : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) := by
  rcases x with p | p
  · rw [Sum.elim_inl, half_zero_mem_boundary_iff] at hx
    exact (inl_mem_boundary_sum_strip_iff p).2 (Or.inl hx)
  · rw [Sum.elim_inr, half_one_mem_boundary_iff] at hx
    exact (inr_mem_boundary_sum_strip_iff p).2 (Or.inr hx)

/-- Each half of the bigon is injective. -/
theorem injective_half (i : Fin 2) : Function.Injective (IsCoproduct.half i) :=
  (isClosedEmbedding_half i).injective

/-- A point of the left copy and a point of the right copy with the same image go to the middle
line. -/
theorem half_zero_mem_midLine_of_eq_half_one {p q : Icc (0 : ℝ) 1 × ℝ}
    (h : IsCoproduct.half 0 p = IsCoproduct.half 1 q) : IsCoproduct.half 0 p ∈ midLine := by
  have h0 : ((IsCoproduct.half 0 p).1 : ℝ) = (p.1 : ℝ) / 2 := by
    rw [(half_fst_snd 0 p).1]
    simp
  have h1 : ((IsCoproduct.half 1 q).1 : ℝ) = ((q.1 : ℝ) + 1) / 2 := by
    rw [(half_fst_snd 1 q).1]
    simp
  rw [h] at h0
  rw [half_zero_mem_midLine_iff]
  linarith [p.1.2.2, q.1.2.1]

/-- Two different points of the two copies of the strip have the same image only over the middle
line. -/
theorem eq_or_mem_midLine_of_sumElim_half_eq
    (x y : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))
    (hxy : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x =
      Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) y) :
    x = y ∨ Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x ∈ midLine := by
  rcases x with p | p <;> rcases y with q | q
  · exact Or.inl (congrArg Sum.inl (injective_half 0 hxy))
  · exact Or.inr (half_zero_mem_midLine_of_eq_half_one hxy)
  · refine Or.inr ?_
    rw [hxy]
    exact half_zero_mem_midLine_of_eq_half_one hxy.symm
  · exact Or.inl (congrArg Sum.inr (injective_half 1 hxy))

/-- At most two points of the two copies of the strip lie over one point of the strip. -/
theorem sumElim_half_fibre_le_two
    (x y z : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))
    (hxy : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x =
      Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) y)
    (hyz : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) y =
      Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) z) :
    x = y ∨ y = z ∨ x = z := by
  have hxz := hxy.trans hyz
  rcases x with p | p <;> rcases y with q | q <;> rcases z with s | s
  · exact Or.inl (congrArg Sum.inl (injective_half 0 hxy))
  · exact Or.inl (congrArg Sum.inl (injective_half 0 hxy))
  · exact Or.inr (Or.inr (congrArg Sum.inl (injective_half 0 hxz)))
  · exact Or.inr (Or.inl (congrArg Sum.inr (injective_half 1 hyz)))
  · exact Or.inr (Or.inl (congrArg Sum.inl (injective_half 0 hyz)))
  · exact Or.inr (Or.inr (congrArg Sum.inr (injective_half 1 hxz)))
  · exact Or.inl (congrArg Sum.inr (injective_half 1 hxy))
  · exact Or.inl (congrArg Sum.inr (injective_half 1 hxy))

/-- The two halves of the bigon, taken together, are injective on every connected component of
the boundary of the two copies of the strip. -/
theorem eq_of_sumElim_half_eq_of_mem_component
    (x y : (Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))
    (hxy : Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) x =
      Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1) y)
    (hy : y ∈ connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ))) x) :
    x = y := by
  have hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ (Icc (0 : ℝ) 1 × ℝ)) := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hy
    exact hy
  rw [ModelWithCorners.boundary_disjointUnion] at hx hy
  rcases x with p | p
  · have hp : p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rcases hx with ⟨p', hp', e⟩ | ⟨p', -, e⟩
      · rwa [← Sum.inl_injective e]
      · cases e
    rw [connectedComponentIn_inl hp] at hy
    obtain ⟨q, -, rfl⟩ := hy
    exact congrArg Sum.inl (injective_half 0 hxy)
  · have hp : p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := by
      rcases hx with ⟨p', -, e⟩ | ⟨p', hp', e⟩
      · cases e
      · rwa [← Sum.inr_injective e]
    rw [connectedComponentIn_inr hp] at hy
    obtain ⟨q, -, rfl⟩ := hy
    exact congrArg Sum.inr (injective_half 1 hxy)

/-- The two halves of the bigon, taken together as one map of two copies of the strip, carry the
orientation of the two copies to the orientation of the bigon. -/
theorem preserves_sumElim_half :
    (orientation.sum orientation).Preserves orientation
      (Sum.elim (IsCoproduct.half 0) (IsCoproduct.half 1)) := by
  rw [Manifold.Orientation.preserves_sum_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨preserves_half 0, preserves_half 1⟩

end Bigon

end Skein
