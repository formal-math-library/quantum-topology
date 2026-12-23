/-
The cut of the strip without points of its right edge along its middle line, into a bigon and a
copy of itself.
-/
import Canon.Lemmas.Skein.BigonHalvesCut
import Canon.Lemmas.Skein.NotchedStrip.Basic

/-!
# The cut of the strip without points of its right edge along its middle line

The surface `Skein.NotchedStrip.surface N` is the strip `[0, 1] × ℝ` without the points `(1, y)`,
`y ∈ N`, of its right edge.  Its middle line `{1 / 2} × ℝ` cuts it into its left half, which is
a copy of the whole strip under `(x, y) ↦ (x / 2, y)`, and its right half, which is a copy of the
surface itself under `(x, y) ↦ ((x + 1) / 2, y)`.  The two maps together are one map from the
disjoint union of the strip and of the surface onto the surface.  This file proves, for this
map and the middle line, the properties that make a map of surfaces a cut along a wall (the
fields of `Skein.IsCutMap`, read for the model `(𝓡∂ 1).prod 𝓘(ℝ, ℝ)`), that the middle line is a
wall curve, and that the map carries the orientations of the two pieces to that of the surface.

## Main definitions

* `Skein.NotchedStrip.halfLeft N`: the strip as the left half of the surface.
* `Skein.NotchedStrip.halfRight N`: the surface as its own right half.
* `Skein.NotchedStrip.midLine N`: the middle line of the surface.

## Main statements

* `Skein.NotchedStrip.contMDiff_sumElim_half`,
  `Skein.NotchedStrip.injective_mfderiv_sumElim_half`: the map is smooth and its differential is
  injective at every point.
* `Skein.NotchedStrip.surjective_sumElim_half`, `Skein.NotchedStrip.isClosedMap_sumElim_half`:
  it is onto and closed.
* `Skein.NotchedStrip.sumElim_half_mem_midLine_iff`: a point goes to the middle line exactly
  when it is a boundary point whose image is not a boundary point.
* `Skein.NotchedStrip.mem_boundary_of_sumElim_half_mem_boundary`: a point that goes to a
  boundary point is a boundary point.
* `Skein.NotchedStrip.eq_or_mem_midLine_of_sumElim_half_eq`,
  `Skein.NotchedStrip.sumElim_half_fibre_le_two`,
  `Skein.NotchedStrip.eq_of_sumElim_half_eq_of_mem_component`: two different points have the
  same image only over the middle line, at most two points lie over one point, and the map is
  injective on every connected component of the boundary.
* `Skein.NotchedStrip.isWallCurve_midLine`: the middle line is a wall curve.
* `Skein.NotchedStrip.preserves_sumElim_half`: the map preserves the orientation.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace NotchedStrip

variable {N : TopologicalSpace.Closeds ℝ}

/-! ### The two halves -/

/-- The left half of the strip does not contain a removed point. -/
theorem half_zero_mem_surface (p : Icc (0 : ℝ) 1 × ℝ) :
    Bigon.IsCoproduct.half 0 p ∈ surface N := by
  rw [mem_surface_iff]
  intro h
  rw [Bigon.half_zero_fst] at h
  linarith [p.1.2.2]

/-- The right half of the strip contains a removed point only as the image of itself. -/
theorem half_one_mem_surface (p : surface N) :
    Bigon.IsCoproduct.half 1 (p : Icc (0 : ℝ) 1 × ℝ) ∈ surface N := by
  rw [mem_surface_iff]
  intro h
  rw [Bigon.half_one_fst] at h
  exact (mem_surface_iff (p : Icc (0 : ℝ) 1 × ℝ)).1 p.2 (by linarith)

variable (N) in
/-- The strip as the left half of the surface: the map `(x, y) ↦ (x / 2, y)`. -/
def halfLeft (p : Icc (0 : ℝ) 1 × ℝ) : surface N :=
  ⟨Bigon.IsCoproduct.half 0 p, half_zero_mem_surface p⟩

variable (N) in
/-- The surface as its own right half: the map `(x, y) ↦ ((x + 1) / 2, y)`. -/
def halfRight (p : surface N) : surface N :=
  ⟨Bigon.IsCoproduct.half 1 (p : Icc (0 : ℝ) 1 × ℝ), half_one_mem_surface p⟩

/-- The left half of the surface, read in the strip, is the left half of the strip. -/
theorem coe_halfLeft (p : Icc (0 : ℝ) 1 × ℝ) :
    (halfLeft N p : Icc (0 : ℝ) 1 × ℝ) = Bigon.IsCoproduct.half 0 p :=
  rfl

/-- The right half of the surface, read in the strip, is the right half of the strip. -/
theorem coe_halfRight (p : surface N) :
    (halfRight N p : Icc (0 : ℝ) 1 × ℝ) = Bigon.IsCoproduct.half 1 (p : Icc (0 : ℝ) 1 × ℝ) :=
  rfl

variable (N) in
/-- The middle line `{1 / 2} × ℝ` of the surface. -/
def midLine : Set (surface N) :=
  {z | (z : Icc (0 : ℝ) 1 × ℝ) ∈ Bigon.midLine}

/-- A point of the surface lies on its middle line when its first coordinate is `1 / 2`. -/
theorem mem_midLine_iff (z : surface N) :
    z ∈ midLine N ↔ ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 / 2 :=
  Iff.rfl

/-- The left half is smooth. -/
theorem contMDiff_halfLeft :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (halfLeft N) :=
  (ContMDiff.subtypeVal_comp_iff (surface N) (halfLeft N)).1 (Bigon.contMDiff_half 0)

/-- The right half is smooth. -/
theorem contMDiff_halfRight :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (halfRight N) :=
  (ContMDiff.subtypeVal_comp_iff (surface N) (halfRight N)).1
    ((Bigon.contMDiff_half 1).comp contMDiff_subtype_val)

/-- The inclusion of the surface in the strip is differentiable. -/
theorem mdifferentiableAt_subtype_val (p : surface N) :
    MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) p :=
  (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero

/-- The differential of the left half is injective at every point. -/
theorem injective_mfderiv_halfLeft (p : Icc (0 : ℝ) 1 × ℝ) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (halfLeft N) p) := by
  have h := mfderiv_comp p (mdifferentiableAt_subtype_val (halfLeft N p))
    ((contMDiff_halfLeft p).mdifferentiableAt (by simp))
  have hinj : Function.Injective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      ((Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) ∘ halfLeft N) p) :=
    Bigon.injective_mfderiv_half 0 p
  rw [h] at hinj
  exact Function.Injective.of_comp hinj

/-- The differential of the right half is injective at every point. -/
theorem injective_mfderiv_halfRight (p : surface N) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (halfRight N) p) := by
  have h := mfderiv_comp p (mdifferentiableAt_subtype_val (halfRight N p))
    ((contMDiff_halfRight p).mdifferentiableAt (by simp))
  have h' := mfderiv_comp p
    ((Bigon.contMDiff_half 1 (p : Icc (0 : ℝ) 1 × ℝ)).mdifferentiableAt (by simp))
    (mdifferentiableAt_subtype_val p)
  have hinj : Function.Injective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      ((Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) ∘ halfRight N) p) := by
    show Function.Injective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (Bigon.IsCoproduct.half 1 ∘ (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ)) p)
    rw [h', Manifold.mfderiv_opens_subtype_val]
    exact Bigon.injective_mfderiv_half 1 (p : Icc (0 : ℝ) 1 × ℝ)
  rw [h] at hinj
  exact Function.Injective.of_comp hinj

/-- The left half is injective. -/
theorem injective_halfLeft : Function.Injective (halfLeft N) := fun _ _ h =>
  Bigon.injective_half 0 (congrArg Subtype.val h)

/-- The right half is injective. -/
theorem injective_halfRight : Function.Injective (halfRight N) := fun _ _ h =>
  Subtype.ext (Bigon.injective_half 1 (congrArg Subtype.val h))

/-- The left half is a closed map. -/
theorem isClosedMap_halfLeft : IsClosedMap (halfLeft N) := by
  intro C hC
  have h : halfLeft N '' C = Subtype.val ⁻¹' (Bigon.IsCoproduct.half 0 '' C) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, Subtype.ext e⟩
  rw [h]
  exact ((Bigon.isClosedEmbedding_half 0).isClosedMap C hC).preimage continuous_subtype_val

/-- The right half is a closed map. -/
theorem isClosedMap_halfRight : IsClosedMap (halfRight N) := by
  intro C hC
  obtain ⟨C', hC', rfl⟩ := isClosed_induced_iff.1 hC
  have h : halfRight N '' (Subtype.val ⁻¹' C') =
      Subtype.val ⁻¹' (Bigon.IsCoproduct.half 1 '' C') := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
    · rintro ⟨p, hp, e⟩
      have hps : p ∈ surface N := by
        rw [mem_surface_iff]
        intro h1 h2
        have hz := (mem_surface_iff _).1 z.2
        rw [← e, Bigon.half_one_fst, h1] at hz
        exact hz (by norm_num) h2
      exact ⟨⟨p, hps⟩, hp, Subtype.ext e⟩
  rw [h]
  exact ((Bigon.isClosedEmbedding_half 1).isClosedMap C' hC').preimage continuous_subtype_val

/-! ### The ten properties of the cut -/

/-- The two halves of the surface, taken together as one map of the strip and of the surface,
are smooth. -/
theorem contMDiff_sumElim_half :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (Sum.elim (halfLeft N) (halfRight N)) :=
  contMDiff_halfLeft.sumElim contMDiff_halfRight

/-- The differential of the two halves of the surface, taken together, is injective at every
point. -/
theorem injective_mfderiv_sumElim_half (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) :
    Function.Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (Sum.elim (halfLeft N) (halfRight N)) x) := by
  rcases x with p | p
  · have h := Manifold.mfderiv_comp_inl (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (I₂ := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim (halfLeft N) (halfRight N)) p
    rw [Sum.elim_comp_inl] at h
    exact h ▸ injective_mfderiv_halfLeft p
  · have h := Manifold.mfderiv_comp_inr (I := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (I₂ := (𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Sum.elim (halfLeft N) (halfRight N)) p
    rw [Sum.elim_comp_inr] at h
    exact h ▸ injective_mfderiv_halfRight p

/-- The two halves of the surface, taken together, cover it. -/
theorem surjective_sumElim_half : Function.Surjective (Sum.elim (halfLeft N) (halfRight N)) := by
  intro z
  obtain ⟨i, x, hx⟩ := Bigon.exists_half_eq (z : Icc (0 : ℝ) 1 × ℝ)
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hx => ⟨Sum.inl x, Subtype.ext hx⟩, fun hx => ?_⟩
  have hxs : x ∈ surface N := by
    rw [mem_surface_iff]
    intro h1 h2
    have hz := (mem_surface_iff _).1 z.2
    rw [← hx, Bigon.half_one_fst, h1] at hz
    exact hz (by norm_num) h2
  exact ⟨Sum.inr ⟨x, hxs⟩, Subtype.ext hx⟩

/-- The two halves of the surface, taken together, are a closed map. -/
theorem isClosedMap_sumElim_half : IsClosedMap (Sum.elim (halfLeft N) (halfRight N)) :=
  isClosedMap_halfLeft.sumElim isClosedMap_halfRight

/-- The middle line of the surface is closed. -/
theorem isClosed_midLine : IsClosed (midLine N) :=
  Bigon.isClosed_midLine.preimage continuous_subtype_val

/-- A point of the strip goes to the middle line exactly when it lies on the line `x = 1`. -/
theorem halfLeft_mem_midLine_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    halfLeft N p ∈ midLine N ↔ (p.1 : ℝ) = 1 :=
  Bigon.half_zero_mem_midLine_iff p

/-- A point of the surface goes to the middle line under the right half exactly when it lies on
the line `x = 0`. -/
theorem halfRight_mem_midLine_iff (p : surface N) :
    halfRight N p ∈ midLine N ↔ ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 :=
  Bigon.half_one_mem_midLine_iff (p : Icc (0 : ℝ) 1 × ℝ)

/-- A point of the strip goes to a boundary point exactly when it lies on the line `x = 0`. -/
theorem halfLeft_mem_boundary_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    halfLeft N p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) ↔ (p.1 : ℝ) = 0 := by
  rw [mem_boundary_iff, coe_halfLeft, ← mem_boundary_strip_iff]
  exact Bigon.half_zero_mem_boundary_iff p

/-- A point of the surface goes to a boundary point under the right half exactly when it lies on
the line `x = 1`. -/
theorem halfRight_mem_boundary_iff (p : surface N) :
    halfRight N p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) ↔
      ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
  rw [mem_boundary_iff, coe_halfRight, ← mem_boundary_strip_iff]
  exact Bigon.half_one_mem_boundary_iff (p : Icc (0 : ℝ) 1 × ℝ)

/-- The boundary of the disjoint union of the strip and the surface, at a point of the strip. -/
theorem inl_mem_boundary_sum_iff (p : Icc (0 : ℝ) 1 × ℝ) :
    (Sum.inl p : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ↔
      (p.1 : ℝ) = 0 ∨ (p.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_disjointUnion, ← mem_boundary_strip_iff]
  simp

/-- The boundary of the disjoint union of the strip and the surface, at a point of the
surface. -/
theorem inr_mem_boundary_sum_iff (p : surface N) :
    (Sum.inr p : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ∈
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ↔
      ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 0 ∨ ((p : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_disjointUnion, ← mem_boundary_iff]
  simp

/-- A point of the strip or of the surface goes to the middle line exactly when it is a boundary
point whose image is not a boundary point. -/
theorem sumElim_half_mem_midLine_iff (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) :
    Sum.elim (halfLeft N) (halfRight N) x ∈ midLine N ↔
      x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) ∧
        Sum.elim (halfLeft N) (halfRight N) x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
  rcases x with p | p
  · rw [Sum.elim_inl, halfLeft_mem_midLine_iff, inl_mem_boundary_sum_iff, halfLeft_mem_boundary_iff]
    constructor
    · intro h
      exact ⟨Or.inr h, by rw [h]; exact one_ne_zero⟩
    · rintro ⟨h | h, h0⟩
      · exact absurd h h0
      · exact h
  · rw [Sum.elim_inr, halfRight_mem_midLine_iff, inr_mem_boundary_sum_iff,
      halfRight_mem_boundary_iff]
    constructor
    · intro h
      exact ⟨Or.inl h, by rw [h]; exact zero_ne_one⟩
    · rintro ⟨h | h, h1⟩
      · exact h
      · exact absurd h h1

/-- A point of the strip or of the surface that goes to a boundary point of the surface is a
boundary point. -/
theorem mem_boundary_of_sumElim_half_mem_boundary (x : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)
    (hx : Sum.elim (halfLeft N) (halfRight N) x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N)) :
    x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) := by
  rcases x with p | p
  · rw [Sum.elim_inl, halfLeft_mem_boundary_iff] at hx
    exact (inl_mem_boundary_sum_iff p).2 (Or.inl hx)
  · rw [Sum.elim_inr, halfRight_mem_boundary_iff] at hx
    exact (inr_mem_boundary_sum_iff p).2 (Or.inr hx)

/-- A point of the strip and a point of the surface with the same image go to the middle
line. -/
theorem halfLeft_mem_midLine_of_eq_halfRight {p : Icc (0 : ℝ) 1 × ℝ} {q : surface N}
    (h : halfLeft N p = halfRight N q) : halfLeft N p ∈ midLine N :=
  Bigon.half_zero_mem_midLine_of_eq_half_one (congrArg Subtype.val h)

/-- Two different points of the strip and the surface have the same image only over the middle
line. -/
theorem eq_or_mem_midLine_of_sumElim_half_eq (x y : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)
    (hxy : Sum.elim (halfLeft N) (halfRight N) x = Sum.elim (halfLeft N) (halfRight N) y) :
    x = y ∨ Sum.elim (halfLeft N) (halfRight N) x ∈ midLine N := by
  rcases x with p | p <;> rcases y with q | q
  · exact Or.inl (congrArg Sum.inl (injective_halfLeft hxy))
  · exact Or.inr (halfLeft_mem_midLine_of_eq_halfRight hxy)
  · refine Or.inr ?_
    rw [hxy]
    exact halfLeft_mem_midLine_of_eq_halfRight hxy.symm
  · exact Or.inl (congrArg Sum.inr (injective_halfRight hxy))

/-- At most two points of the strip and the surface lie over one point of the surface. -/
theorem sumElim_half_fibre_le_two (x y z : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)
    (hxy : Sum.elim (halfLeft N) (halfRight N) x = Sum.elim (halfLeft N) (halfRight N) y)
    (hyz : Sum.elim (halfLeft N) (halfRight N) y = Sum.elim (halfLeft N) (halfRight N) z) :
    x = y ∨ y = z ∨ x = z := by
  have hxz := hxy.trans hyz
  rcases x with p | p <;> rcases y with q | q <;> rcases z with s | s
  · exact Or.inl (congrArg Sum.inl (injective_halfLeft hxy))
  · exact Or.inl (congrArg Sum.inl (injective_halfLeft hxy))
  · exact Or.inr (Or.inr (congrArg Sum.inl (injective_halfLeft hxz)))
  · exact Or.inr (Or.inl (congrArg Sum.inr (injective_halfRight hyz)))
  · exact Or.inr (Or.inl (congrArg Sum.inl (injective_halfLeft hyz)))
  · exact Or.inr (Or.inr (congrArg Sum.inr (injective_halfRight hxz)))
  · exact Or.inl (congrArg Sum.inr (injective_halfRight hxy))
  · exact Or.inl (congrArg Sum.inr (injective_halfRight hxy))

/-- The two halves of the surface, taken together, are injective on every connected component
of the boundary of the disjoint union of the strip and the surface. -/
theorem eq_of_sumElim_half_eq_of_mem_component (x y : (Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)
    (hxy : Sum.elim (halfLeft N) (halfRight N) x = Sum.elim (halfLeft N) (halfRight N) y)
    (hy : y ∈ connectedComponentIn
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N)) x) :
    x = y := by
  have hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary ((Icc (0 : ℝ) 1 × ℝ) ⊕ surface N) := by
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
    exact congrArg Sum.inl (injective_halfLeft hxy)
  · have hp : p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (surface N) := by
      rcases hx with ⟨p', -, e⟩ | ⟨p', hp', e⟩
      · cases e
      · rwa [← Sum.inr_injective e]
    rw [connectedComponentIn_inr hp] at hy
    obtain ⟨q, -, rfl⟩ := hy
    exact congrArg Sum.inr (injective_halfRight hxy)

/-! ### The wall and the orientation -/

/-- The middle line of the surface is a wall curve: it is closed, does not meet the boundary,
and is the zero set of the first coordinate shifted by `1 / 2`, whose differential does not
vanish. -/
theorem isWallCurve_midLine : IsWallCurve ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (midLine N) := by
  have hsm : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun z : surface N => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2) :=
    (Bigon.contMDiff_fst_sub (1 / 2)).comp contMDiff_subtype_val
  refine ⟨isClosed_midLine, Set.disjoint_left.2 fun z hz hb => ?_, fun x _ =>
    ⟨univ, Filter.univ_mem, fun z => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2, hsm.contMDiffOn,
      ?_, fun z _ => ?_⟩⟩
  · rw [mem_midLine_iff] at hz
    rcases (mem_boundary_iff z).1 hb with h | h <;> rw [h] at hz <;> norm_num at hz
  · ext z
    simp [mem_midLine_iff, sub_eq_zero]
  · have h := mfderiv_comp z
      (((Bigon.contMDiff_fst_sub (1 / 2)) (z : Icc (0 : ℝ) 1 × ℝ)).mdifferentiableAt (by simp))
      (mdifferentiableAt_subtype_val z)
    have h' : mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ)
        (fun z : surface N => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2) z =
        mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ)
          (fun w : Icc (0 : ℝ) 1 × ℝ => (w.1 : ℝ) - 1 / 2) (z : Icc (0 : ℝ) 1 × ℝ) := by
      refine h.trans ?_
      rw [Manifold.mfderiv_opens_subtype_val]
      exact ContinuousLinearMap.comp_id _
    rw [h']
    exact Bigon.mfderiv_fst_sub_ne_zero (1 / 2) _

/-- The two halves of the surface, taken together as one map of the strip and of the surface,
carry the orientations of the bigon and of the surface to the orientation of the surface. -/
theorem preserves_sumElim_half :
    (Bigon.orientation.sum (orientation N)).Preserves (orientation N)
      (Sum.elim (halfLeft N) (halfRight N)) := by
  rw [Manifold.Orientation.preserves_sum_iff, Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun p => ?_, fun p => ?_⟩
  · exact preservesAt_restrictOpens_of_comp ((contMDiff_halfLeft p).mdifferentiableAt (by simp))
      (Bigon.preserves_half 0 p)
  · refine preservesAt_restrictOpens_of_comp
      ((contMDiff_halfRight p).mdifferentiableAt (by simp)) ?_
    show (orientation N).PreservesAt Bigon.orientation
      (Bigon.IsCoproduct.half 1 ∘ (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ)) p
    exact Manifold.Orientation.PreservesAt.comp
      (Bigon.preserves_half 1 (p : Icc (0 : ℝ) 1 × ℝ))
      (Bigon.orientation.restrictOpens_preserves (surface N) p)
      ((Bigon.contMDiff_half 1 (p : Icc (0 : ℝ) 1 × ℝ)).mdifferentiableAt (by simp))
      (mdifferentiableAt_subtype_val p)

end NotchedStrip

end Skein
