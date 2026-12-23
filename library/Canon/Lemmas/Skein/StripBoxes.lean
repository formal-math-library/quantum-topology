/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.Analysis.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Boxes over the strip `[-1, 1] × ℝ`

The strip `[-1, 1] × ℝ` is a surface with boundary, the two lines `{-1} × ℝ` and `{1} × ℝ`.
This file collects explicit thickened bands of its thickening `([-1, 1] × ℝ) × (-1, 1)`, with
the facts about them which the tests of framed links with boundary use: straight bands across
the strip at the elevations `0` and `1/2` (`StripBox.box`), the translations along the strip
(`StripBox.shift`), a box inside a boundary face of the slab `[-1, 1] × ℝ²`
(`StripBox.slabBox`), two bands which cross over (`StripBox.crossBox`), and a closed band
(`StripBox.ring`).

## Main definitions and results

* `StripBox.mem_boundary_iff`, `StripBox.mem_interior_iff`: the boundary and the interior of
  the strip.
* `StripBox.mem_connectedComponentIn_boundary_iff`: two boundary points of the strip lie on
  one boundary line exactly when their first coordinates agree.
* `StripBox.box y₀ b`: the band across the strip over the segment `y = y₀`, at the elevation
  `StripBox.elev b`, thickened; `StripBox.box_injective`: such bands are disjoint as soon as
  their elevations differ or their positions differ by more than `1/4`.
* `StripBox.shift c`: the translation by `c` along the strip, and `StripBox.shiftPath c`: the
  translations by `t * c`.
* `StripBox.slabBox`: a box in the boundary face `{-1} × ℝ²` of the slab.
* `StripBox.crossBox b`: the two crossed bands, over the segments `y = 0` and `y = 1`, whose
  elevations run from `0` to `1/2` and from `1/2` to `0`; `StripBox.crossBox_injective`: they
  are disjoint.
* `StripBox.ring`: a closed band over the interior of the strip, below the straight bands.
* `StripBox.fold`: a continuous map of the thickened strip which lays the band at the elevation
  `1/2` onto the band at the elevation `0`.
-/

open Set unitInterval Topology
open scoped Manifold

noncomputable section

namespace StripBox

/-- The inequality `-1 < 1`, for the manifold structure of the interval `[-1, 1]`. -/
theorem fact_neg_one_lt_one : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩

/-- The inequality `-1 ≤ 1`, for the end points of the interval `[-1, 1]`. -/
theorem fact_neg_one_le_one : Fact ((-1 : ℝ) ≤ 1) := ⟨by norm_num⟩

attribute [local instance] fact_neg_one_lt_one fact_neg_one_le_one

/-! ### The strip -/

/-- The least element of `Icc (-1 : ℝ) 1` is `-1`. -/
theorem coe_bot : ((⊥ : Icc (-1 : ℝ) 1) : ℝ) = -1 := rfl

/-- The greatest element of `Icc (-1 : ℝ) 1` is `1`. -/
theorem coe_top : ((⊤ : Icc (-1 : ℝ) 1) : ℝ) = 1 := rfl

/-- The boundary of the strip `[-1, 1] × ℝ` is the pair of lines `{-1} × ℝ` and `{1} × ℝ`. -/
theorem mem_boundary_iff (p : Icc (-1 : ℝ) 1 × ℝ) :
    p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) ↔
      (p.1 : ℝ) = -1 ∨ (p.1 : ℝ) = 1 := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  constructor
  · rintro ⟨h | h, -⟩
    · exact Or.inl (by rw [h]; rfl)
    · exact Or.inr (by rw [show p.1 = ⊤ from h]; rfl)
  · rintro (h | h)
    · exact ⟨Or.inl (Subtype.ext h), mem_univ _⟩
    · exact ⟨Or.inr (Subtype.ext h), mem_univ _⟩

/-- The interior of the strip `[-1, 1] × ℝ` is the open strip. -/
theorem mem_interior_iff (p : Icc (-1 : ℝ) 1 × ℝ) :
    p ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) ↔
      -1 < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 := by
  rw [← ModelWithCorners.compl_boundary, mem_compl_iff, mem_boundary_iff]
  constructor
  · intro h
    exact ⟨lt_of_le_of_ne p.1.2.1 fun e => h (Or.inl e.symm),
      lt_of_le_of_ne p.1.2.2 fun e => h (Or.inr e)⟩
  · rintro ⟨h1, h2⟩ (h | h)
    · exact h1.ne' h
    · exact h2.ne h

/-- Two boundary points of the strip lie on one of the two boundary lines exactly when their
first coordinates agree. -/
theorem mem_connectedComponentIn_boundary_iff {p q : Icc (-1 : ℝ) 1 × ℝ}
    (hq : q ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) :
    p ∈ connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) q ↔
      p.1 = q.1 := by
  constructor
  · intro hp
    have hpre := isPreconnected_connectedComponentIn
      (F := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) (x := q)
    have hsub := connectedComponentIn_subset
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) q
    have hqmem := mem_connectedComponentIn hq
    -- the first coordinate is a continuous function with values `-1`, `1` on the component
    have himg : IsPreconnected ((fun r : Icc (-1 : ℝ) 1 × ℝ => (r.1 : ℝ)) ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) q) :=
      hpre.image _ (by fun_prop : Continuous fun r : Icc (-1 : ℝ) 1 × ℝ => (r.1 : ℝ)).continuousOn
    by_contra hne
    have hne' : (p.1 : ℝ) ≠ q.1 := fun e => hne (Subtype.ext e)
    have h0 : (0 : ℝ) ∈ (fun r : Icc (-1 : ℝ) 1 × ℝ => (r.1 : ℝ)) ''
        connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)) q := by
      rcases (mem_boundary_iff p).1 (hsub hp) with h1 | h1 <;>
        rcases (mem_boundary_iff q).1 hq with h2 | h2
      · exact absurd (h1.trans h2.symm) hne'
      · exact himg.Icc_subset (mem_image_of_mem _ hp) (mem_image_of_mem _ hqmem)
          ⟨by rw [h1]; norm_num, by rw [h2]; norm_num⟩
      · exact himg.Icc_subset (mem_image_of_mem _ hqmem) (mem_image_of_mem _ hp)
          ⟨by rw [h2]; norm_num, by rw [h1]; norm_num⟩
      · exact absurd (h1.trans h2.symm) hne'
    obtain ⟨r, hr, hr0⟩ := h0
    have hr0' : (r.1 : ℝ) = 0 := hr0
    rcases (mem_boundary_iff r).1 (hsub hr) with h | h <;> rw [hr0'] at h <;> norm_num at h
  · intro h
    -- the boundary line through `q` is connected
    have hline : IsPreconnected (range fun y : ℝ => ((q.1, y) : Icc (-1 : ℝ) 1 × ℝ)) :=
      isPreconnected_range (by fun_prop)
    have hsub : (range fun y : ℝ => ((q.1, y) : Icc (-1 : ℝ) 1 × ℝ)) ⊆
        ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
      rintro _ ⟨y, rfl⟩
      exact (mem_boundary_iff _).2 ((mem_boundary_iff q).1 hq)
    exact hline.subset_connectedComponentIn ⟨q.2, rfl⟩ hsub ⟨p.2, by rw [← h]⟩

/-! ### Straight bands across the strip -/

/-- The elevation of the band labelled `b`: `0` or `1/2`. -/
def elev (b : Bool) : ℝ := if b then 1 / 2 else 0

/-- The elevation of the band labelled `false` is `0`. -/
theorem elev_false : elev false = 0 := rfl

/-- The elevation of the band labelled `true` is `1 / 2`. -/
theorem elev_true : elev true = 1 / 2 := rfl

/-- The elevation `elev b` is non-negative. -/
theorem elev_nonneg (b : Bool) : 0 ≤ elev b := by
  cases b <;> norm_num [elev]

/-- The elevation `elev b` is at most `1 / 2`. -/
theorem elev_le (b : Bool) : elev b ≤ 1 / 2 := by
  cases b <;> norm_num [elev]

/-- The elevations of two bands with different labels differ by `1 / 2`. -/
theorem abs_elev_sub_of_ne {b b' : Bool} (h : b ≠ b') : |elev b - elev b'| = 1 / 2 := by
  cases b <;> cases b' <;> simp [elev] at h ⊢

/-- The thickened band across the strip over the segment `y = y₀`, at the elevation `elev b`:
the point with parameters `(t, s, u)` lies over `(2 t - 1, y₀ + (u - 1/2) / 4)` at the height
`elev b + (s - 1/2) / 4`. -/
def box (y₀ : ℝ) (b : Bool) : C(I × I × I, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    ((⟨2 * (p.1 : ℝ) - 1, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩,
        y₀ + ((p.2.2 : ℝ) - 1 / 2) / 4),
      ⟨elev b + ((p.2.1 : ℝ) - 1 / 2) / 4, by
        constructor <;> linarith [p.2.1.2.1, p.2.1.2.2, elev_nonneg b, elev_le b]⟩)
  continuous_toFun :=
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)

/-- The first coordinate of the point of `box y₀ b` with parameters `p` is `2 * p.1 - 1`. -/
theorem box_fst_fst (y₀ : ℝ) (b : Bool) (p : I × I × I) :
    ((box y₀ b p).1.1 : ℝ) = 2 * (p.1 : ℝ) - 1 := rfl

/-- The second coordinate of the point of `box y₀ b` with parameters `p` is `y₀ + (p.2.2 - 1 / 2) /
4`. -/
theorem box_fst_snd (y₀ : ℝ) (b : Bool) (p : I × I × I) :
    (box y₀ b p).1.2 = y₀ + ((p.2.2 : ℝ) - 1 / 2) / 4 := rfl

/-- The height of the point of `box y₀ b` with parameters `p` is `elev b + (p.2.1 - 1 / 2) / 4`. -/
theorem box_snd (y₀ : ℝ) (b : Bool) (p : I × I × I) :
    ((box y₀ b p).2 : ℝ) = elev b + ((p.2.1 : ℝ) - 1 / 2) / 4 := rfl

/-- The shadow of a point of a band does not depend on the parameter across the band. -/
theorem box_fst_eq (y₀ : ℝ) (b : Bool) (t s s' u : I) :
    (box y₀ b (t, s, u)).1 = (box y₀ b (t, s', u)).1 := rfl

/-- The height grows across the band. -/
theorem box_snd_lt (y₀ : ℝ) (b : Bool) (t u : I) {s s' : I} (h : s < s') :
    ((box y₀ b (t, FramedLink.band s, u)).2 : ℝ) < (box y₀ b (t, FramedLink.band s', u)).2 := by
  have h' : (s : ℝ) < s' := h
  rw [box_snd, box_snd]
  show elev b + ((1 + 2 * (s : ℝ)) / 4 - 1 / 2) / 4 < elev b + ((1 + 2 * (s' : ℝ)) / 4 - 1 / 2) / 4
  linarith

/-- The core of the band runs at the elevation `elev b`. -/
theorem box_snd_core (y₀ : ℝ) (b : Bool) (t : I) (u : I) :
    ((box y₀ b (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), u)).2 : ℝ) = elev b := by
  rw [box_snd]
  show elev b + ((1 / 2 : ℝ) - 1 / 2) / 4 = elev b
  ring

/-- The core of the band runs over the segment `y = y₀`. -/
theorem box_fst_snd_core (y₀ : ℝ) (b : Bool) (t s : I) :
    (box y₀ b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2 = y₀ := by
  rw [box_fst_snd]
  show y₀ + ((1 / 2 : ℝ) - 1 / 2) / 4 = y₀
  ring

/-- Away from its two ends a band lies over the interior of the strip. -/
theorem box_mem_interior (y₀ : ℝ) (b : Bool) {t : I} (x : I × I) (h0 : 0 < t) (h1 : t < 1) :
    (box y₀ b (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_interior_iff, box_fst_fst]
  constructor <;> linarith

/-- The two ends of a band lie over the boundary of the strip. -/
theorem box_mem_boundary (y₀ : ℝ) (b : Bool) {t : I} (ht : t ∈ ({0, 1} : Set I)) (x : I × I) :
    (box y₀ b (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_iff, box_fst_fst]
  rcases ht with h | h
  · left
    rw [h]
    norm_num
  · right
    have h' : t = 1 := h
    rw [h']
    norm_num

/-- Bands are pairwise disjoint, and each is embedded, as soon as any two of them have
different elevations or positions further than `1/4` apart. -/
theorem box_injective {κ : Type*} (y : κ → ℝ) (b : κ → Bool)
    (hsep : ∀ k k', k ≠ k' → b k ≠ b k' ∨ 1 / 4 < |y k - y k'|) :
    Function.Injective fun p : κ × (I × I × I) => box (y p.1) (b p.1) p.2 := by
  rintro ⟨k, t, s, u⟩ ⟨k', t', s', u'⟩ h
  have hx : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r => (r.1.1 : ℝ)) h
  have hy : y k + ((u : ℝ) - 1 / 2) / 4 = y k' + ((u' : ℝ) - 1 / 2) / 4 :=
    congrArg (fun r => r.1.2) h
  have hz : elev (b k) + ((s : ℝ) - 1 / 2) / 4 = elev (b k') + ((s' : ℝ) - 1 / 2) / 4 :=
    congrArg (fun r => (r.2 : ℝ)) h
  have hk : k = k' := by
    by_contra hne
    rcases hsep k k' hne with hb | hyy
    · have h1 := abs_elev_sub_of_ne hb
      have h2 : elev (b k) - elev (b k') = ((s' : ℝ) - s) / 4 := by linarith
      rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
      have h3 : |(s' : ℝ) - s| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [s.2.1, s.2.2, s'.2.1, s'.2.2]
      linarith
    · have h2 : y k - y k' = ((u' : ℝ) - u) / 4 := by linarith
      rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hyy
      have h3 : |(u' : ℝ) - u| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
      linarith
  subst hk
  have ht : t = t' := Subtype.ext (by linarith)
  have hs : s = s' := Subtype.ext (by linarith)
  have hu : u = u' := Subtype.ext (by linarith)
  rw [ht, hs, hu]

/-- A family indexed by the empty type does not affect injectivity. -/
theorem injective_sumElim_of_isEmpty {α β γ : Type*} [IsEmpty α] (c : α → γ) {g : β → γ}
    (hg : Function.Injective g) : Function.Injective (Sum.elim c g) := by
  rintro (a | p) (a' | p') h
  · exact isEmptyElim a
  · exact isEmptyElim a
  · exact isEmptyElim a'
  · exact congrArg Sum.inr (hg h)

/-! ### Translations along the strip -/

/-- The translation of the thickened strip by `c` along the strip. -/
def shift (c : ℝ) : ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) ≃ₜ
    ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :=
  ((Homeomorph.refl _).prodCongr (Homeomorph.addRight c)).prodCongr (Homeomorph.refl _)

/-- The translation `shift c` adds `c` to the coordinate along the strip and keeps the other
coordinates. -/
theorem shift_apply (c : ℝ) (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    shift c p = ((p.1.1, p.1.2 + c), p.2) := rfl

/-- The translations by `t * c`, for `t` in the unit interval, in one map. -/
def shiftPath (c : ℝ) : C(I × ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1),
    (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun q := ((q.2.1.1, q.2.1.2 + (q.1 : ℝ) * c), q.2.2)
  continuous_toFun := by fun_prop

/-- At the time `t`, the map `shiftPath c` is the translation `shift (t * c)`. -/
theorem shiftPath_apply (c : ℝ) (t : I) (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    shiftPath c (t, p) = shift (t * c) p := rfl

/-- A translated band is the band over the translated segment. -/
theorem shift_box (c y₀ : ℝ) (b : Bool) (p : I × I × I) :
    shift c (box y₀ b p) = box (y₀ + c) b p := by
  rw [shift_apply]
  refine Prod.ext (Prod.ext rfl ?_) rfl
  show y₀ + ((p.2.2 : ℝ) - 1 / 2) / 4 + c = y₀ + c + ((p.2.2 : ℝ) - 1 / 2) / 4
  ring

/-! ### A box in a boundary face of the slab -/

/-- The boundary of the slab `[-1, 1] × ℝ²` contains the face `{-1} × ℝ²`. -/
theorem bot_mem_boundary_slab (v : ℝ × ℝ) :
    ((⊥ : Icc (-1 : ℝ) 1), v) ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ × ℝ)).boundary (Icc (-1 : ℝ) 1 × (ℝ × ℝ)) := by
  rw [ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  exact ⟨Or.inl rfl, mem_univ _⟩

/-- A thickened band inside the boundary face `{-1} × ℝ²` of the slab `[-1, 1] × ℝ²`: the point
with parameters `(t, s, u)` lies over `(-1, t, u)` at the height `t / 4 + (s - 1/2) / 8`. -/
def slabBox : C(I × I × I, (Icc (-1 : ℝ) 1 × (ℝ × ℝ)) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    (((⊥ : Icc (-1 : ℝ) 1), ((p.1 : ℝ), (p.2.2 : ℝ))),
      ⟨(p.1 : ℝ) / 4 + ((p.2.1 : ℝ) - 1 / 2) / 8, by
        constructor <;> linarith [p.1.2.1, p.1.2.2, p.2.1.2.1, p.2.1.2.2]⟩)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk continuous_const (by fun_prop)) ?_
    exact Continuous.subtype_mk (by fun_prop) _

/-- The point of `slabBox` with parameters `p` lies over the point `(-1, p.1, p.2.2)` of the slab.
-/
theorem slabBox_fst (p : I × I × I) :
    (slabBox p).1 = ((⊥ : Icc (-1 : ℝ) 1), ((p.1 : ℝ), (p.2.2 : ℝ))) := rfl

/-- The height of the point of `slabBox` with parameters `p` is `p.1 / 4 + (p.2.1 - 1 / 2) / 8`. -/
theorem slabBox_snd (p : I × I × I) :
    ((slabBox p).2 : ℝ) = (p.1 : ℝ) / 4 + ((p.2.1 : ℝ) - 1 / 2) / 8 := rfl

/-- The map `slabBox` is injective. -/
theorem slabBox_injective : Function.Injective slabBox := by
  rintro ⟨t, s, u⟩ ⟨t', s', u'⟩ h
  have h1 : ((t : ℝ), (u : ℝ)) = ((t' : ℝ), (u' : ℝ)) := congrArg (fun r => r.1.2) h
  have hz : (t : ℝ) / 4 + ((s : ℝ) - 1 / 2) / 8 = (t' : ℝ) / 4 + ((s' : ℝ) - 1 / 2) / 8 :=
    congrArg (fun r => (r.2 : ℝ)) h
  have ht : (t : ℝ) = t' := congrArg Prod.fst h1
  have hu : (u : ℝ) = u' := congrArg Prod.snd h1
  have hs : (s : ℝ) = s' := by linarith
  rw [Subtype.ext ht, Subtype.ext hu, Subtype.ext hs]

/-- The whole box lies over the boundary of the slab. -/
theorem slabBox_mem_boundary (p : I × I × I) :
    (slabBox p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ × ℝ)).boundary (Icc (-1 : ℝ) 1 × (ℝ × ℝ)) :=
  bot_mem_boundary_slab _

/-- The height grows across the band. -/
theorem slabBox_snd_lt (t u : I) {s s' : I} (h : s < s') :
    ((slabBox (t, FramedLink.band s, u)).2 : ℝ) < (slabBox (t, FramedLink.band s', u)).2 := by
  have h' : (s : ℝ) < s' := h
  rw [slabBox_snd, slabBox_snd]
  show (t : ℝ) / 4 + ((1 + 2 * (s : ℝ)) / 4 - 1 / 2) / 8 <
    (t : ℝ) / 4 + ((1 + 2 * (s' : ℝ)) / 4 - 1 / 2) / 8
  linarith

/-! ### Crossed bands across the strip -/

/-- The elevation of the crossed band labelled `b` at the parameter `t`: it runs linearly from
`elev b` at the left end to `elev (!b)` at the right end. -/
def crossElev (b : Bool) (t : ℝ) : ℝ := elev b + t * (elev (!b) - elev b)

/-- The elevation of the crossed band labelled `b` at the parameter `0` is `elev b`. -/
theorem crossElev_zero (b : Bool) : crossElev b 0 = elev b := by
  simp [crossElev]

/-- The elevation of the crossed band labelled `b` at the parameter `1` is `elev (!b)`. -/
theorem crossElev_one (b : Bool) : crossElev b 1 = elev (!b) := by
  simp [crossElev]

/-- For `t` in `[0, 1]`, the elevation `crossElev b t` is non-negative. -/
theorem crossElev_nonneg (b : Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ crossElev b t := by
  cases b <;> simp only [crossElev, elev_false, elev_true, Bool.not_false, Bool.not_true] <;>
    linarith

/-- For `t` in `[0, 1]`, the elevation `crossElev b t` is at most `1 / 2`. -/
theorem crossElev_le (b : Bool) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : crossElev b t ≤ 1 / 2 := by
  cases b <;> simp only [crossElev, elev_false, elev_true, Bool.not_false, Bool.not_true] <;>
    linarith

/-- The position of the crossed band labelled `b` along the strip: `0` or `1`. -/
def crossPos (b : Bool) : ℝ := if b then 1 else 0

/-- The position of the crossed band labelled `false` is `0`. -/
theorem crossPos_false : crossPos false = 0 := rfl

/-- The position of the crossed band labelled `true` is `1`. -/
theorem crossPos_true : crossPos true = 1 := by simp [crossPos]

/-- The positions of two crossed bands with different labels differ by `1`. -/
theorem abs_crossPos_sub_of_ne {b b' : Bool} (h : b ≠ b') : |crossPos b - crossPos b'| = 1 := by
  cases b <;> cases b' <;> simp [crossPos] at h ⊢

/-- The thickened crossed band labelled `b`: the point with parameters `(t, s, u)` lies over
`(2 t - 1, crossPos b + (u - 1/2) / 4)` at the height `crossElev b t + (s - 1/2) / 4`.  The
band labelled `false` runs over the segment `y = 0` and climbs from the elevation `0` to `1/2`;
the band labelled `true` runs over `y = 1` and descends from `1/2` to `0`. -/
def crossBox (b : Bool) : C(I × I × I, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    ((⟨2 * (p.1 : ℝ) - 1, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩,
        crossPos b + ((p.2.2 : ℝ) - 1 / 2) / 4),
      ⟨crossElev b p.1 + ((p.2.1 : ℝ) - 1 / 2) / 4, by
        constructor <;> linarith [p.2.1.2.1, p.2.1.2.2, crossElev_nonneg b p.1.2.1 p.1.2.2,
          crossElev_le b p.1.2.1 p.1.2.2]⟩)
  continuous_toFun :=
    ((Continuous.subtype_mk (by fun_prop) _).prodMk (by fun_prop)).prodMk
      (Continuous.subtype_mk (by unfold crossElev; fun_prop) _)

/-- The first coordinate of the point of `crossBox b` with parameters `p` is `2 * p.1 - 1`. -/
theorem crossBox_fst_fst (b : Bool) (p : I × I × I) :
    ((crossBox b p).1.1 : ℝ) = 2 * (p.1 : ℝ) - 1 := rfl

/-- The second coordinate of the point of `crossBox b` with parameters `p` is `crossPos b + (p.2.2 -
1 / 2) / 4`. -/
theorem crossBox_fst_snd (b : Bool) (p : I × I × I) :
    (crossBox b p).1.2 = crossPos b + ((p.2.2 : ℝ) - 1 / 2) / 4 := rfl

/-- The height of the point of `crossBox b` with parameters `p` is `crossElev b p.1 + (p.2.1 - 1 /
2) / 4`. -/
theorem crossBox_snd (b : Bool) (p : I × I × I) :
    ((crossBox b p).2 : ℝ) = crossElev b p.1 + ((p.2.1 : ℝ) - 1 / 2) / 4 := rfl

/-- The height grows across a crossed band. -/
theorem crossBox_snd_lt (b : Bool) (t u : I) {s s' : I} (h : s < s') :
    ((crossBox b (t, FramedLink.band s, u)).2 : ℝ) <
      (crossBox b (t, FramedLink.band s', u)).2 := by
  have h' : (s : ℝ) < s' := h
  rw [crossBox_snd, crossBox_snd]
  show crossElev b t + ((1 + 2 * (s : ℝ)) / 4 - 1 / 2) / 4 <
    crossElev b t + ((1 + 2 * (s' : ℝ)) / 4 - 1 / 2) / 4
  linarith

/-- The core of a crossed band runs at the elevation `crossElev b t`. -/
theorem crossBox_snd_core (b : Bool) (t u : I) :
    ((crossBox b (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), u)).2 : ℝ) = crossElev b t := by
  rw [crossBox_snd]
  show crossElev b t + ((1 / 2 : ℝ) - 1 / 2) / 4 = crossElev b t
  ring

/-- The core of a crossed band runs over the segment `y = crossPos b`. -/
theorem crossBox_fst_snd_core (b : Bool) (t s : I) :
    (crossBox b (t, s, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.2 = crossPos b := by
  rw [crossBox_fst_snd]
  show crossPos b + ((1 / 2 : ℝ) - 1 / 2) / 4 = crossPos b
  ring

/-- Away from its two ends a crossed band lies over the interior of the strip. -/
theorem crossBox_mem_interior (b : Bool) {t : I} (x : I × I) (h0 : 0 < t) (h1 : t < 1) :
    (crossBox b (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_interior_iff, crossBox_fst_fst]
  constructor <;> linarith

/-- The two ends of a crossed band lie over the boundary of the strip. -/
theorem crossBox_mem_boundary (b : Bool) {t : I} (ht : t ∈ ({0, 1} : Set I)) (x : I × I) :
    (crossBox b (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_iff, crossBox_fst_fst]
  rcases ht with h | h
  · left
    rw [h]
    norm_num
  · right
    have h' : t = 1 := h
    rw [h']
    norm_num

/-- The two crossed bands are disjoint, and each is embedded. -/
theorem crossBox_injective :
    Function.Injective fun p : Bool × (I × I × I) => crossBox p.1 p.2 := by
  rintro ⟨k, t, s, u⟩ ⟨k', t', s', u'⟩ h
  have hx : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r => (r.1.1 : ℝ)) h
  have hy : crossPos k + ((u : ℝ) - 1 / 2) / 4 = crossPos k' + ((u' : ℝ) - 1 / 2) / 4 :=
    congrArg (fun r => r.1.2) h
  have hz : crossElev k t + ((s : ℝ) - 1 / 2) / 4 = crossElev k' t' + ((s' : ℝ) - 1 / 2) / 4 :=
    congrArg (fun r => (r.2 : ℝ)) h
  have hk : k = k' := by
    by_contra hne
    have h1 := abs_crossPos_sub_of_ne hne
    have h2 : crossPos k - crossPos k' = ((u' : ℝ) - u) / 4 := by linarith
    rw [h2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h1
    have h3 : |(u' : ℝ) - u| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [u.2.1, u.2.2, u'.2.1, u'.2.2]
    linarith
  subst hk
  have ht : t = t' := Subtype.ext (by linarith)
  subst ht
  have hs : s = s' := Subtype.ext (by linarith)
  have hu : u = u' := Subtype.ext (by linarith)
  rw [hs, hu]

/-! ### A closed band over the strip -/

/-- A point of the circle of radius `(1 + u) / 4` around the origin has first coordinate at most
`1/2` in absolute value. -/
theorem abs_ring_re_le (θ : Circle) (u : I) : |(1 + (u : ℝ)) / 4 * (θ : ℂ).re| ≤ 1 / 2 := by
  have h1 : |(θ : ℂ).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (Circle.norm_coe θ).le
  have h0 : (0 : ℝ) ≤ (1 + (u : ℝ)) / 4 := by linarith [u.2.1]
  rw [abs_mul, abs_of_nonneg h0]
  nlinarith [u.2.2, abs_nonneg (θ : ℂ).re]

/-- A thickened closed band over the strip, below the straight bands: the point with parameters
`(θ, s, u)` lies over the point `((1 + u) / 4) θ` of the circle of radius `(1 + u) / 4` around
the origin, at the height `-1/2 + (s - 1/2) / 4`. -/
def ring : C(Circle × I × I, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    ((⟨(1 + (p.2.2 : ℝ)) / 4 * (p.1 : ℂ).re, by
          have h := abs_le.1 (abs_ring_re_le p.1 p.2.2)
          constructor <;> linarith [h.1, h.2]⟩,
        (1 + (p.2.2 : ℝ)) / 4 * (p.1 : ℂ).im),
      ⟨-1 / 2 + ((p.2.1 : ℝ) - 1 / 2) / 4, by
        constructor <;> linarith [p.2.1.2.1, p.2.1.2.2]⟩)
  continuous_toFun := by
    have hr : Continuous fun p : Circle × I × I => (1 + (p.2.2 : ℝ)) / 4 := by fun_prop
    have hre : Continuous fun p : Circle × I × I => (p.1 : ℂ).re :=
      Complex.continuous_re.comp (by fun_prop)
    have him : Continuous fun p : Circle × I × I => (p.1 : ℂ).im :=
      Complex.continuous_im.comp (by fun_prop)
    exact ((Continuous.subtype_mk (hr.mul hre) _).prodMk (hr.mul him)).prodMk
      (Continuous.subtype_mk (by fun_prop) _)

/-- The first coordinate of the point of `ring` with parameters `p` is `(1 + p.2.2) / 4` times the
real part of `p.1`. -/
theorem ring_fst_fst (p : Circle × I × I) :
    ((ring p).1.1 : ℝ) = (1 + (p.2.2 : ℝ)) / 4 * (p.1 : ℂ).re := rfl

/-- The second coordinate of the point of `ring` with parameters `p` is `(1 + p.2.2) / 4` times the
imaginary part of `p.1`. -/
theorem ring_fst_snd (p : Circle × I × I) :
    (ring p).1.2 = (1 + (p.2.2 : ℝ)) / 4 * (p.1 : ℂ).im := rfl

/-- The height of the point of `ring` with parameters `p` is `-1 / 2 + (p.2.1 - 1 / 2) / 4`. -/
theorem ring_snd (p : Circle × I × I) :
    ((ring p).2 : ℝ) = -1 / 2 + ((p.2.1 : ℝ) - 1 / 2) / 4 := rfl

/-- The closed band lies over the interior of the strip. -/
theorem ring_mem_interior (p : Circle × I × I) :
    (ring p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) := by
  have h := abs_le.1 (abs_ring_re_le p.1 p.2.2)
  rw [mem_interior_iff, ring_fst_fst]
  constructor <;> linarith [h.1, h.2]

/-- The closed band lies below the straight bands. -/
theorem ring_snd_lt_box_snd (p : Circle × I × I) (y₀ : ℝ) (b : Bool) (q : I × I × I) :
    ((ring p).2 : ℝ) < (box y₀ b q).2 := by
  rw [ring_snd, box_snd]
  linarith [p.2.1.2.2, q.2.1.2.1, elev_nonneg b]

/-- The closed band is embedded. -/
theorem ring_injective : Function.Injective ring := by
  rintro ⟨θ, s, u⟩ ⟨θ', s', u'⟩ h
  have hx : (1 + (u : ℝ)) / 4 * (θ : ℂ).re = (1 + (u' : ℝ)) / 4 * (θ' : ℂ).re :=
    congrArg (fun r => (r.1.1 : ℝ)) h
  have hy : (1 + (u : ℝ)) / 4 * (θ : ℂ).im = (1 + (u' : ℝ)) / 4 * (θ' : ℂ).im :=
    congrArg (fun r => r.1.2) h
  have hz : -1 / 2 + ((s : ℝ) - 1 / 2) / 4 = -1 / 2 + ((s' : ℝ) - 1 / 2) / 4 :=
    congrArg (fun r => (r.2 : ℝ)) h
  have hθ : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
    have h1 := Circle.normSq_coe θ
    rw [Complex.normSq_apply] at h1
    nlinarith [h1]
  have hθ' : (θ' : ℂ).re ^ 2 + (θ' : ℂ).im ^ 2 = 1 := by
    have h1 := Circle.normSq_coe θ'
    rw [Complex.normSq_apply] at h1
    nlinarith [h1]
  have hr : (0 : ℝ) < (1 + (u : ℝ)) / 4 := by linarith [u.2.1]
  have hr' : (0 : ℝ) < (1 + (u' : ℝ)) / 4 := by linarith [u'.2.1]
  have hsq : ((1 + (u : ℝ)) / 4) ^ 2 = ((1 + (u' : ℝ)) / 4) ^ 2 := by
    have e1 : ((1 + (u : ℝ)) / 4) ^ 2 =
        ((1 + (u : ℝ)) / 4 * (θ : ℂ).re) ^ 2 + ((1 + (u : ℝ)) / 4 * (θ : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hθ, mul_one]
    have e2 : ((1 + (u' : ℝ)) / 4) ^ 2 =
        ((1 + (u' : ℝ)) / 4 * (θ' : ℂ).re) ^ 2 + ((1 + (u' : ℝ)) / 4 * (θ' : ℂ).im) ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, hθ', mul_one]
    rw [e1, e2, hx, hy]
  have hrr : (1 + (u : ℝ)) / 4 = (1 + (u' : ℝ)) / 4 := by nlinarith [hsq, hr, hr']
  have hu : u = u' := Subtype.ext (by linarith)
  subst hu
  have hre : (θ : ℂ).re = (θ' : ℂ).re := mul_left_cancel₀ hr.ne' hx
  have him : (θ : ℂ).im = (θ' : ℂ).im := mul_left_cancel₀ hr.ne' hy
  have hθθ : θ = θ' := Circle.ext (Complex.ext hre him)
  have hs : s = s' := Subtype.ext (by linarith)
  rw [hθθ, hs]

/-! ### A fold of the thickened strip -/

/-- The fold of the thickened strip which lays the elevation `1/2` onto the elevation `0`: the
point at the height `z` goes to the height `|z - 1/4| - 1/4`.  It is continuous and not
injective. -/
def fold : C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p := (p.1, ⟨|(p.2 : ℝ) - 1 / 4| - 1 / 4, by
    have h1 := p.2.2.1
    have h2 := p.2.2.2
    have h3 : |(p.2 : ℝ) - 1 / 4| < 5 / 4 := abs_lt.2 ⟨by linarith, by linarith⟩
    constructor <;> linarith [abs_nonneg ((p.2 : ℝ) - 1 / 4)]⟩)
  continuous_toFun := by
    have h : Continuous fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 =>
        |(p.2 : ℝ) - 1 / 4| - 1 / 4 :=
      (continuous_abs.comp (by fun_prop : Continuous
        fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (p.2 : ℝ) - 1 / 4)).sub continuous_const
    exact continuous_fst.prodMk (Continuous.subtype_mk h _)

/-- The fold `fold` keeps the coordinates of a point in the strip. -/
theorem fold_fst (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) : (fold p).1 = p.1 := rfl

/-- The fold `fold` sends a point at the height `z` to the height `|z - 1 / 4| - 1 / 4`. -/
theorem fold_snd (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    ((fold p).2 : ℝ) = |(p.2 : ℝ) - 1 / 4| - 1 / 4 := rfl

/-- The fold lays the band at the elevation `1/2` onto the band at the elevation `0`. -/
theorem fold_box_true (y₀ : ℝ) (p : I × I × I) : fold (box y₀ true p) = box y₀ false p := by
  refine Prod.ext (fold_fst _) (Subtype.ext ?_)
  rw [fold_snd, box_snd, box_snd, elev_true, elev_false,
    abs_of_nonneg (by linarith [p.2.1.2.1])]
  ring

/-- The fold turns the band at the elevation `0` upside down. -/
theorem fold_box_false (y₀ : ℝ) (t s u : I) :
    fold (box y₀ false (t, s, u)) = box y₀ false (t, σ s, u) := by
  refine Prod.ext ((fold_fst _).trans (box_fst_eq y₀ false t s (σ s) u)) (Subtype.ext ?_)
  rw [fold_snd, box_snd, box_snd, elev_false, unitInterval.coe_symm_eq,
    abs_of_nonpos (by linarith [s.2.2])]
  ring

/-- The fold keeps the core of the band at the elevation `0`. -/
theorem fold_box_false_core (y₀ : ℝ) (t u : I) :
    fold (box y₀ false (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), u)) =
      box y₀ false (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), u) := by
  rw [fold_box_false]
  exact congrArg (fun s : I => box y₀ false (t, s, u)) (Subtype.ext (by
    rw [unitInterval.coe_symm_eq]
    norm_num))

/-- The middle half of the unit interval is symmetric. -/
theorem band_symm (s : I) : FramedLink.band (σ s) = σ (FramedLink.band s) :=
  Subtype.ext (by
    rw [unitInterval.coe_symm_eq]
    show (1 + 2 * ((σ s : I) : ℝ)) / 4 = 1 - (1 + 2 * (s : ℝ)) / 4
    rw [unitInterval.coe_symm_eq]
    ring)

end StripBox
