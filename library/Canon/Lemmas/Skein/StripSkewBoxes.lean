/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.StripBoxes

/-!
# Bands across the strip whose framing is not vertical and upwards

Two thickened bands of the thickened strip `([-1, 1] × ℝ) × (-1, 1)` which run across the strip
like the straight bands `StripBox.box`, but whose framing at the two ends is not the one asked
of a framed link with boundary: the band `StripBox.tiltBox` is tilted along the boundary lines,
and the band `StripBox.downBox` is vertical with the framing pointing downwards.

## Main definitions and results

* `StripBox.tiltBox`: the point with parameters `(t, s, u)` lies over
  `(2 t - 1, (s - 1/2) / 4 + (u - 1/2) / 4)` at the height `(s - 1/2) / 4`;
  `StripBox.tiltBox_fst_ne`: across the band the shadow moves along the boundary line;
  `StripBox.tiltBox_snd_lt`: the height grows across the band.
* `StripBox.downBox`: the point with parameters `(t, s, u)` lies over `(2 t - 1, (u - 1/2) / 4)`
  at the height `-(s - 1/2) / 4`; `StripBox.downBox_fst_eq`: the band is vertical;
  `StripBox.downBox_snd_lt`: the height falls across the band.
* `StripBox.tiltBox_injective`, `StripBox.downBox_injective`: both bands are embedded, and by
  the lemmas `_mem_interior`, `_mem_boundary` they meet the boundary exactly in their two ends.
-/

open Set unitInterval Topology
open scoped Manifold

noncomputable section

namespace StripBox

attribute [local instance] fact_neg_one_lt_one fact_neg_one_le_one

/-! ### A tilted band -/

/-- The thickened band across the strip which is tilted along the boundary lines: the point
with parameters `(t, s, u)` lies over `(2 t - 1, (s - 1/2) / 4 + (u - 1/2) / 4)` at the height
`(s - 1/2) / 4`. -/
def tiltBox : C(I × I × I, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    ((⟨2 * (p.1 : ℝ) - 1, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩,
        ((p.2.1 : ℝ) - 1 / 2) / 4 + ((p.2.2 : ℝ) - 1 / 2) / 4),
      ⟨((p.2.1 : ℝ) - 1 / 2) / 4, by constructor <;> linarith [p.2.1.2.1, p.2.1.2.2]⟩)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
      (Continuous.subtype_mk ?_ _) <;> fun_prop

theorem tiltBox_fst_fst (p : I × I × I) : ((tiltBox p).1.1 : ℝ) = 2 * (p.1 : ℝ) - 1 := rfl

theorem tiltBox_fst_snd (p : I × I × I) :
    (tiltBox p).1.2 = ((p.2.1 : ℝ) - 1 / 2) / 4 + ((p.2.2 : ℝ) - 1 / 2) / 4 := rfl

theorem tiltBox_snd (p : I × I × I) : ((tiltBox p).2 : ℝ) = ((p.2.1 : ℝ) - 1 / 2) / 4 := rfl

/-- The height grows across the tilted band. -/
theorem tiltBox_snd_lt (t u : I) {s s' : I} (h : s < s') :
    ((tiltBox (t, FramedLink.band s, u)).2 : ℝ) < (tiltBox (t, FramedLink.band s', u)).2 := by
  have h' : (s : ℝ) < s' := h
  rw [tiltBox_snd, tiltBox_snd]
  show ((1 + 2 * (s : ℝ)) / 4 - 1 / 2) / 4 < ((1 + 2 * (s' : ℝ)) / 4 - 1 / 2) / 4
  linarith

/-- Across the tilted band the shadow moves: the edge of the ribbon does not lie over the point
of the surface under the core. -/
theorem tiltBox_fst_ne (t : I) :
    (tiltBox (t, FramedLink.band 0, (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 ≠
      (tiltBox (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
        (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 := by
  intro h
  have h1 := congrArg Prod.snd h
  rw [tiltBox_fst_snd, tiltBox_fst_snd] at h1
  have h2 : ((1 + 2 * (0 : ℝ)) / 4 - 1 / 2) / 4 + ((1 / 2 : ℝ) - 1 / 2) / 4 =
      ((1 / 2 : ℝ) - 1 / 2) / 4 + ((1 / 2 : ℝ) - 1 / 2) / 4 := h1
  norm_num at h2

/-- Away from its two ends the tilted band lies over the interior of the strip. -/
theorem tiltBox_mem_interior {t : I} (x : I × I) (h0 : 0 < t) (h1 : t < 1) :
    (tiltBox (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_interior_iff, tiltBox_fst_fst]
  constructor <;> linarith

/-- The two ends of the tilted band lie over the boundary of the strip. -/
theorem tiltBox_mem_boundary {t : I} (ht : t ∈ ({0, 1} : Set I)) (x : I × I) :
    (tiltBox (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_iff, tiltBox_fst_fst]
  rcases ht with h | h
  · left
    rw [h]
    norm_num
  · right
    have h' : t = 1 := h
    rw [h']
    norm_num

/-- The tilted band is embedded. -/
theorem tiltBox_injective : Function.Injective tiltBox := by
  rintro ⟨t, s, u⟩ ⟨t', s', u'⟩ h
  have hx : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r => (r.1.1 : ℝ)) h
  have hy : ((s : ℝ) - 1 / 2) / 4 + ((u : ℝ) - 1 / 2) / 4 =
      ((s' : ℝ) - 1 / 2) / 4 + ((u' : ℝ) - 1 / 2) / 4 := congrArg (fun r => r.1.2) h
  have hz : ((s : ℝ) - 1 / 2) / 4 = ((s' : ℝ) - 1 / 2) / 4 := congrArg (fun r => (r.2 : ℝ)) h
  have ht : t = t' := Subtype.ext (by linarith)
  have hs : s = s' := Subtype.ext (by linarith)
  have hu : u = u' := Subtype.ext (by linarith)
  rw [ht, hs, hu]

/-! ### A band framed downwards -/

/-- The thickened band across the strip whose framing is vertical and points downwards: the
point with parameters `(t, s, u)` lies over `(2 t - 1, (u - 1/2) / 4)` at the height
`-(s - 1/2) / 4`. -/
def downBox : C(I × I × I, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) where
  toFun p :=
    ((⟨2 * (p.1 : ℝ) - 1, by constructor <;> linarith [p.1.2.1, p.1.2.2]⟩,
        ((p.2.2 : ℝ) - 1 / 2) / 4),
      ⟨-(((p.2.1 : ℝ) - 1 / 2) / 4), by constructor <;> linarith [p.2.1.2.1, p.2.1.2.2]⟩)
  continuous_toFun := by
    refine Continuous.prodMk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_)
      (Continuous.subtype_mk ?_ _) <;> fun_prop

theorem downBox_fst_fst (p : I × I × I) : ((downBox p).1.1 : ℝ) = 2 * (p.1 : ℝ) - 1 := rfl

theorem downBox_fst_snd (p : I × I × I) : (downBox p).1.2 = ((p.2.2 : ℝ) - 1 / 2) / 4 := rfl

theorem downBox_snd (p : I × I × I) : ((downBox p).2 : ℝ) = -(((p.2.1 : ℝ) - 1 / 2) / 4) := rfl

/-- The band framed downwards is vertical: the shadow of a point does not depend on the
parameter across the band. -/
theorem downBox_fst_eq (t s s' u : I) : (downBox (t, s, u)).1 = (downBox (t, s', u)).1 := rfl

/-- The height falls across the band framed downwards. -/
theorem downBox_snd_lt (t u : I) {s s' : I} (h : s < s') :
    ((downBox (t, FramedLink.band s', u)).2 : ℝ) < (downBox (t, FramedLink.band s, u)).2 := by
  have h' : (s : ℝ) < s' := h
  rw [downBox_snd, downBox_snd]
  show -(((1 + 2 * (s' : ℝ)) / 4 - 1 / 2) / 4) < -(((1 + 2 * (s : ℝ)) / 4 - 1 / 2) / 4)
  linarith

/-- Away from its two ends the band framed downwards lies over the interior of the strip. -/
theorem downBox_mem_interior {t : I} (x : I × I) (h0 : 0 < t) (h1 : t < 1) :
    (downBox (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).interior (Icc (-1 : ℝ) 1 × ℝ) := by
  have h0' : (0 : ℝ) < t := h0
  have h1' : (t : ℝ) < 1 := h1
  rw [mem_interior_iff, downBox_fst_fst]
  constructor <;> linarith

/-- The two ends of the band framed downwards lie over the boundary of the strip. -/
theorem downBox_mem_boundary {t : I} (ht : t ∈ ({0, 1} : Set I)) (x : I × I) :
    (downBox (t, x)).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
  rw [mem_boundary_iff, downBox_fst_fst]
  rcases ht with h | h
  · left
    rw [h]
    norm_num
  · right
    have h' : t = 1 := h
    rw [h']
    norm_num

/-- The band framed downwards is embedded. -/
theorem downBox_injective : Function.Injective downBox := by
  rintro ⟨t, s, u⟩ ⟨t', s', u'⟩ h
  have hx : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r => (r.1.1 : ℝ)) h
  have hy : ((u : ℝ) - 1 / 2) / 4 = ((u' : ℝ) - 1 / 2) / 4 := congrArg (fun r => r.1.2) h
  have hz : -(((s : ℝ) - 1 / 2) / 4) = -(((s' : ℝ) - 1 / 2) / 4) :=
    congrArg (fun r => (r.2 : ℝ)) h
  have ht : t = t' := Subtype.ext (by linarith)
  have hs : s = s' := Subtype.ext (by linarith)
  have hu : u = u' := Subtype.ext (by linarith)
  rw [ht, hs, hu]

/-- The two ends of one band across the strip lie on different boundary lines: two ends of
the bands `tiltBox`, `downBox` or any other map with first coordinate `2 t - 1` which lie on one
boundary line have the same parameter `t`. -/
theorem eq_of_fst_fst_eq {t t' : I} (h : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1) : t = t' :=
  Subtype.ext (by linarith)

end StripBox
