/-
Immersions of the closed strip into itself which keep its two edges.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Immersions of the closed strip which keep its edges

The change of parameters between two parametrisations of one band is a map of the closed strip
`ℝ × [-1, 1]` to itself.  This file isolates what the comparison of the two cores uses of it, with
no manifold in sight: `Skein.IsStripImmersion ψ` says that `ψ` is smooth on the closed strip,
injective there with injective derivative, maps the upper edge to the upper edge, the lower edge
to the lower edge and the open strip into the open strip.

Near an edge such a map is controlled by the edge.  Along the lower edge the second coordinate
`ψ₂` is constant, so its derivative in the direction of the edge vanishes there, and its
derivative across the edge is positive.  On a compact piece of the edge this gives a collar on
which `∂ψ₂/∂u ≥ c > 0` (`Skein.IsStripImmersion.exists_collar_bot`) and
`|∂ψ₂/∂s| ≤ C (1 + u)` (`Skein.IsStripImmersion.exists_bound_bot`).  For a map which commutes with
the translation by `2π` along the strip, the levels near the upper edge are graphs over the first
coordinate (`Skein.IsStripImmersion.exists_fst_deriv_pos`).

## Main definitions

* `Skein.IsStripImmersion ψ`: the map `ψ` is an injective immersion of the closed strip
  `ℝ × [-1, 1]` into itself, smooth up to the edges, which keeps the upper and the lower edge.

## Main results

* `Skein.IsStripImmersion.contDiffAt`: in the open strip the map is smooth in the usual sense.
* `Skein.IsStripImmersion.fderivWithin_bot_snd`, `Skein.IsStripImmersion.fderivWithin_bot_pos`:
  the derivative of the second coordinate at a point of the lower edge.
* `Skein.IsStripImmersion.exists_collar_bot`, `Skein.IsStripImmersion.exists_bound_bot`,
  `Skein.IsStripImmersion.exists_snd_ge`: the three uniform estimates near and away from the lower
  edge.
* `Skein.IsStripImmersion.exists_fst_deriv_pos`: for a map commuting with the translation along
  the strip, the levels near the upper edge are graphs over the first coordinate.
-/

open Set Filter Topology Function
open scoped ContDiff

noncomputable section

namespace Skein

/-- Derivatives within the closed strip are unique. -/
theorem uniqueDiffOn_closedStrip : UniqueDiffOn ℝ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
  UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc (by norm_num))

/-- The closed strip is convex. -/
theorem convex_closedStrip : Convex ℝ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
  convex_univ.prod (convex_Icc _ _)

/-- The closed strip is a neighbourhood of each point of the open strip. -/
theorem closedStrip_mem_nhds {p : ℝ × ℝ} (hp : |p.2| < 1) :
    (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) ∈ 𝓝 p :=
  mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, abs_lt.1 hp⟩)
    (prod_mono subset_rfl Ioo_subset_Icc_self)

/-- A point whose second coordinate is at most `1` in absolute value lies in the closed strip. -/
theorem mem_closedStrip {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
  ⟨mem_univ _, abs_le.1 hp⟩

/-- A *strip immersion*: an injective immersion `ψ` of the closed strip `ℝ × [-1, 1]` into itself,
smooth up to the edges, which maps the upper edge to the upper edge, the lower edge to the lower
edge and the open strip into the open strip.  The derivative is taken within the closed strip, so
that it makes sense at the points of the edges. -/
structure IsStripImmersion (ψ : ℝ × ℝ → ℝ × ℝ) : Prop where
  /-- The map is smooth on the closed strip. -/
  contDiffOn : ContDiffOn ℝ ∞ ψ (univ ×ˢ Icc (-1 : ℝ) 1)
  /-- The map is injective on the closed strip. -/
  injOn : InjOn ψ (univ ×ˢ Icc (-1 : ℝ) 1)
  /-- The derivative within the closed strip is injective at each of its points. -/
  injective_fderivWithin : ∀ p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)),
    Injective (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p)
  /-- The upper edge goes to the upper edge. -/
  snd_top : ∀ s : ℝ, (ψ (s, 1)).2 = 1
  /-- The lower edge goes to the lower edge. -/
  snd_bot : ∀ s : ℝ, (ψ (s, -1)).2 = -1
  /-- The open strip goes into the open strip. -/
  abs_snd_lt : ∀ p : ℝ × ℝ, |p.2| < 1 → |(ψ p).2| < 1

namespace IsStripImmersion

variable {ψ : ℝ × ℝ → ℝ × ℝ}

/-- A strip immersion maps the closed strip into itself. -/
theorem abs_snd_le (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : |(ψ p).2| ≤ 1 := by
  rcases hp.lt_or_eq with h | h
  · exact (hψ.abs_snd_lt p h).le
  · rcases (abs_eq (by norm_num)).1 h with h1 | h1
    · rw [show p = (p.1, 1) from Prod.ext rfl h1, hψ.snd_top]
      simp
    · rw [show p = (p.1, -1) from Prod.ext rfl h1, hψ.snd_bot]
      simp

/-- Off the lower edge, the second coordinate of a strip immersion is greater than `-1`. -/
theorem neg_one_lt_snd (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (h1 : -1 < p.2) (h2 : p.2 ≤ 1) :
    -1 < (ψ p).2 := by
  rcases h2.lt_or_eq with h | h
  · exact (abs_lt.1 (hψ.abs_snd_lt p (abs_lt.2 ⟨h1, h⟩))).1
  · rw [show p = (p.1, 1) from Prod.ext rfl h, hψ.snd_top]
    norm_num

/-- A strip immersion is continuous on the closed strip. -/
theorem continuousOn (hψ : IsStripImmersion ψ) : ContinuousOn ψ (univ ×ˢ Icc (-1 : ℝ) 1) :=
  hψ.contDiffOn.continuousOn

/-- A strip immersion has its derivative within the closed strip as derivative there. -/
theorem hasFDerivWithinAt (hψ : IsStripImmersion ψ) {p : ℝ × ℝ}
    (hp : p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ))) :
    HasFDerivWithinAt ψ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p) (univ ×ˢ Icc (-1 : ℝ) 1) p :=
  (hψ.contDiffOn.differentiableOn (by simp) p hp).hasFDerivWithinAt

/-- In the open strip, a strip immersion is smooth in the usual sense. -/
theorem contDiffAt (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    ContDiffAt ℝ ∞ ψ p :=
  hψ.contDiffOn.contDiffAt (closedStrip_mem_nhds hp)

/-- In the open strip, the derivative of a strip immersion is its derivative within the closed
strip. -/
theorem hasFDerivAt (hψ : IsStripImmersion ψ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    HasFDerivAt ψ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p) p :=
  (hψ.hasFDerivWithinAt (mem_closedStrip hp.le)).hasFDerivAt (closedStrip_mem_nhds hp)

/-- The derivative of a strip immersion within the closed strip depends continuously on the
point. -/
theorem continuousOn_fderivWithin (hψ : IsStripImmersion ψ) :
    ContinuousOn (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
  hψ.contDiffOn.continuousOn_fderivWithin uniqueDiffOn_closedStrip (by simp)

/-- The derivative of a strip immersion in a fixed direction depends continuously on the
point. -/
theorem continuousOn_fderivWithin_apply (hψ : IsStripImmersion ψ) (v : ℝ × ℝ) :
    ContinuousOn (fun p => fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p v)
      (univ ×ˢ Icc (-1 : ℝ) 1) :=
  hψ.continuousOn_fderivWithin.clm_apply continuousOn_const

/-! ### The derivative at the edges -/

/-- **Along the lower edge the second coordinate is constant to first order.** -/
theorem fderivWithin_bot_snd (hψ : IsStripImmersion ψ) (s : ℝ) :
    (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) (1, 0)).2 = 0 := by
  have hp : ((s, -1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, by simp⟩
  have hmin : IsLocalMinOn (fun p => (ψ p).2) (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) := by
    refine IsMinOn.localize fun q hq => ?_
    show (ψ (s, -1)).2 ≤ (ψ q).2
    rw [hψ.snd_bot]
    exact (abs_le.1 (hψ.abs_snd_le (abs_le.2 hq.2))).1
  refine hmin.hasFDerivWithinAt_eq_zero (hψ.hasFDerivWithinAt hp).snd
    (mem_posTangentConeAt_of_segment_subset ?_) (mem_posTangentConeAt_of_segment_subset ?_)
  · exact convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩
  · exact convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩

/-- **Along the upper edge the second coordinate is constant to first order.** -/
theorem fderivWithin_top_snd (hψ : IsStripImmersion ψ) (s : ℝ) :
    (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (1, 0)).2 = 0 := by
  have hp : ((s, 1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, by simp⟩
  have hmax : IsLocalMaxOn (fun p => (ψ p).2) (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) := by
    refine IsMaxOn.localize fun q hq => ?_
    show (ψ q).2 ≤ (ψ (s, 1)).2
    rw [hψ.snd_top]
    exact (abs_le.1 (hψ.abs_snd_le (abs_le.2 hq.2))).2
  refine hmax.hasFDerivWithinAt_eq_zero (hψ.hasFDerivWithinAt hp).snd
    (mem_posTangentConeAt_of_segment_subset ?_) (mem_posTangentConeAt_of_segment_subset ?_)
  · exact convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩
  · exact convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩

/-- **Across the lower edge the second coordinate increases to first order.** -/
theorem fderivWithin_bot_pos (hψ : IsStripImmersion ψ) (s : ℝ) :
    0 < (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) (0, 1)).2 := by
  have hp : ((s, -1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := ⟨mem_univ _, by simp⟩
  have hmin : IsLocalMinOn (fun p => (ψ p).2) (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) := by
    refine IsMinOn.localize fun q hq => ?_
    show (ψ (s, -1)).2 ≤ (ψ q).2
    rw [hψ.snd_bot]
    exact (abs_le.1 (hψ.abs_snd_le (abs_le.2 hq.2))).1
  have h0 : 0 ≤ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) (0, 1)).2 :=
    hmin.hasFDerivWithinAt_nonneg (hψ.hasFDerivWithinAt hp).snd
      (mem_posTangentConeAt_of_segment_subset
        (convex_closedStrip.segment_subset hp ⟨mem_univ _, by simp⟩))
  refine lt_of_le_of_ne h0 fun hne => ?_
  -- otherwise the derivative kills a nonzero vector
  set D := fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, -1) with hD
  have h1 := hψ.fderivWithin_bot_snd s
  rw [← hD] at h1
  have hinj : ∀ v : ℝ × ℝ, D v = 0 → v = 0 := fun v hv =>
    hψ.injective_fderivWithin _ hp (hv.trans (map_zero D).symm)
  have h2 : D ((D (0, 1)).1, -(D (1, 0)).1) = 0 := by
    have e : (((D (0, 1)).1, -(D (1, 0)).1) : ℝ × ℝ) =
        (D (0, 1)).1 • ((1, 0) : ℝ × ℝ) + (-(D (1, 0)).1) • ((0, 1) : ℝ × ℝ) := by
      ext <;> simp
    rw [e, map_add, map_smul, map_smul]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_zero, h1, ← hne]
      ring
  have h4 : (D (1, 0)).1 = 0 := by simpa using congrArg Prod.snd (hinj _ h2)
  have h6 := hinj (1, 0) (Prod.ext h4 h1)
  simpa using congrArg Prod.fst h6

/-! ### Uniform estimates near the lower edge -/

/-- **The collar of the lower edge: the derivative across it.**  Over a bounded piece of the
lower edge there is a collar of positive height on which the second coordinate of a strip
immersion increases across the strip at a rate bounded below. -/
theorem exists_collar_bot (hψ : IsStripImmersion ψ) (a b : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∃ c : ℝ, 0 < c ∧ ∀ s ∈ Icc a b, ∀ u ∈ Icc (-1 : ℝ) (-1 + ρ),
      c ≤ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (0, 1)).2 := by
  set f : ℝ × ℝ → ℝ := fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (0, 1)).2
  have hfc : ContinuousOn f (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_snd.comp_continuousOn (hψ.continuousOn_fderivWithin_apply (0, 1))
  have hsub : Icc a b ×ˢ Icc (-1 : ℝ) 0 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    prod_mono (subset_univ _) (Icc_subset_Icc le_rfl (by norm_num))
  -- a positive lower bound on the edge
  obtain ⟨c, hc0, hc⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc a b ×ˢ ({-1} : Set ℝ))).exists_forall_le' (a := 0)
    (hfc.mono (prod_mono (subset_univ _) (by simp))) (fun p hp => by
      rw [show p = (p.1, -1) from Prod.ext rfl hp.2]
      exact hψ.fderivWithin_bot_pos p.1)
  -- which persists in a collar, by uniform continuity
  have huc := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc (-1 : ℝ) 0)).uniformContinuousOn_of_continuous (hfc.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc (c / 2) (by positivity)
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, c / 2, by positivity,
    fun s hs u hu => ?_⟩
  have hu1 : u ≤ -1 + δ / 2 := hu.2.trans (by linarith [min_le_left (δ / 2) 1])
  have hu2 : u ≤ 0 := hu.2.trans (by linarith [min_le_right (δ / 2) 1])
  have h1 : dist (f (s, u)) (f (s, -1)) < c / 2 := by
    refine hδ (s, u) ⟨hs, hu.1, hu2⟩ (s, -1) ⟨hs, by simp⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _),
      abs_of_nonneg (by linarith [hu.1])]
    linarith
  have h2 := hc (s, -1) ⟨hs, rfl⟩
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).1]

/-- **The collar of the lower edge: the derivative along it.**  Over a bounded piece of the
lower edge, the rate at which the second coordinate of a strip immersion changes along the strip
is bounded by a multiple of the height above the edge. -/
theorem exists_bound_bot (hψ : IsStripImmersion ψ) (a b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc a b, ∀ u ∈ Icc (-1 : ℝ) 0,
      |(fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, u) (1, 0)).2| ≤ C * (1 + u) := by
  set f : ℝ × ℝ → ℝ := fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).2
  have hle : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
    rw [one_add_one_eq_two]
    exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
  have hD : ContDiffOn ℝ 1 (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hψ.contDiffOn.fderivWithin uniqueDiffOn_closedStrip hle
  have hf1 : ContDiffOn ℝ 1 f (univ ×ˢ Icc (-1 : ℝ) 1) :=
    (hD.clm_apply contDiffOn_const).snd
  have hfd : ∀ p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)), HasFDerivWithinAt f
      (fderivWithin ℝ f (univ ×ˢ Icc (-1 : ℝ) 1) p) (univ ×ˢ Icc (-1 : ℝ) 1) p := fun p hp =>
    (hf1.differentiableOn (by simp) p hp).hasFDerivWithinAt
  have hfc : ContinuousOn (fderivWithin ℝ f (univ ×ˢ Icc (-1 : ℝ) 1)) (univ ×ˢ Icc (-1 : ℝ) 1) :=
    hf1.continuousOn_fderivWithin uniqueDiffOn_closedStrip le_rfl
  have hsub : Icc a b ×ˢ Icc (-1 : ℝ) 0 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    prod_mono (subset_univ _) (Icc_subset_Icc le_rfl (by norm_num))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc (-1 : ℝ) 0)).exists_bound_of_continuousOn (hfc.mono hsub)
  refine ⟨max C 1, by positivity, fun s hs u hu => ?_⟩
  have hconv : Convex ℝ (Icc a b ×ˢ Icc (-1 : ℝ) 0) := (convex_Icc a b).prod (convex_Icc _ _)
  have h1 := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp => (hfd p (hsub hp)).mono hsub) (fun p hp => (hC p hp).trans (le_max_left C 1))
    (x := (s, -1)) (y := (s, u)) ⟨hs, by simp⟩ ⟨hs, hu⟩
  have h2 : f (s, -1) = 0 := hψ.fderivWithin_bot_snd s
  have h3 : ‖((s, u) : ℝ × ℝ) - (s, -1)‖ = 1 + u := by
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      max_eq_right (abs_nonneg _), abs_of_nonneg (by linarith [hu.1])]
    ring
  rwa [h2, sub_zero, Real.norm_eq_abs, h3] at h1

/-- **Away from the lower edge** the second coordinate of a strip immersion stays away from
`-1`, uniformly over a bounded piece of the strip. -/
theorem exists_snd_ge (hψ : IsStripImmersion ψ) (a b : ℝ) {u₀ : ℝ} (hu₀ : -1 < u₀) :
    ∃ m : ℝ, 0 < m ∧ ∀ s ∈ Icc a b, ∀ u ∈ Icc u₀ 1, -1 + m ≤ (ψ (s, u)).2 := by
  have hsub : Icc a b ×ˢ Icc u₀ 1 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    prod_mono (subset_univ _) (Icc_subset_Icc hu₀.le le_rfl)
  obtain ⟨c, hc0, hc⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc a b ×ˢ Icc u₀ 1)).exists_forall_le' (a := -1)
    (continuous_snd.comp_continuousOn (hψ.continuousOn.mono hsub))
    (fun p hp => hψ.neg_one_lt_snd (hu₀.trans_le hp.2.1) hp.2.2)
  refine ⟨c + 1, by linarith, fun s hs u hu => ?_⟩
  have := hc (s, u) ⟨hs, hu⟩
  simp only [Function.comp_apply] at this
  linarith

/-! ### Maps commuting with the translation along the strip -/

/-- The derivative of a strip immersion which commutes with the translation by `2π` along the
strip is invariant under this translation. -/
theorem fderivWithin_add_two_pi (hψ : IsStripImmersion ψ)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2))
    {p : ℝ × ℝ} (hp : |p.2| ≤ 1) :
    fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (p.1 + 2 * Real.pi, p.2) =
      fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p := by
  set v : ℝ × ℝ := (2 * Real.pi, 0) with hv
  have hp' : p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := mem_closedStrip hp
  have hpv : p + v = (p.1 + 2 * Real.pi, p.2) := by ext <;> simp [hv]
  have hτ : HasFDerivWithinAt (fun q : ℝ × ℝ => q - v) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
      (univ ×ˢ Icc (-1 : ℝ) 1) (p + v) := (hasFDerivWithinAt_id _ _).sub_const v
  have h1 : HasFDerivWithinAt ψ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p)
      (univ ×ˢ Icc (-1 : ℝ) 1) (p + v - v) := by
    rw [add_sub_cancel_right]
    exact hψ.hasFDerivWithinAt hp'
  have hmaps : MapsTo (fun q : ℝ × ℝ => q - v) (univ ×ˢ Icc (-1 : ℝ) 1)
      (univ ×ˢ Icc (-1 : ℝ) 1) := fun q hq =>
    ⟨mem_univ _, by simpa [hv] using hq.2⟩
  have h2 := (h1.comp (p + v) hτ hmaps).add_const v
  rw [ContinuousLinearMap.comp_id] at h2
  have hcongr : ∀ q ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)),
      ψ q = (ψ ∘ fun q : ℝ × ℝ => q - v) q + v := by
    intro q hq
    have h3 := hper (q - v) (by simpa [hv] using abs_le.2 hq.2)
    have h4 : ((q - v).1 + 2 * Real.pi, (q - v).2) = q := by ext <;> simp [hv]
    rw [h4] at h3
    rw [h3]
    ext <;> simp [hv]
  have h5 : HasFDerivWithinAt ψ (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p)
      (univ ×ˢ Icc (-1 : ℝ) 1) (p + v) :=
    h2.congr hcongr (hcongr _ ⟨mem_univ _, by simpa [hv] using hp'.2⟩)
  rw [← hpv]
  exact h5.fderivWithin (uniqueDiffOn_closedStrip _ ⟨mem_univ _, by simpa [hv] using hp'.2⟩)

/-- **The levels near the upper edge are graphs.**  For a strip immersion which commutes with
the translation by `2π` along the strip, there is a level `1 - η` near the upper edge along which
the first coordinate of the image increases: the image of this level is a graph over the first
coordinate. -/
theorem exists_fst_deriv_pos (hψ : IsStripImmersion ψ)
    (hper : ∀ p : ℝ × ℝ, |p.2| ≤ 1 →
      ψ (p.1 + 2 * Real.pi, p.2) = ((ψ p).1 + 2 * Real.pi, (ψ p).2)) :
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧ ∀ s : ℝ, 0 < (fderiv ℝ ψ (s, 1 - η) (1, 0)).1 := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  set f : ℝ × ℝ → ℝ := fun p => (fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p (1, 0)).1
    with hf
  have hfc : ContinuousOn f (univ ×ˢ Icc (-1 : ℝ) 1) :=
    continuous_fst.comp_continuousOn (hψ.continuousOn_fderivWithin_apply (1, 0))
  have htop : ∀ s : ℝ, ((s, 1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) := fun s =>
    ⟨mem_univ _, by simp⟩
  -- on the upper edge `f` does not vanish
  have hne : ∀ s, f (s, 1) ≠ 0 := by
    intro s h0
    have h1 : fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) (s, 1) (1, 0) = 0 := Prod.ext
        h0 (hψ.fderivWithin_top_snd s)
    have h2 := hψ.injective_fderivWithin _ (htop s) (h1.trans (map_zero _).symm)
    simpa using congrArg Prod.fst h2
  -- it is the derivative of the first coordinate along the upper edge
  have hder : ∀ s, HasDerivAt (fun t => (ψ (t, 1)).1) (f (s, 1)) s := by
    intro s
    have hγ : HasDerivAt (fun t : ℝ => ((t, 1) : ℝ × ℝ)) (1, 0) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s 1)
    have h1 := (hψ.hasFDerivWithinAt (htop s)).comp_hasDerivAt s hγ
      (Eventually.of_forall fun t => htop t)
    exact hasFDerivAt_fst.comp_hasDerivAt s h1
  -- which increases by `2π` over a period, so `f` is positive somewhere on the edge
  obtain ⟨s₀, -, hs₀⟩ := exists_hasDerivAt_eq_slope (fun t => (ψ (t, 1)).1) (fun s => f (s, 1))
    hpi (fun t _ => (hder t).continuousAt.continuousWithinAt) (fun t _ => hder t)
  have hpos0 : 0 < f (s₀, 1) := by
    rw [hs₀]
    have h1 := congrArg Prod.fst (hper (0, 1) (by simp))
    simp only [zero_add] at h1
    rw [h1]
    have : (ψ (0, 1)).1 + 2 * Real.pi - (ψ (0, 1)).1 = 2 * Real.pi - 0 := by ring
    rw [this, div_self (by linarith)]
    exact one_pos
  -- hence everywhere on the edge
  have hpos : ∀ s, 0 < f (s, 1) := by
    intro s
    by_contra hle
    have hlt : f (s, 1) ≤ 0 := not_lt.1 hle
    have hcont : ContinuousOn (fun t => f (t, 1)) (uIcc s s₀) :=
      hfc.comp (by fun_prop : Continuous fun t : ℝ => ((t, 1) : ℝ × ℝ)).continuousOn
        (fun t _ => htop t)
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (f (s, 1)) (f (s₀, 1)) from mem_uIcc.2 (Or.inl ⟨hlt, hpos0.le⟩))
    exact hne t ht
  -- a positive lower bound on a period of the edge, which persists in a collar
  have hsub : Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1 ⊆ (univ ×ˢ Icc (-1 : ℝ) 1) :=
    prod_mono (subset_univ _) (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨c, hc0, hc⟩ := (isCompact_Icc.prod isCompact_singleton :
    IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ ({1} : Set ℝ))).exists_forall_le' (a := 0)
    (hfc.mono (prod_mono (subset_univ _) (by simp))) (fun p hp => by
      rw [show p = (p.1, 1) from Prod.ext rfl hp.2]
      exact hpos p.1)
  have huc := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) 1)).uniformContinuousOn_of_continuous
    (hfc.mono hsub)
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ0, hδ⟩ := huc c hc0
  have hη1 : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
  have hη2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have hη0 : 0 < min (δ / 2) (1 / 2) := by positivity
  refine ⟨min (δ / 2) (1 / 2), hη0, by linarith, fun s => ?_⟩
  set η := min (δ / 2) (1 / 2) with hη
  have hη3 : |1 - η| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  -- reduce to one period
  have hperf : Function.Periodic (fun s => f (s, 1 - η)) (2 * Real.pi) := fun s => by
    show f (s + 2 * Real.pi, 1 - η) = f (s, 1 - η)
    simp only [hf]
    rw [hψ.fderivWithin_add_two_pi hper (p := (s, 1 - η)) hη3.le]
  obtain ⟨t, ht, hst⟩ := hperf.exists_mem_Ico₀ hpi s
  rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds (p := (s, 1 - η)) hη3)]
  show 0 < f (s, 1 - η)
  rw [show f (s, 1 - η) = f (t, 1 - η) from hst]
  have ht' : t ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self ht
  have h1 : dist (f (t, 1 - η)) (f (t, 1)) < c := by
    refine hδ (t, 1 - η) ⟨ht', by constructor <;> linarith⟩ (t, 1) ⟨ht', by simp⟩ ?_
    rw [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg _)]
    rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη0]
    linarith
  have h2 := hc (t, 1) ⟨ht', rfl⟩
  rw [Real.dist_eq] at h1
  linarith [(abs_lt.1 h1).1]

end IsStripImmersion

end Skein
