/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Relative.AmbientMap
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Canon.Lemmas.Skein.Relative.IsoGeneric
import Canon.Lemmas.Skein.Relative.IsoNarrow
import Canon.Lemmas.Skein.Relative.PlaneLift
import Canon.Lemmas.Skein.Relative.Subbands
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.TwoCores.Generic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Pushing a relative framed link off the cocores of the dent

Let `D` be a smooth embedding of the plane in a surface `F`, and let `M'` be the thickened
surface `F × [0, 1]` with a dent under the disc: the complement of the open disc times
`[0, 3/4)`.  The cocore over a point `w` of the open disc is the vertical segment
`{D w} × [3/4, 1]`, from the ceiling of the dent to the top face.

Every relative framed link of `M'` whose framed points lie below the height `3/4` is joined, by
one isotopy of bands in `M'`, to a relative framed link that misses the cocores over finitely
many given points: to a relative framed link of the region `M'` minus these cocores.

The link lies strictly above the ceiling of the dent over every smaller closed disc, so a
horizontal translation of the disc, cut off near the ceiling and near the boundary circle, maps
`M'` onto itself and fixes the framed points.  The centre lines of the bands project to finitely
many curves of the plane, so for a generic small vector the translated centre lines miss the
cocores; the translated bands miss them once they are narrow enough.

## Main results

* `Skein.Dent.exists_height_gap`: a relative framed link of the dented thickened surface stays
  above the ceiling of the dent over a smaller disc.
* `Skein.Dent.exists_cutoff`: the cut-off function of the translation.
* `Skein.Dent.exists_shift_vector`: general position of the centre lines.
* `Skein.Dent.isRelLinkParam_planeLift_shift`, `Skein.Dent.relBandIsotopic_planeLift_shift`: a
  cut-off translation carries relative framed links to relative framed links, through an isotopy
  of bands.
* `Skein.exists_relBandIsotopic_dent_disjoint_cocores`: pushing a relative framed link off
  finitely many cocores.
* `Skein.exists_relBandIsotopic_dent_disjoint_cocore`: the case of one cocore.
-/

open Set Function
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]

/-- The centre line of a closed band of a parametrised relative framed link is a smooth
curve. -/
theorem IsRelLinkParam.contMDiff_bandCore [T2Space W] [IsManifold I ∞ W] {N : Set W} {k n m : ℕ}
    {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => b i (s, 0) :=
  (h.1.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))

/-- A rectangle of a parametrised relative framed link is smooth at the interior points of its
parameter rectangle. -/
theorem IsRelLinkParam.contMDiffAt_arc [T2Space W] [IsManifold I ∞ W] {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a j) (s, t) :=
  (h.2.2.1 j (s, t) ⟨⟨hs.1.le, hs.2.le⟩, ht.1.le, ht.2.le⟩).contMDiffAt
    (prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) (Icc_mem_nhds ht.1 ht.2))

/-- The centre line of a rectangle of a parametrised relative framed link is smooth at the
parameters of the open interval `(0, 1)`. -/
theorem IsRelLinkParam.contMDiffAt_arcCore [T2Space W] [IsManifold I ∞ W] {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ContMDiffAt 𝓘(ℝ, ℝ) I ∞ (fun s : ℝ => a j (s, 0)) s :=
  (h.contMDiffAt_arc j hs (t := 0) ⟨by norm_num, by norm_num⟩).comp s
    (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) s)

/-- The centre line of a rectangle of a parametrised relative framed link is continuous on the
closed interval `[0, 1]`. -/
theorem IsRelLinkParam.continuousOn_arcCore [T2Space W] [IsManifold I ∞ W] {N : Set W}
    {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (j : Fin m) :
    ContinuousOn (fun s : ℝ => a j (s, 0)) (Icc (0 : ℝ) 1) :=
  (h.2.2.1 j).continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    fun s hs => ⟨hs, by norm_num, by norm_num⟩

namespace Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- The plane coordinate of a map into the thickened surface is smooth at a point at which the
map is smooth and lies over the image of `D`. -/
theorem contDiffAt_invFun_fst (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {γ : P → F × unitInterval} {s : P} (hγ : ContMDiffAt 𝓘(ℝ, P) (J.prod (𝓡∂ 1)) ∞ γ s)
    (hs : (γ s).1 ∈ range D) : ContDiffAt ℝ ∞ (fun s => invFun D (γ s).1) s := by
  have h1 : ContMDiffAt 𝓘(ℝ, P) J ∞ (fun s => (γ s).1) s := contMDiffAt_fst.comp s hγ
  have h2 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (invFun D) (γ s).1 :=
    (contMDiffOn_invFun hJ hD _ hs).contMDiffAt
      ((isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range.mem_nhds hs)
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp s h1)

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- A lifted map which does not move the points of the plane up to the height `c` fixes the
points of the thickened surface up to that height. -/
theorem planeLift_of_le (hD : Injective D)
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hG : ∀ z t, t ≤ c → G (z, t) = z) {x : F × unitInterval} (hx : (x.2 : ℝ) ≤ c) :
    planeLift D G x = x := by
  by_cases hr : x.1 ∈ range D
  · obtain ⟨z, hz⟩ := hr
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    exact planeLift_eq_self hD (hG z t hx)
  · exact planeLift_of_notMem _ hr

omit [TopologicalSpace F] [ChartedSpace H' F] in
/-- A lifted map which does not move the points of the plane up to the height `3/4` carries the
dented thickened surface onto itself. -/
theorem planeLift_mem_dent_iff (hD : Injective D)
    {G : EuclideanSpace ℝ (Fin 2) × ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : ∀ z t, t ≤ 3 / 4 → G (z, t) = z) (x : F × unitInterval) :
    planeLift D G x ∈ (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} ↔
      x ∈ (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
        (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} := by
  by_cases hx : (x.2 : ℝ) ≤ 3 / 4
  · rw [planeLift_of_le hD hG hx]
  · have h1 : (3 / 4 : ℝ) ≤ x.2 := (not_le.1 hx).le
    exact ⟨fun _ => mem_dent_iff.2 (Or.inr h1), fun _ => mem_dent_iff.2 (Or.inr h1)⟩

/-- **A relative framed link stays above the ceiling of the dent.**  Let the framed points lie
below the height `3/4`.  Over the closed disc of a radius `r < 1` the bands of a relative framed
link of the dented thickened surface lie at heights at least `3/4 + δ`, for some `δ > 0`. -/
theorem exists_height_gap [T2Space F] [IsManifold J ∞ F] (hD : Continuous D) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) ((D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)}) ξ b a)
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {r : ℝ} (hr : r < 1) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∀ x ∈ bandSet b ∪ arcSet a,
      x.1 ∈ D '' Metric.closedBall 0 r → 3 / 4 + δ ≤ (x.2 : ℝ) := by
  set M' : Set (F × unitInterval) := (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} with hM'
  have hcomp := h.isCompact_union
  obtain ⟨hb, hbN, hsm, -, -, -, hbd, hend, -⟩ := h
  -- a point of `M'` over the smaller disc at the height `3/4` is not an interior point of `M'`
  have hnint : ∀ x : F × unitInterval, x.1 ∈ D '' Metric.closedBall 0 r → (x.2 : ℝ) ≤ 3 / 4 →
      x ∉ interior M' := by
    rintro ⟨x1, t⟩ ⟨u, hu, rfl⟩ ht hint
    have hu1 : D u ∈ D '' Metric.ball 0 1 := ⟨u, Metric.closedBall_subset_ball hr hu, rfl⟩
    have hcont : Continuous fun s : ℝ => ((D u, projIcc 0 1 zero_le_one s) : F × unitInterval) :=
      continuous_const.prodMk continuous_projIcc
    have h1 : ∀ᶠ s in 𝓝 (t : ℝ), ((D u, projIcc 0 1 zero_le_one s) : F × unitInterval) ∈ M' := by
      have h2 : ((D u, projIcc 0 1 zero_le_one (t : ℝ)) : F × unitInterval) ∈ interior M' := by
        rw [projIcc_val]
        exact hint
      exact hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.1 h2)
    have h3 : ∀ᶠ s in 𝓝 (t : ℝ), s < 1 := eventually_lt_nhds (lt_of_le_of_lt ht (by norm_num))
    have h4 : ∃ᶠ s in 𝓝 (t : ℝ), s < (t : ℝ) := by
      have : (𝓝[<] (t : ℝ)).NeBot := inferInstance
      exact (Filter.Eventually.frequently (self_mem_nhdsWithin (a := (t : ℝ)) (s := Iio (t : ℝ)))
        ).filter_mono nhdsWithin_le_nhds
    have h5 : ∀ᶠ s in 𝓝 (t : ℝ), -1 < s := eventually_gt_nhds (lt_of_lt_of_le (by norm_num) t.2.1)
    obtain ⟨s, hs, ⟨hsM, hs1⟩, hs0⟩ := (h4.and_eventually ((h1.and h3).and h5)).exists
    rw [hM', mem_dent_iff] at hsM
    rcases hsM with hsM | hsM
    · exact hsM hu1
    · have h6 : ((projIcc 0 1 zero_le_one s : unitInterval) : ℝ) ≤ max 0 s := by
        simp only [projIcc]
        exact max_le_max le_rfl (min_le_right _ _)
      have h7 : max 0 s < 3 / 4 := max_lt (by norm_num) (lt_of_lt_of_le hs ht)
      have h8 : (3 / 4 : ℝ) ≤ (projIcc 0 1 zero_le_one s : unitInterval) := hsM
      linarith
  -- the points of the link over the smaller disc lie above the height `3/4`
  have hkey : ∀ x ∈ bandSet b ∪ arcSet a, x.1 ∈ D '' Metric.closedBall 0 r →
      3 / 4 < (x.2 : ℝ) := by
    intro x hx hxr
    by_contra hlt
    have hle : (x.2 : ℝ) ≤ 3 / 4 := not_lt.1 hlt
    have hni := hnint x hxr hle
    rcases hx with ⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩
    · exact hni (hbN i s t ht)
    · have hp : ((s, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := ⟨⟨hs0, hs1⟩, abs_le.1 ht⟩
      have hmem : a j (s, t) ∈ M' := (hbd j _ hp).1
      have hfr : a j (s, t) ∈ regionBoundary (J.prod (𝓡∂ 1)) M' :=
        Or.inl ⟨subset_closure hmem, hni⟩
      have hge : (3 / 4 : ℝ) ≤ (a j (s, t)).2 := by
        rcases mem_dent_iff.1 hmem with h1 | h1
        · obtain ⟨u, hu, hu'⟩ := hxr
          exact absurd ⟨u, Metric.closedBall_subset_ball hr hu, hu'⟩ h1
        · exact h1
      obtain ⟨i, i', hii⟩ := hend j
      rcases ((hbd j _ hp).2.1 hfr : s = 0 ∨ s = 1) with rfl | rfl
      · rw [(hii t (abs_le.1 ht)).1] at hge
        linarith [hc i (-t) ⟨by linarith [(abs_le.1 ht).2], by linarith [(abs_le.1 ht).1]⟩]
      · rw [(hii t (abs_le.1 ht)).2] at hge
        linarith [hc i' t (abs_le.1 ht)]
  -- compactness
  set P : Set (F × unitInterval) :=
    (bandSet b ∪ arcSet a) ∩ Prod.fst ⁻¹' (D '' Metric.closedBall 0 r) with hP
  have hPc : IsCompact P :=
    hcomp.inter_right (((isCompact_closedBall 0 r).image hD).isClosed.preimage continuous_fst)
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · refine ⟨1 / 8, by norm_num, le_rfl, fun x hx hxr => ?_⟩
    have : x ∈ P := ⟨hx, hxr⟩
    rw [hPe] at this
    exact absurd this (notMem_empty x)
  · obtain ⟨x₀, hx₀, hmin⟩ := hPc.exists_isMinOn hPne
      (continuous_subtype_val.comp continuous_snd :
        Continuous fun x : F × unitInterval => (x.2 : ℝ)).continuousOn
    have h0 : 3 / 4 < (x₀.2 : ℝ) := hkey x₀ hx₀.1 hx₀.2
    refine ⟨min ((x₀.2 : ℝ) - 3 / 4) (1 / 8), lt_min (by linarith) (by norm_num),
      min_le_right _ _, fun x hx hxr => ?_⟩
    have h1 : (x₀.2 : ℝ) ≤ x.2 := hmin ⟨hx, hxr⟩
    linarith [min_le_left ((x₀.2 : ℝ) - 3 / 4) (1 / 8)]

/-- **The cut-off of the translation.**  For radii `0 < r₁ < r₂` and a margin `0 < δ ≤ 1/8`
there is a smooth Lipschitz function `β` of a point of the plane and a height, with values in
`[0, 1]`, equal to `1` over the closed disc of radius `r₁` at the heights from `3/4 + δ` to `1`,
and vanishing up to the height `3/4 + δ/2` and outside the closed disc of radius `r₂`, with
compact support. -/
theorem exists_cutoff {r₁ r₂ δ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ < r₂) (hδ : 0 < δ)
    (hδ' : δ ≤ 1 / 8) :
    ∃ (β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ) (C : ℝ≥0), ContDiff ℝ ∞ β ∧ LipschitzWith C β ∧
      (∀ p, 0 ≤ β p) ∧ (∀ p, β p ≤ 1) ∧
      (∀ z t, ‖z‖ ≤ r₁ → 3 / 4 + δ ≤ t → t ≤ 1 → β (z, t) = 1) ∧
      (∀ z t, t ≤ 3 / 4 + δ / 2 → β (z, t) = 0) ∧
      (∀ z t, z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ → β (z, t) = 0) ∧
      HasCompactSupport β := by
  let lam : ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := ⟨r₁, r₂, hr₁, hr⟩
  let mu : ContDiffBump (1 : ℝ) := ⟨1 / 4 - δ, 1 / 4 - δ / 2, by linarith, by linarith⟩
  set β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p => lam p.1 * mu p.2 with hβ
  have hsm : ContDiff ℝ ∞ β :=
    (lam.contDiff.comp contDiff_fst).mul (mu.contDiff.comp contDiff_snd)
  have hlam0 : ∀ z, z ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂ → lam z = 0 :=
    fun z hz => lam.zero_of_le_dist (not_le.1 fun h => hz (Metric.mem_closedBall.2 h)).le
  have hmu0 : ∀ t : ℝ, 1 / 4 - δ / 2 ≤ dist t 1 → mu t = 0 := fun t ht => mu.zero_of_le_dist ht
  have hcs : HasCompactSupport β := by
    refine HasCompactSupport.intro
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂).prod
        (isCompact_closedBall (1 : ℝ) (1 / 4))) fun p hp => ?_
    by_cases h1 : p.1 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r₂
    · have h2 : p.2 ∉ Metric.closedBall (1 : ℝ) (1 / 4) := fun h2 => hp ⟨h1, h2⟩
      have h3 : mu p.2 = 0 := hmu0 _ (by
        have := not_le.1 fun h => h2 (Metric.mem_closedBall.2 h)
        linarith)
      simp only [hβ, h3, mul_zero]
    · simp only [hβ, hlam0 _ h1, zero_mul]
  obtain ⟨C, hC⟩ := hsm.lipschitzWith_of_hasCompactSupport hcs (by simp)
  refine ⟨β, C, hsm, hC, fun p => mul_nonneg lam.nonneg mu.nonneg,
    fun p => mul_le_one₀ lam.le_one mu.nonneg mu.le_one, fun z t hz ht ht' => ?_,
    fun z t ht => ?_, fun z t hz => ?_, hcs⟩
  · have h1 : lam z = 1 := lam.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hz)
    have h2 : mu t = 1 := by
      refine mu.one_of_mem_closedBall (?_ : t ∈ Metric.closedBall (1 : ℝ) (1 / 4 - δ))
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      exact ⟨by linarith, by linarith⟩
    simp only [hβ, h1, h2, mul_one]
  · have h1 : mu t = 0 := hmu0 t (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith)
    simp only [hβ, h1, mul_zero]
  · simp only [hβ, hlam0 z hz, zero_mul]

/-- **General position of the centre lines.**  For a parametrisation of a relative framed link of
a region of the thickened surface and a finite set `Z` of points of the plane there are
arbitrarily small vectors `v` such that no centre line of a band, translated by `v` in the plane
coordinate, passes over a point of `Z`: the vector `v` is not of the form `w - z` with `w` in `Z`
and `D z` under a point of a centre line. -/
theorem exists_shift_vector [T2Space F] [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {N : Set (F × unitInterval)} {k n m : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) N ξ b a) {Z : Set (EuclideanSpace ℝ (Fin 2))}
    (hZ : Z.Finite) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ < ε ∧
      (∀ w ∈ Z, ∀ i s, (b i (s, 0)).1 ∈ range D → v ≠ w - invFun D (b i (s, 0)).1) ∧
      ∀ w ∈ Z, ∀ j, ∀ s ∈ Ioo (0 : ℝ) 1, (a j (s, 0)).1 ∈ range D →
        v ≠ w - invFun D (a j (s, 0)).1 := by
  have hopenD : IsOpen (range D) := (isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)
  have : Countable ↥Z := hZ.countable.to_subtype
  set f : ↥Z × (Fin n ⊕ Fin m) → ℝ → EuclideanSpace ℝ (Fin 2) := fun κ s =>
    Sum.elim (fun i => (κ.1 : EuclideanSpace ℝ (Fin 2)) - invFun D (b i (s, 0)).1)
      (fun j => (κ.1 : EuclideanSpace ℝ (Fin 2)) - invFun D (a j (s, 0)).1) κ.2 with hf
  set Dom : ↥Z × (Fin n ⊕ Fin m) → Set ℝ := fun κ =>
    Sum.elim (fun i => {s : ℝ | (b i (s, 0)).1 ∈ range D})
      (fun j => Ioo (0 : ℝ) 1 ∩ {s : ℝ | (a j (s, 0)).1 ∈ range D}) κ.2 with hDom
  have hopen : ∀ κ, IsOpen (Dom κ) := by
    rintro ⟨w, i | j⟩
    · exact hopenD.preimage (continuous_fst.comp ((h.1.1 i).continuous.comp hline.continuous))
    · refine isOpen_iff_mem_nhds.2 fun s hs => ?_
      have h1 : ContinuousAt (fun s => (a j (s, 0)).1) s :=
        continuous_fst.continuousAt.comp (h.contMDiffAt_arcCore j hs.1).continuousAt
      exact Filter.inter_mem (Ioo_mem_nhds hs.1.1 hs.1.2) (h1.preimage_mem_nhds
        (hopenD.mem_nhds hs.2))
  have hsm : ∀ κ, ContDiffOn ℝ 1 (f κ) (Dom κ) := by
    rintro ⟨w, i | j⟩ s hs
    · exact ((contDiffAt_const.sub (contDiffAt_invFun_fst hJ hD (h.contMDiff_bandCore i s)
        hs)).of_le (by simp)).contDiffWithinAt
    · exact ((contDiffAt_const.sub (contDiffAt_invFun_fst hJ hD (h.contMDiffAt_arcCore j hs.1)
        hs.2)).of_le (by simp)).contDiffWithinAt
  have hdense := dense_compl_iUnion_image_of_contDiffOn hopen hsm
    (by rw [finrank_euclideanSpace_fin, Module.finrank_self]; norm_num)
  obtain ⟨v, hv, hvε⟩ := hdense.exists_mem_open Metric.isOpen_ball
    (⟨0, Metric.mem_ball_self hε⟩ : (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) ε).Nonempty)
  refine ⟨v, mem_ball_zero_iff.1 hvε, fun w hw i s hs hvw => hv ?_, fun w hw j s hs hs' hvw =>
    hv ?_⟩
  · exact mem_iUnion.2 ⟨(⟨w, hw⟩, Sum.inl i), s, hs, hvw.symm⟩
  · exact mem_iUnion.2 ⟨(⟨w, hw⟩, Sum.inr j), s, ⟨hs, hs'⟩, hvw.symm⟩

/-- **A cut-off translation carries relative framed links to relative framed links.**  Let `β`
be a smooth Lipschitz function of a point of the plane and a height which vanishes for points
outside a compact set and up to the height `3/4`, and let `v` be a vector which is small against
the Lipschitz constant.  For `τ` in `[0, 1]` the lift of the translation by `τ β v` carries a
parametrisation of a relative framed link of the dented thickened surface, with framed points
below the height `3/4`, to such a parametrisation. -/
theorem isRelLinkParam_planeLift_shift [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {C : ℝ≥0}
    (hβL : LipschitzWith C β) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hβK : ∀ z t, z ∉ K → β (z, t) = 0) (hβlow : ∀ z t, t ≤ 3 / 4 → β (z, t) = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : C * ‖v‖₊ < 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    {k n m : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) :
    IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ
      (fun i p => planeLift D (shift β v τ) (b i p))
      (fun j p => planeLift D (shift β v τ) (a j p)) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      fun q : ℝ × F × unitInterval => planeLift D (shift β v q.1) q.2 :=
    contMDiff_planeLift hJ hD (G := fun q => shift β v q.1 q.2) (contDiff_shift hβ v) hK
      fun τ z t hz => shift_of_eq_zero v τ (hβK z t hz)
  have hlow : ∀ z t, t ≤ 3 / 4 → shift β v τ (z, t) = z := fun z t ht =>
    shift_of_eq_zero v τ (hβlow z t ht)
  obtain ⟨Ψ, hΨsm, hΨΦ, hΦΨ⟩ := exists_inverse_planeLift_shift hJ hD hβ hβL hK hβK hv hτ
  exact h.comp_of_inverse (hsm.comp (contMDiff_const.prodMk contMDiff_id)) hΨsm hΨΦ hΦΨ
    (fun x => planeLift_mem_dent_iff hinj hlow x)
    fun i t ht => planeLift_of_le hinj hlow (hc i t ht).le

/-- **The isotopy of a cut-off translation.**  In the situation of
`Skein.Dent.isRelLinkParam_planeLift_shift`, if the images of a relative framed link of the
dented thickened surface under the lifts of the translations by `τ β v`, `τ` in `[0, 1]`, all
miss a closed set `C₀`, then the link and its image under the lift of the translation by `β v`
are joined by an isotopy of bands in the complement of `C₀`. -/
theorem relBandIsotopic_planeLift_shift [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {β : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) {C : ℝ≥0}
    (hβL : LipschitzWith C β) {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsCompact K)
    (hβK : ∀ z t, z ∉ K → β (z, t) = 0) (hβlow : ∀ z t, t ≤ 3 / 4 → β (z, t) = 0)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : C * ‖v‖₊ < 1) {k n m : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4)
    {b : Fin n → ℝ × ℝ → F × unitInterval} {a : Fin m → ℝ × ℝ → F × unitInterval}
    (h : IsRelLinkParam (J.prod (𝓡∂ 1)) (dented D) ξ b a) {C₀ : Set (F × unitInterval)}
    (hC₀ : IsClosed C₀) (hd : ∀ τ ∈ Icc (0 : ℝ) 1,
      Disjoint (planeLift D (shift β v τ) '' (bandSet b ∪ arcSet a)) C₀) :
    Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D \ C₀) ξ (bandSet b ∪ arcSet a)
      (planeLift D (shift β v 1) '' (bandSet b ∪ arcSet a)) := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      fun q : ℝ × F × unitInterval => planeLift D (shift β v q.1) q.2 :=
    contMDiff_planeLift hJ hD (G := fun q => shift β v q.1 q.2) (contDiff_shift hβ v) hK
      fun τ z t hz => shift_of_eq_zero v τ (hβK z t hz)
  have hset : ∀ τ : ℝ, bandSet (fun i p => planeLift D (shift β v τ) (b i p)) ∪
      arcSet (fun j p => planeLift D (shift β v τ) (a j p)) =
      planeLift D (shift β v τ) '' (bandSet b ∪ arcSet a) := fun τ => by
    rw [image_union, bandSet_comp, arcSet_map]
  have h0 : planeLift D (shift β v 0) '' (bandSet b ∪ arcSet a) = bandSet b ∪ arcSet a := by
    rw [shift_zero]
    exact (image_congr fun x _ => planeLift_fst hinj x).trans (image_id _)
  have key := relBandIsotopic_diff_of_forall_disjoint hC₀
    (b := fun u i p => planeLift D (shift β v u) (b i p))
    (a := fun u j p => planeLift D (shift β v u) (a j p))
    (fun i => hsm.comp (contDiff_fst.contMDiff.prodMk ((h.1.1 i).comp contDiff_snd.contMDiff)))
    (fun j => hsm.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((h.2.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)))
    (fun u hu => isRelLinkParam_planeLift_shift hJ hD hβ hβL hK hβK hβlow hv hu hc h)
    (fun u hu => by rw [hset u]; exact hd u hu)
  rwa [hset 0, hset 1, h0] at key

end Dent

open Dent

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F] [ChartedSpace H' F]
  {D : EuclideanSpace ℝ (Fin 2) → F}

/-- **Pushing a relative framed link off the cocores of the dent.**  Let `D` be a smooth
embedding of the plane in a surface `F`, let `M'` be the dented thickened surface, `F × [0, 1]`
without the open disc times `[0, 3/4)`, and let `Z` be a finite set of points of the open unit
disc.  Every relative framed link `L` of `M'` whose framed points lie below the height `3/4` is
joined by an isotopy of bands in `M'` to a relative framed link of the region obtained from `M'`
by removing the cocores `{D w} × [3/4, 1]`, `w ∈ Z`. -/
theorem exists_relBandIsotopic_dent_disjoint_cocores [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {Z : Set (EuclideanSpace ℝ (Fin 2))} (hZ : Z.Finite) (hZ1 : Z ⊆ Metric.ball 0 1) {k : ℕ}
    {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {L : Set (F × unitInterval)}
    (hL : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ L) :
    ∃ L', Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D) ξ L L' ∧
      Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ ⋃ w ∈ Z, cocore D w) ξ L' := by
  have hset : (⋃ w ∈ Z, cocore D w) =
      {x : F × unitInterval | ∃ w ∈ Z, x.1 = D w ∧ 3 / 4 ≤ (x.2 : ℝ)} := by
    ext x
    simp only [cocore, mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [hset]
  unfold dented outer at hL ⊢
  set M' : Set (F × unitInterval) := (D '' Metric.ball 0 1)ᶜ ×ˢ (univ : Set unitInterval) ∪
      (D '' Metric.closedBall 0 1) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)} with hM'
  obtain ⟨n, m, b, a, hpar, rfl⟩ := hL
  have hinj : Injective D := hD.isEmbedding.injective
  have hDc : Continuous D := hD.isImmersion.contMDiff.continuous
  -- the radii
  obtain ⟨r₀, hr₀, hr₀1, hZr⟩ : ∃ r₀ : ℝ, 0 ≤ r₀ ∧ r₀ < 1 ∧ ∀ w ∈ Z, ‖w‖ ≤ r₀ := by
    rcases Z.eq_empty_or_nonempty with hZe | hZne
    · exact ⟨0, le_rfl, one_pos, fun w hw => by rw [hZe] at hw; exact absurd hw (notMem_empty w)⟩
    · obtain ⟨w₀, hw₀, hmax⟩ := Set.exists_max_image Z (fun w => ‖w‖) hZ hZne
      exact ⟨‖w₀‖, norm_nonneg _, mem_ball_zero_iff.1 (hZ1 hw₀), hmax⟩
  set r₁ : ℝ := (2 * r₀ + 1) / 3 with hr₁
  set r₂ : ℝ := (r₀ + 2) / 3 with hr₂
  have hr₁0 : 0 < r₁ := by rw [hr₁]; linarith
  have hr₁₂ : r₁ < r₂ := by rw [hr₁, hr₂]; linarith
  have hr₂1 : r₂ < 1 := by rw [hr₂]; linarith
  have hr₀₁ : 0 < r₁ - r₀ := by rw [hr₁]; linarith
  obtain ⟨δ, hδ0, hδ8, hδ⟩ := exists_height_gap hDc hpar hc hr₂1
  obtain ⟨β, C, hβsm, hβL, hβ0, hβ1, hβone, hβlow, hβK, -⟩ := exists_cutoff hr₁0 hr₁₂ hδ0 hδ8
  -- the vector of the translation
  obtain ⟨v, hvε, hvb, hva⟩ := exists_shift_vector hJ hD hpar hZ
    (ε := min (r₁ - r₀) (1 / ((C : ℝ) + 1))) (lt_min hr₀₁ (by positivity))
  have hv1 : ‖v‖ ≤ r₁ - r₀ := (hvε.trans_le (min_le_left _ _)).le
  have hvC : C * ‖v‖₊ < 1 := by
    rw [← NNReal.coe_lt_coe]
    push_cast
    have h1 : ‖v‖ ≤ 1 / ((C : ℝ) + 1) := (hvε.trans_le (min_le_right _ _)).le
    calc (C : ℝ) * ‖v‖ ≤ C * (1 / ((C : ℝ) + 1)) := by gcongr
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
  -- the translations
  set Φ : ℝ → F × unitInterval → F × unitInterval := fun τ => planeLift D (shift β v τ) with hΦ
  have hΦsm : ContMDiff (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) (J.prod (𝓡∂ 1)) ∞
      fun q : ℝ × F × unitInterval => Φ q.1 q.2 :=
    contMDiff_planeLift hJ hD (G := fun q => shift β v q.1 q.2) (contDiff_shift hβsm v)
      (isCompact_closedBall 0 r₂) fun τ z t hz => shift_of_eq_zero v τ (hβK z t hz)
  have hΦstage : ∀ τ, ContMDiff (J.prod (𝓡∂ 1)) (J.prod (𝓡∂ 1)) ∞ (Φ τ) := fun τ =>
    hΦsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hΦ0 : ∀ x, Φ 0 x = x := fun x => by
    simp only [hΦ]
    rw [shift_zero]
    exact planeLift_fst hinj x
  -- the cocores
  set CZ : Set (F × unitInterval) := {x | ∃ w ∈ Z, x.1 = D w ∧ 3 / 4 ≤ (x.2 : ℝ)} with hCZ
  have hCZclosed : IsClosed CZ := by
    have h1 : CZ = Prod.fst ⁻¹' (D '' Z) ∩ {x : F × unitInterval | (3 / 4 : ℝ) ≤ x.2} := by
      ext x
      constructor
      · rintro ⟨w, hw, h1, h2⟩
        exact ⟨⟨w, hw, h1.symm⟩, h2⟩
      · rintro ⟨⟨w, hw, h1⟩, h2⟩
        exact ⟨w, hw, h1.symm, h2⟩
    rw [h1]
    exact ((hZ.image D).isClosed.preimage continuous_fst).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
  -- a point of the link which the translation sends into a cocore
  have hkey : ∀ x ∈ bandSet b ∪ arcSet a, Φ 1 x ∈ CZ →
      ∃ w ∈ Z, x.1 ∈ range D ∧ v = w - invFun D x.1 ∧ 3 / 4 ≤ (x.2 : ℝ) := by
    rintro x hx ⟨w, hw, h1, h2⟩
    have hxr : x.1 ∈ range D := by
      by_contra hxr
      simp only [hΦ] at h1
      rw [planeLift_of_notMem _ hxr] at h1
      exact hxr ⟨w, h1.symm⟩
    obtain ⟨z, hz⟩ := hxr
    obtain ⟨x1, t⟩ := x
    obtain rfl : D z = x1 := hz
    have h3 : shift β v 1 (z, (t : ℝ)) = w := by
      simp only [hΦ] at h1
      rw [planeLift_apply hinj] at h1
      exact hinj h1
    have h2' : (3 / 4 : ℝ) ≤ t := h2
    have h4 : ‖z - w‖ ≤ ‖v‖ := by
      have h5 : z - w = -(β (z, (t : ℝ)) • v) := by
        rw [← h3]
        simp [shift]
      rw [h5, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hβ0 _)]
      exact mul_le_of_le_one_left (norm_nonneg v) (hβ1 _)
    have h5 : ‖z‖ ≤ r₁ := by
      have h6 := norm_le_norm_add_norm_sub' z w
      linarith [hZr w hw]
    have h6 : 3 / 4 + δ ≤ (t : ℝ) :=
      hδ _ hx ⟨z, mem_closedBall_zero_iff.2 (h5.trans hr₁₂.le), rfl⟩
    have h7 : β (z, (t : ℝ)) = 1 := hβone z t h5 h6 t.2.2
    refine ⟨w, hw, mem_range_self z, ?_, h2'⟩
    rw [leftInverse_invFun hinj z, ← h3]
    simp [shift, h7]
  -- the centre lines and the ends miss the preimage of the cocores
  set C' : Set (F × unitInterval) := Φ 1 ⁻¹' CZ with hC'
  have hC'closed : IsClosed C' := hCZclosed.preimage (hΦstage 1).continuous
  have hendlow : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      ((a j (0, t)).2 : ℝ) < 3 / 4 ∧ ((a j (1, t)).2 : ℝ) < 3 / 4 := by
    intro j t ht
    obtain ⟨i, i', hii⟩ := hpar.2.2.2.2.2.2.2.1 j
    rw [(hii t ht).1, (hii t ht).2]
    exact ⟨hc i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, hc i' t ht⟩
  have hcore : ∀ i s, b i (s, 0) ∉ C' := fun i s hx => by
    obtain ⟨w, hw, hr, hv, -⟩ := hkey _ (Or.inl ⟨i, s, 0, by simp, rfl⟩) hx
    exact hvb w hw i s hr hv
  have harc : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, a j (s, 0) ∉ C' := fun j s hs hx => by
    obtain ⟨w, hw, hr, hv, hh⟩ :=
      hkey _ (Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩) hx
    have h00 := hendlow j 0 ⟨by norm_num, by norm_num⟩
    rcases eq_or_lt_of_le hs.1 with h0 | h0
    · rw [← h0] at hh
      linarith [h00.1]
    rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1] at hh
      linarith [h00.2]
    exact hva w hw j s ⟨h0, h1⟩ hr hv
  have hends : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1, a j (0, t) ∉ C' ∧ a j (1, t) ∉ C' := by
    intro j t ht
    constructor
    · rintro ⟨w, -, -, h2⟩
      have h3 : (3 / 4 : ℝ) ≤ (a j (0, t)).2 := h2
      linarith [(hendlow j t ht).1]
    · rintro ⟨w, -, -, h2⟩
      have h3 : (3 / 4 : ℝ) ≤ (a j (1, t)).2 := h2
      linarith [(hendlow j t ht).2]
  have hcores : Disjoint (relCoreSet b a) C' := by
    rw [Set.disjoint_left]
    rintro x (⟨i, s, rfl⟩ | ⟨j, s, hs0, hs1, rfl⟩)
    · exact hcore i s
    · exact harc j s ⟨hs0, hs1⟩
  obtain ⟨c, w, ⟨hc0, hc1, hwsm, hw0, hw1, hwe0, hwe1⟩, hdisj0⟩ :=
    exists_isTaper_forall_disjoint (b := fun _ => b) (a := fun _ => a)
      (fun i => (hpar.1.1 i).continuous.comp continuous_snd)
      (fun j => (hpar.2.2.1 j).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2)
      (isCompact_singleton (x := (0 : ℝ))) (fun _ _ i s t => hpar.1.2.1 i s t) hC'closed
      (fun _ _ => hends) fun _ _ => hcores
  have hdisj : Disjoint (bandSet (thinBand c b) ∪ arcSet (KRel.narrowArc (fun _ => w) a)) C' :=
    hdisj0 0 rfl
  -- the isotopy: translate while narrowing
  set φ : ℝ → ℝ := Real.smoothTransition with hφ
  have hφsm : ContDiff ℝ ∞ φ := Real.smoothTransition.contDiff
  have hφ0 : ∀ u, 0 ≤ φ u := Real.smoothTransition.nonneg
  have hφ1 : ∀ u, φ u ≤ 1 := Real.smoothTransition.le_one
  have hconv : ∀ (u x : ℝ), 0 < x → x ≤ 1 →
      0 < (1 - φ u) + φ u * x ∧ (1 - φ u) + φ u * x ≤ 1 := by
    intro u x hx0 hx1
    constructor
    · rcases (hφ0 u).eq_or_lt with h0 | h0
      · rw [← h0]
        norm_num
      · have := mul_pos h0 hx0
        linarith [hφ1 u]
    · have := mul_le_mul_of_nonneg_left hx1 (hφ0 u)
      linarith
  have hnarrow : ∀ u, IsRelLinkParam (J.prod (𝓡∂ 1)) M' ξ (thinBand ((1 - φ u) + φ u * c) b)
      (KRel.narrowArc (fun _ s => (1 - φ u) + φ u * w s) a) := fun u =>
    hpar.narrow (hconv u c hc0 hc1).1 (hconv u c hc0 hc1).2
      (fun _ => contDiff_const.add (contDiff_const.mul hwsm))
      (fun _ s hs => (hconv u _ (hw0 s hs) (hw1 s hs)).1)
      (fun _ s hs => (hconv u _ (hw0 s hs) (hw1 s hs)).2)
      (fun _ => by rw [hwe0, hwe1]; constructor <;> ring)
  have hstage : ∀ u, IsRelLinkParam (J.prod (𝓡∂ 1)) M' ξ
      (fun i p => Φ (φ u) (thinBand ((1 - φ u) + φ u * c) b i p))
      (fun j p => Φ (φ u) (KRel.narrowArc (fun _ s => (1 - φ u) + φ u * w s) a j p)) := fun u =>
    isRelLinkParam_planeLift_shift hJ hD hβsm hβL (isCompact_closedBall 0 r₂)
      (fun z t hz => hβK z t hz) (fun z t ht => hβlow z t (by linarith)) hvC ⟨hφ0 u, hφ1 u⟩ hc
      (hnarrow u)
  have h0 : φ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have h1 : φ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hone : IsRelLinkParam (J.prod (𝓡∂ 1)) M' ξ (fun i p => Φ 1 (thinBand c b i p))
      (fun j p => Φ 1 (KRel.narrowArc (fun _ => w) a j p)) := by
    have h2 := hstage 1
    simp only [h1, sub_self, one_mul, zero_add] at h2
    exact h2
  refine ⟨bandSet (fun i p => Φ 1 (thinBand c b i p)) ∪
    arcSet (fun j p => Φ 1 (KRel.narrowArc (fun _ => w) a j p)),
    ⟨n, m, fun u i p => Φ (φ u) (thinBand ((1 - φ u) + φ u * c) b i p),
      fun u j p => Φ (φ u) (KRel.narrowArc (fun _ s => (1 - φ u) + φ u * w s) a j p),
      fun i => ?_, fun j => ?_, fun u _ => hstage u, ?_, ?_⟩,
    n, m, _, _, (isRelLinkParam_diff_iff hCZclosed).2 ⟨hone, ?_⟩, rfl⟩
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.2.1, ((1 - φ q.1) + φ q.1 * c) * q.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk (((contDiff_const.sub (hφsm.comp contDiff_fst)).add
        ((hφsm.comp contDiff_fst).mul contDiff_const)).mul contDiff_snd.snd)
    have h3 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) ∞
        fun q : ℝ × ℝ × ℝ => (φ q.1, b i (q.2.1, ((1 - φ q.1) + φ q.1 * c) * q.2.2)) :=
      (hφsm.comp contDiff_fst).contMDiff.prodMk ((hpar.1.1 i).comp h2.contMDiff)
    have h4 : (fun q : ℝ × ℝ × ℝ => Φ (φ q.1) (thinBand ((1 - φ q.1) + φ q.1 * c) b i q.2)) =
        fun q : ℝ × ℝ × ℝ => Φ (φ q.1) (b i (q.2.1, ((1 - φ q.1) + φ q.1 * c) * q.2.2)) := by
      funext q
      simp [thinBand, widthAffine]
    rw [h4]
    exact hΦsm.comp h3
  · have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        ((q.2.1, ((1 - φ q.1) + φ q.1 * w q.2.1) * q.2.2) : ℝ × ℝ) :=
      contDiff_snd.fst.prodMk (((contDiff_const.sub (hφsm.comp contDiff_fst)).add
        ((hφsm.comp contDiff_fst).mul (hwsm.comp contDiff_snd.fst))).mul contDiff_snd.snd)
    have h3 : MapsTo (fun q : ℝ × ℝ × ℝ =>
        ((q.2.1, ((1 - φ q.1) + φ q.1 * w q.2.1) * q.2.2) : ℝ × ℝ))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
      rintro ⟨u, s, t⟩ ⟨-, hs, ht⟩
      obtain ⟨h5, h6⟩ := hconv u (w s) (hw0 s hs) (hw1 s hs)
      refine ⟨hs, abs_le.1 ?_⟩
      rw [abs_mul, abs_of_pos h5]
      exact (mul_le_of_le_one_right h5.le (abs_le.2 ht)).trans h6
    have h4 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (J.prod (𝓡∂ 1))) ∞
        (fun q : ℝ × ℝ × ℝ => (φ q.1, a j (q.2.1, ((1 - φ q.1) + φ q.1 * w q.2.1) * q.2.2)))
        (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
      (hφsm.comp contDiff_fst).contMDiff.contMDiffOn.prodMk
        ((hpar.2.2.1 j).comp h2.contMDiff.contMDiffOn h3)
    exact hΦsm.comp_contMDiffOn h4
  · have hB : (fun i p => Φ (φ 0) (thinBand ((1 - φ 0) + φ 0 * c) b i p)) = b := by
      funext i p
      rw [h0, hΦ0]
      simp [thinBand_one]
    have hA : (fun j p => Φ (φ 0) (KRel.narrowArc (fun _ s => (1 - φ 0) + φ 0 * w s) a j p)) =
        a := by
      funext j p
      rw [h0, hΦ0]
      simp [KRel.narrowArc]
    beta_reduce
    rw [hB, hA]
  · simp only [h1, sub_self, one_mul, zero_add]
  · rw [Set.disjoint_left]
    rintro x (⟨i, s, t, ht, rfl⟩ | ⟨j, s, t, hs0, hs1, ht, rfl⟩) hx
    · exact Set.disjoint_left.1 hdisj (Or.inl ⟨i, s, t, ht, rfl⟩) hx
    · exact Set.disjoint_left.1 hdisj (Or.inr ⟨j, s, t, hs0, hs1, ht, rfl⟩) hx

/-- **Pushing a relative framed link off one cocore of the dent.**  Every relative framed link
`L` of the dented thickened surface whose framed points lie below the height `3/4` is joined by
an isotopy of bands in the dented thickened surface to a relative framed link of its region
without the cocore `{D w} × [3/4, 1]`, for every point `w` of the open unit disc. -/
theorem exists_relBandIsotopic_dent_disjoint_cocore [T2Space F] [IsManifold J ∞ F]
    (hJ : Module.finrank ℝ E' = 2)
    (hD : Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {k : ℕ} {ξ : Fin k → ℝ → F × unitInterval}
    (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ((ξ i t).2 : ℝ) < 3 / 4) {L : Set (F × unitInterval)}
    (hL : Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D) ξ L) :
    ∃ L', Directed.RelBandIsotopic (J.prod (𝓡∂ 1)) (dented D) ξ L L' ∧
      Directed.IsRelLink (J.prod (𝓡∂ 1)) (dented D \ cocore D w) ξ L' := by
  obtain ⟨L', h1, h2⟩ := exists_relBandIsotopic_dent_disjoint_cocores hJ hD
    (finite_singleton w) (singleton_subset_iff.2 hw) hc hL
  rw [biUnion_singleton] at h2
  exact ⟨L', h1, h2⟩

end Skein
