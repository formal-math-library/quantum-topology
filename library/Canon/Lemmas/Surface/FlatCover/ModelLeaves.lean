/-
A stretch map of a flat model forbids saddle connections and closed leaves.
-/
import Canon.Lemmas.Surface.FlatCover.ModelStar
import Canon.Lemmas.Surface.FlatCover.Segments

/-!
# Saddle connections and closed leaves

Only finitely many horizontal prongs start at the special points, and each of them determines the
length of the saddle connection along it, so there are finitely many lengths; a map which
stretches horizontal lengths by `c > 1` multiplies them by `c`, so there are none.  Its inverse
shrinks the periods of closed horizontal leaves below the size of the embedded squares, so there
are none either.

* `Surface.FlatModel.eventuallyEq_quarter`: a segment which tends to special points is a prong.
* `Surface.FlatModel.noSaddle`, `Surface.FlatModel.noClosedLeaf`.
-/

open Complex Filter Topology Set
open scoped Real

namespace Surface.FlatModel

variable {S : Type*} [TopologicalSpace S] {M : FlatModel S} {g g' : ℝ → S} {A : Set ℝ}

/-- A quarter on the real axis. -/
theorem quarter_ofReal (q : M.Special) (k : ℤ) {t : ℝ} (ht : 0 < t) :
    M.quarter q k t = M.star q t (k * (π / 2)) := by
  rw [quarter, norm_real, Real.norm_of_nonneg ht.le, arg_ofReal_of_nonneg ht.le, add_zero]

/-- A value of a natural map is regular. -/
theorem point_ne_of_natural (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A)) {t : ℝ}
    (ht : t ∈ A) (q : M.Special) : M.point q ≠ some (g t) := by
  obtain ⟨e, he, -, -, hs, -⟩ := hg _ (mem_image_of_mem _ ht)
  exact fun h => M.notMem_source q _ h e he (by simpa using hs)

/-- A segment is continuous. -/
theorem continuousOn_seg (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A)) :
    ContinuousOn g A := by
  simpa [Function.comp_def] using (IsNatural.continuousOn hg).comp continuous_ofReal.continuousOn
    (mapsTo_image ofReal A)

/-- A segment composed with a sign and a translation. -/
theorem natural_comp_affine (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A)) (σ : ℤˣ)
    (d : ℝ) {B : Set ℝ} (hm : MapsTo (fun t => ((σ : ℤ) : ℝ) * t + d) B A) :
    IsNatural M.charts (fun z => g (((σ : ℤ) : ℝ) * z.re + d)) (ofReal '' B) := by
  have h := hg.comp_affine σ (d : ℂ) (U := ofReal '' B) ?_
  · convert h using 1
    exact funext fun z => by simp
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨_, hm ht, by push_cast; rfl⟩

/-- Two segments which agree near a point agree on a preconnected set around it. -/
theorem eqOn_seg [T2Space S] (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A))
    (hg' : IsNatural M.charts (fun z => g' z.re) (ofReal '' A)) (hA : IsPreconnected A) {t : ℝ}
    (ht : t ∈ A) (h : g =ᶠ[𝓝[A] t] g') : EqOn g g' A := by
  have := IsNatural.eqOn_of_eventuallyEq hg M.compatible hg'
    (hA.image _ continuous_ofReal.continuousOn) (mem_image_of_mem _ ht) ?_
  · exact fun u hu => by simpa using this (mem_image_of_mem _ hu)
  rw [EventuallyEq, FlatCover.nhdsWithin_real, eventually_map]
  exact Eventually.mono h fun u hu => by simpa using hu

/-- A segment and a stretch map give a segment. -/
theorem IsStretch.seg {φ : S ≃ₜ S} {c : ℝ} (hφ : M.IsStretch φ c)
    (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' A)) :
    IsNatural M.charts (fun z => φ (g (z.re / c))) (ofReal '' ((c * ·) '' A)) := by
  convert hφ _ _ hg using 1
  rw [image_image, image_image]
  exact image_congr fun t _ => Complex.ext (by simp) (by simp)

/-- A segment which stays arbitrarily near the special points at its start runs along a prong. -/
theorem eventuallyEq_quarter [T2Space S] {a : ℝ} (ha : 0 < a)
    (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' Ioo 0 a))
    (h : ∀ r > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ q, g t ∈ M.starDisc q (min r M.radius)) :
    ∃ q k, ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = M.quarter q k t := by
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((h M.radius M.radius_pos).and (Ioo_mem_nhdsGT ha))
  replace hε : 0 < ε := hε
  obtain ⟨q, b, hb⟩ := exists_sq_reading isOpen_Ioo isPreconnected_Ioo (nonempty_Ioo.2 hε)
    (hg.mono (image_mono fun t ht => (hεsub ht).2)) fun t ht => by
      simpa [min_self] using (hεsub ht).1
  -- the constant vanishes
  have hb0 : b = 0 := by
    by_contra hne
    have hr : 0 < ‖b‖ / 3 := by positivity
    obtain ⟨t, ⟨q', y, hy, hyt⟩, htI, htb⟩ :=
      ((h _ hr).and (inter_mem (Ioo_mem_nhdsGT hε) (Ioo_mem_nhdsGT hr))).exists
    obtain ⟨-, hb'⟩ := (hb t htI).self_of_nhds
    obtain ⟨-, hsq⟩ := hb' q' y ⟨hy.1.1, hy.1.2.trans_le (min_le_right _ _)⟩ hyt
    have h1 : ‖(t : ℂ) + b‖ = y.1 := by
      have := congrArg (fun w : ℂ => ‖w‖) hsq
      simp only [norm_pow, norm_polarPoint hy.1.1] at this
      exact (sq_eq_sq₀ (norm_nonneg _) hy.1.1.le).1 this.symm
    have h2 : ‖b‖ ≤ ‖(t : ℂ) + b‖ + ‖(t : ℂ)‖ := by simpa using norm_sub_le ((t : ℂ) + b) t
    rw [norm_real, Real.norm_of_nonneg htb.1.le, h1] at h2
    linarith [hy.1.2.trans_le (min_le_left _ _), htb.2]
  subst hb0
  -- so the angle is a multiple of π
  have hangle : ∀ t ∈ Ioo 0 ε, ∀ᶠ u in 𝓝 t, ∀ y : ℝ × ℝ, y.1 ∈ Ioo 0 M.radius →
      M.star q y.1 y.2 = g u → y.1 = u ∧ ∃ m : ℤ, y.2 = m * π := by
    intro t ht
    filter_upwards [hb t ht, Ioo_mem_nhds ht.1 ht.2] with u hu hu0 y hy hyu
    obtain ⟨-, hsq⟩ := hu.2 q y hy hyu
    rw [add_zero] at hsq
    have hy1 : y.1 = u := by
      have := congrArg (fun w : ℂ => ‖w‖) hsq
      simpa [norm_pow, norm_polarPoint hy.1, norm_real, abs_of_pos hu0.1,
        sq_eq_sq₀ hy.1.le hu0.1.le] using this
    refine ⟨hy1, ?_⟩
    rw [polarPoint, hy1, mul_pow] at hsq
    have h2 : exp ((y.2 : ℂ) * I) ^ 2 = 1 :=
      mul_left_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.2 hu0.1.ne')) (hsq.trans (mul_one _).symm)
    rw [← exp_nat_mul, exp_eq_one_iff] at h2
    obtain ⟨m, hm⟩ := h2
    refine ⟨m, ?_⟩
    have := congrArg Complex.im hm
    simp only [Nat.cast_ofNat, mul_im, mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, I_re,
      I_im, intCast_re, intCast_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one] at this
    linarith
  have ht₀ : ε / 2 ∈ Ioo 0 ε := ⟨half_pos hε, half_lt_self hε⟩
  obtain ⟨y₀, hy₀, hyt₀⟩ := (hb _ ht₀).self_of_nhds.1
  obtain ⟨-, m, hm⟩ := (hangle _ ht₀).self_of_nhds y₀ hy₀.1 hyt₀
  have hy₀1 : y₀.1 = ε / 2 := ((hangle _ ht₀).self_of_nhds y₀ hy₀.1 hyt₀).1
  set H : ℝ → S := fun u => M.star q u (m * π)
  -- near a point where `g` is on that prong it stays on it
  have hopen : ∀ t ∈ Ioo 0 ε, t ∈ Ioo 0 M.radius → g t = H t → ∀ᶠ u in 𝓝 t, g u = H u := by
    intro t ht htR htg
    have hnear := image_mem_map (m := fun y : ℝ × ℝ => M.star q y.1 y.2)
      (prod_mem_nhds (Ioo_mem_nhds htR.1 htR.2)
        (Ioo_mem_nhds (sub_lt_self ((m : ℝ) * π) Real.pi_pos)
          (lt_add_of_pos_right ((m : ℝ) * π) Real.pi_pos)))
    rw [map_nhds_star htR, ← show g t = M.star q t (m * π) from htg] at hnear
    filter_upwards [hangle t ht, ((continuousOn_seg hg).continuousAt
      (Ioo_mem_nhds ht.1 (hεsub ht).2.2)).eventually hnear] with u hu ⟨y, ⟨hy1, hy2⟩, hyu⟩
    change M.star q y.1 y.2 = g u at hyu
    obtain ⟨e1, n, hn⟩ := hu y hy1 hyu
    rw [← hyu, e1, hn]
    rw [hn, mem_Ioo] at hy2
    have h3 : n = m := by
      have l1 : ((m : ℝ) - 1) < n :=
        lt_of_mul_lt_mul_right (by linarith [hy2.1]) Real.pi_pos.le
      have l2 : (n : ℝ) < (m : ℝ) + 1 :=
        lt_of_mul_lt_mul_right (by linarith [hy2.2]) Real.pi_pos.le
      have l1' : m - 1 < n := by exact_mod_cast l1
      have l2' : n < m + 1 := by exact_mod_cast l2
      omega
    rw [h3]
  refine ⟨q, 2 * m, ?_⟩
  have hεR : ∀ t ∈ Ioo 0 ε, t ∈ Ioo 0 M.radius := fun t ht => by
    obtain ⟨y, hy, hyt⟩ := (hb t ht).self_of_nhds.1
    rw [← ((hangle t ht).self_of_nhds y hy.1 hyt).1]
    exact hy.1
  have hstart : g (ε / 2) = H (ε / 2) := by
    rw [← show M.star q y₀.1 y₀.2 = g (ε / 2) from hyt₀, hy₀1, hm]
  have hall : Ioo 0 ε ⊆ {t | ∀ᶠ u in 𝓝 t, g u = H u} := by
    refine isPreconnected_Ioo.subset_left_of_subset_union isOpen_setOfPred_eventually_nhds
      (isOpen_setOfPred_eventually_nhds (p := fun u => g u ≠ H u))
      (disjoint_left.2 fun t h1 h2 => h2.self_of_nhds h1.self_of_nhds)
      (fun t ht => ?_) ⟨ε / 2, ht₀, hopen _ ht₀ (hεR _ ht₀) hstart⟩
    by_cases htg : g t = H t
    · exact Or.inl (hopen t ht (hεR t ht) htg)
    · refine Or.inr ?_
      have hH : ContinuousAt H t :=
        ((M.continuousOn_star q).comp (f := fun u : ℝ => (u, (m : ℝ) * π)) (by fun_prop)
          (s := Ioo 0 M.radius) fun u hu => ⟨hu, mem_univ _⟩).continuousAt
          (Ioo_mem_nhds (hεR t ht).1 (hεR t ht).2)
      exact ((continuousOn_seg hg).continuousAt
        (Ioo_mem_nhds ht.1 (hεsub ht).2.2)).prodMk_nhds hH
        (isClosed_diagonal.isOpen_compl.mem_nhds htg)
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  rw [(hall ht).self_of_nhds, quarter_ofReal q _ ht.1]
  change M.star q t (m * π) = _
  congr 1
  push_cast
  ring

/-- A segment along a prong tends to the singular point or leaves every compact set. -/
theorem tendsto_or_notMem_compact {f : ℝ → S} {q : M.Special} {k : ℤ}
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t = M.quarter q k t) :
    (∃ x, M.point q = some x ∧ Tendsto f (𝓝[>] 0) (𝓝 x)) ∨
      ∀ K : Set S, IsCompact K → ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∉ K := by
  have h' : ∀ᶠ t in 𝓝[>] (0 : ℝ), M.star q t (k * (π / 2)) = f t := by
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    rw [ht, quarter_ofReal q k ht0]
  cases hq : M.point q with
  | some x =>
    refine Or.inl ⟨x, rfl, ((M.tendsto_point q x hq).comp
      (tendsto_id.prodMk (tendsto_top (f := fun _ : ℝ => (k : ℝ) * (π / 2))))).congr' ?_⟩
    exact h'
  | none =>
    refine Or.inr fun K hK => ?_
    obtain ⟨s, hs, hsK⟩ := M.eventually_notMem_compact q hq K hK
    filter_upwards [h', Ioo_mem_nhdsGT hs] with t ht hts
    rw [← ht]
    exact hsK t hts _

/-- A segment which tends to a singular point or leaves every compact set comes arbitrarily near
the special points. -/
theorem eventually_mem_starDisc {a : ℝ} (ha : 0 < a)
    (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' Ioo 0 a))
    (h : (∃ q x, M.point q = some x ∧ Tendsto g (𝓝[>] 0) (𝓝 x)) ∨
      ∀ K : Set S, IsCompact K → ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∉ K) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ q, g t ∈ M.starDisc q (min r M.radius) := by
  obtain ⟨r', hr', hr'R, hr'r⟩ : ∃ r', 0 < r' ∧ r' < M.radius ∧ r' ≤ min r M.radius :=
    ⟨min r M.radius / 2, half_pos (lt_min hr M.radius_pos),
      (half_lt_self (lt_min hr M.radius_pos)).trans_le (min_le_right _ _),
      half_le_self (lt_min hr M.radius_pos).le⟩
  rcases h with ⟨q, x, hx, hlim⟩ | h
  · filter_upwards [hlim (M.mem_nhds_point q x hx r' ⟨hr', hr'R⟩), Ioo_mem_nhdsGT ha] with t ht htI
    rcases ht with ht | ⟨y, hy, hyt⟩
    · exact absurd (hx.trans (congrArg some ht.symm)) (point_ne_of_natural hg htI q)
    · exact ⟨q, y, ⟨⟨hy.1.1, hy.1.2.trans_le hr'r⟩, mem_univ _⟩, hyt⟩
  · obtain ⟨K, hK, hcov⟩ := M.exists_compact r' hr'
    filter_upwards [h K hK] with t ht
    obtain ⟨q, -, s, hs, θ, -, he⟩ := (hcov (g t)).resolve_left ht
    exact ⟨q, (s, θ), ⟨⟨hs.1, hs.2.trans_le hr'r⟩, mem_univ _⟩, he⟩

/-- A segment along a prong is no longer than a saddle connection along it. -/
theorem le_of_eventuallyEq [T2Space S] {a a' : ℝ} (ha : 0 < a)
    (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' Ioo 0 a))
    (hg' : IsNatural M.charts (fun z => g' z.re) (ofReal '' Ioo 0 a'))
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t = g' t) {q : M.Special} {k : ℤ}
    (hend : ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a - t) = M.quarter q k t) : a' ≤ a := by
  by_contra! hlt
  have hpos : a / 2 ∈ Ioo 0 a := ⟨half_pos ha, half_lt_self ha⟩
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  replace hε : 0 < ε := hε
  obtain ⟨t₀, ht₀, ht₀'⟩ : ∃ t₀ ∈ Ioo 0 a, t₀ < ε :=
    ⟨min a ε / 2, ⟨half_pos (lt_min ha hε),
      (half_lt_self (lt_min ha hε)).trans_le (min_le_left _ _)⟩,
      (half_lt_self (lt_min ha hε)).trans_le (min_le_right _ _)⟩
  have heq : EqOn g g' (Ioo 0 a) := by
    refine eqOn_seg hg (hg'.mono (image_mono (Ioo_subset_Ioo_right hlt.le))) isPreconnected_Ioo
      ht₀ ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht₀.1 ht₀')] with u hu
    exact hεsub hu
  have hsub : Tendsto (fun t : ℝ => a - t) (𝓝[>] 0) (𝓝 a) :=
    ((continuous_sub_left a).tendsto' 0 a (sub_zero a)).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t => g (a - t)) (𝓝[>] 0) (𝓝 (g' a)) := by
    refine (((continuousOn_seg hg').continuousAt (Ioo_mem_nhds ha hlt)).tendsto.comp hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ha] with t ht
    exact (heq ⟨by linarith [ht.2], by linarith [ht.1]⟩).symm
  rcases tendsto_or_notMem_compact hend with ⟨x, hx, hx'⟩ | hK
  · exact point_ne_of_natural hg' ⟨ha, hlt⟩ q (tendsto_nhds_unique hlim hx' ▸ hx)
  · have hcpt : IsCompact (g' '' Icc (a / 2) a) :=
      isCompact_Icc.image_of_continuousOn ((continuousOn_seg hg').mono fun u hu =>
        ⟨hpos.1.trans_le hu.1, hu.2.trans_lt hlt⟩)
    obtain ⟨t, ht, htI⟩ := ((hK _ hcpt).and (Ioo_mem_nhdsGT hpos.1)).exists
    have h1 := htI.1
    have h2 := htI.2
    exact ht ⟨a - t, ⟨by linarith, by linarith⟩, (heq ⟨by linarith, by linarith⟩).symm⟩

/-- **A stretch map forbids saddle connections.** -/
theorem noSaddle [T2Space S] {φ : S ≃ₜ S} {c : ℝ} (hφ : M.IsStretch φ c) (hc : 1 < c)
    (hpt : ∀ q x, M.point q = some x → ∃ q', M.point q' = some (φ x)) : M.NoSaddle := by
  let L : M.Special → ℤ → Set ℝ := fun q k => {a : ℝ | 0 < a ∧ ∃ (g : ℝ → S) (q' : M.Special)
    (k' : ℤ),
    IsNatural M.charts (fun z => g z.re) (ofReal '' Ioo 0 a) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), g t = M.quarter q k t) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), g (a - t) = M.quarter q' k' t}
  have hsub : ∀ q k, (L q k).Subsingleton := by
    rintro q k a ⟨ha, g, _, _, hg, hs, he⟩ a' ⟨ha', g', _, _, hg', hs', he'⟩
    exact le_antisymm (le_of_eventuallyEq ha' hg' hg (by
      filter_upwards [hs, hs'] with t h1 h2 using h2.trans h1.symm) he')
      (le_of_eventuallyEq ha hg hg' (by
        filter_upwards [hs, hs'] with t h1 h2 using h1.trans h2.symm) he)
  have hper : ∀ q k, ∃ j : Fin (2 * M.prongs q), L q k ⊆ L q (j : ℕ) := by
    intro q k
    have hn : (0 : ℤ) < (2 * M.prongs q : ℕ) := by
      have := M.prongs_pos q
      positivity
    have hmod : ((k % (2 * M.prongs q : ℕ)).toNat : ℤ) = k % (2 * M.prongs q : ℕ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
    refine ⟨⟨(k % (2 * M.prongs q : ℕ)).toNat,
      (Int.toNat_lt (Int.emod_nonneg _ hn.ne')).2 (Int.emod_lt_of_pos _ hn)⟩, ?_⟩
    rintro a ⟨ha, g, q', k', hg, hs, he⟩
    refine ⟨ha, g, q', k', hg, ?_, he⟩
    filter_upwards [hs, Ioo_mem_nhdsGT M.radius_pos] with t ht htI
    rw [ht, quarter_ofReal q _ htI.1, quarter_ofReal q _ htI.1,
      M.star_eq_iff q q t htI t htI]
    refine ⟨rfl, rfl, -(k / (2 * M.prongs q : ℕ)), ?_⟩
    simp only [hmod]
    have hk := congrArg (fun i : ℤ => (i : ℝ)) (Int.mul_ediv_add_emod k (2 * M.prongs q : ℕ))
    push_cast at hk ⊢
    linear_combination (π / 2) * hk
  set U := ⋃ q, ⋃ j : Fin (2 * M.prongs q), L q (j : ℕ) with hU
  have hmul : ∀ a ∈ U, c * a ∈ U := by
    intro a haU
    obtain ⟨q₁, j, ha, g, q₂, k₂, hg, hs, he⟩ := mem_iUnion₂.1 haU
    have hca : 0 < c * a := mul_pos (one_pos.trans hc) ha
    let g₁ : ℝ → S := fun t => φ (g (t / c))
    let g₂ : ℝ → S := fun t => g₁ (c * a - t)
    have hseg : IsNatural M.charts (fun z => g₁ z.re) (ofReal '' Ioo 0 (c * a)) := by
      have h := hφ.seg hg
      rwa [Set.image_mul_left_Ioo (one_pos.trans hc), mul_zero] at h
    have hrev : IsNatural M.charts (fun z => g₂ z.re) (ofReal '' Ioo 0 (c * a)) := by
      have h := natural_comp_affine (M := M) (g := g₁) hseg (-1) (c * a) (B := Ioo 0 (c * a))
        (fun t ht => ⟨by push_cast; linarith [ht.2], by push_cast; linarith [ht.1]⟩)
      convert h using 1
      funext z
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul, g₂]
      ring_nf
    have hdiv : Tendsto (fun t : ℝ => t / c) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (((continuous_id.div_const c).tendsto' 0 0 (zero_div c)).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun t ht => div_pos ht (one_pos.trans hc))
    -- the image of an end is an end
    have hend : ∀ (f : ℝ → S) (q : M.Special) (k : ℤ),
        (∀ᶠ t in 𝓝[>] (0 : ℝ), f t = M.quarter q k t) →
        (∃ q' x, M.point q' = some x ∧ Tendsto (fun t => φ (f (t / c))) (𝓝[>] 0) (𝓝 x)) ∨
          ∀ K : Set S, IsCompact K → ∀ᶠ t in 𝓝[>] (0 : ℝ), φ (f (t / c)) ∉ K := by
      intro f q k hf
      rcases tendsto_or_notMem_compact hf with ⟨x, hx, hlim⟩ | hK
      · obtain ⟨q', hq'⟩ := hpt q x hx
        exact Or.inl ⟨q', φ x, hq', (φ.continuous.tendsto x).comp (hlim.comp hdiv)⟩
      · exact Or.inr fun K hK' => (hdiv.eventually (hK _ (φ.isCompact_preimage.2 hK'))).mono
          fun t ht => ht
    obtain ⟨p, k, hp⟩ := eventuallyEq_quarter hca hseg fun r hr =>
      eventually_mem_starDisc hca hseg (hend g q₁ _ hs) hr
    obtain ⟨p', k', hp'⟩ := eventuallyEq_quarter hca hrev fun r hr =>
      eventually_mem_starDisc hca hrev (by
        have h := hend (fun t => g (a - t)) q₂ k₂ he
        simp only [g₁, g₂, sub_div, mul_div_cancel_left₀ a (one_pos.trans hc).ne']
        exact h) hr
    obtain ⟨j', hj'⟩ := hper p k
    exact mem_iUnion₂.2 ⟨p, j', hj' ⟨hca, g₁, p', k', hseg, hp, hp'⟩⟩
  intro g a q q' k k' ha hg hs he
  obtain ⟨j, hj⟩ := hper q k
  have haU : a ∈ U := mem_iUnion₂.2 ⟨q, j, hj ⟨ha, g, q', k', hg, hs, he⟩⟩
  have := M.finite_special
  have hfin : U.Finite := finite_iUnion fun q => finite_iUnion fun j => (hsub q _).finite
  obtain ⟨m, hm, hmax⟩ := exists_max_image U id hfin ⟨a, haU⟩
  obtain ⟨-, -, hm0, -⟩ := mem_iUnion₂.1 hm
  have := hmax _ (hmul m hm)
  simp only [id] at this
  nlinarith

/-- A complete segment which is not injective is periodic. -/
theorem exists_period [T2Space S] (hg : IsNatural M.charts (fun z => g z.re) (ofReal '' univ))
    (h : ¬ Function.Injective g) : ∃ P > 0, ∀ t, g (t + P) = g t := by
  obtain ⟨t₀, t₁, hlt, he⟩ : ∃ t₀ t₁, t₀ < t₁ ∧ g t₀ = g t₁ := by
    simp only [Function.Injective, not_forall] at h
    obtain ⟨a, b, hab, hne⟩ := h
    rcases lt_or_gt_of_ne hne with h' | h'
    exacts [⟨a, b, h', hab⟩, ⟨b, a, h', hab.symm⟩]
  have hread : ∀ (t : ℝ) (e : OpenPartialHomeomorph S ℂ), e ∈ M.charts → g t ∈ e.source →
      ∃ (σ : ℤˣ) (d : ℂ),
        ∀ᶠ u : ℝ in 𝓝 t, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + d := by
    intro t e he hs
    obtain ⟨σ, d, hev⟩ := hg.exists_reading M.compatible (mem_image_of_mem _ (mem_univ t)) he
      (by simpa using hs)
    rw [FlatCover.nhdsWithin_real, eventually_map, nhdsWithin_univ] at hev
    exact ⟨σ, d, by simpa using hev⟩
  obtain ⟨e, hec, σ, d, hs, hev⟩ : ∃ e ∈ M.charts, ∃ (σ : ℤˣ) (d : ℂ), g t₀ ∈ e.source ∧
      ∀ᶠ u : ℝ in 𝓝 t₀, g u ∈ e.source ∧ e (g u) = ((σ : ℤ) : ℂ) * u + d := by
    obtain ⟨e, hec, -, -, hs, -⟩ := hg _ (mem_image_of_mem _ (mem_univ t₀))
    simp only [ofReal_re] at hs
    obtain ⟨σ, d, hev⟩ := hread t₀ e hec hs
    exact ⟨e, hec, σ, d, hs, hev⟩
  obtain ⟨τ, d', hev'⟩ := hread t₁ e hec (he ▸ hs)
  set ρ : ℤˣ := τ * σ with hρ
  let g₁ : ℝ → S := fun u => g (((ρ : ℤ) : ℝ) * u + (t₁ - ((ρ : ℤ) : ℝ) * t₀))
  have hg₁ : IsNatural M.charts (fun z => g₁ z.re) (ofReal '' univ) :=
    natural_comp_affine hg ρ _ (mapsTo_univ _ _)
  have hall : EqOn g g₁ univ := by
    refine eqOn_seg hg hg₁ isPreconnected_univ (mem_univ t₀) ?_
    rw [nhdsWithin_univ]
    have ht : Tendsto (fun u : ℝ => ((ρ : ℤ) : ℝ) * u + (t₁ - ((ρ : ℤ) : ℝ) * t₀)) (𝓝 t₀)
        (𝓝 t₁) := Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have h0 : ((σ : ℤ) : ℂ) * t₀ + d = ((τ : ℤ) : ℂ) * t₁ + d' := by
      rw [← hev.self_of_nhds.2, ← hev'.self_of_nhds.2, he]
    filter_upwards [hev, ht.eventually hev'] with u ⟨h1, h2⟩ ⟨h3, h4⟩
    refine e.injOn h1 h3 ?_
    rw [h2, h4, hρ]
    push_cast
    linear_combination h0 - ((σ : ℤ) : ℂ) * (u - t₀) * sign_mul_self τ
  rcases Int.units_eq_one_or ρ with h1 | h1
  · refine ⟨t₁ - t₀, sub_pos.2 hlt, fun t => ?_⟩
    rw [hall (mem_univ t)]
    simp [g₁, h1]
  · exfalso
    set m := (t₀ + t₁) / 2
    obtain ⟨e, hec, -, -, hs, -⟩ := hg _ (mem_image_of_mem _ (mem_univ m))
    simp only [ofReal_re] at hs
    obtain ⟨σ, d, hev⟩ := hread m e hec hs
    have ht : Tendsto (fun u : ℝ => t₀ + t₁ - u) (𝓝 m) (𝓝 m) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    obtain ⟨u, ⟨⟨-, h2⟩, -, h4⟩, hu⟩ := (((hev.and (ht.eventually hev)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi m))).and self_mem_nhdsWithin).exists
    have h5 : g u = g (t₀ + t₁ - u) := by
      rw [hall (mem_univ u)]
      simp only [g₁, h1, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      ring_nf
    rw [← h5, h2] at h4
    have h6 := mul_left_cancel₀ (Int.cast_ne_zero.2 σ.ne_zero) (add_right_cancel h4)
    have h7 : u = t₀ + t₁ - u := by exact_mod_cast h6
    exact absurd hu (by simp only [m, not_lt]; linarith)

/-- **A stretch map forbids closed leaves.** -/
theorem noClosedLeaf [T2Space S] {φ : S ≃ₜ S} {k : ℝ} (hφ : M.IsStretch φ k) (hk₀ : 0 < k)
    (hk : k < 1) : M.NoClosedLeaf := by
  intro g hg
  by_contra hinj
  obtain ⟨P, hP, hper⟩ := exists_period hg hinj
  obtain ⟨ρ₀, hρ₀, hρR, hsq⟩ := M.exists_square
  -- powers of the map give periods below the size of the squares
  have hiter : ∀ n : ℕ, ∃ g : ℝ → S, IsNatural M.charts (fun z => g z.re) (ofReal '' univ) ∧
      ∀ t, g (t + k ^ n * P) = g t := by
    intro n
    induction n with
    | zero => exact ⟨g, hg, fun t => by simpa using hper t⟩
    | succ n ih =>
      obtain ⟨g', hg', hper'⟩ := ih
      refine ⟨fun t => φ (g' (t / k)), ?_, fun t => congrArg φ ?_⟩
      · have h := hφ.seg hg'
        rwa [image_univ_of_surjective (mul_left_surjective₀ hk₀.ne')] at h
      · rw [add_div, show k ^ (n + 1) * P / k = k ^ n * P by rw [pow_succ]; field_simp]
        exact hper' _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hρ₀ hP) hk
  obtain ⟨g', hg', hper'⟩ := hiter n
  set Q := k ^ n * P
  have hQ : 0 < Q := by positivity
  have hQρ : Q < ρ₀ := (lt_div_iff₀ hP).1 hn
  by_cases hin : ∀ t, ∃ q, g' t ∈ M.starDisc q M.radius
  · -- a leaf inside the stars would be bounded
    obtain ⟨q, b, hb⟩ := exists_sq_reading isOpen_univ isPreconnected_univ univ_nonempty hg'
      fun t _ => hin t
    obtain ⟨⟨y, hy, hyt⟩, h⟩ := (hb (M.radius + ‖b‖) (mem_univ _)).self_of_nhds
    obtain ⟨-, hsq'⟩ := h q y hy.1 hyt
    have h1 : ‖((M.radius + ‖b‖ : ℝ) : ℂ) + b‖ = y.1 := by
      have := congrArg (fun w : ℂ => ‖w‖) hsq'
      simp only [norm_pow, norm_polarPoint hy.1.1] at this
      exact (sq_eq_sq₀ (norm_nonneg _) hy.1.1.le).1 this.symm
    have h2 : ‖((M.radius + ‖b‖ : ℝ) : ℂ)‖ ≤ ‖((M.radius + ‖b‖ : ℝ) : ℂ) + b‖ + ‖b‖ := by
      simpa using norm_sub_le (((M.radius + ‖b‖ : ℝ) : ℂ) + b) b
    rw [norm_real, Real.norm_of_nonneg (by linarith [norm_nonneg b, M.radius_pos]), h1] at h2
    linarith [hy.1.2]
  · push Not at hin
    obtain ⟨t, ht⟩ := hin
    obtain ⟨f, hf0, hf, hfinj⟩ := hsq ρ₀ ⟨hρ₀, le_rfl⟩ (g' t)
      (point_ne_of_natural hg' (mem_univ t))
      fun q s hs θ e => ht q ⟨(s, θ), ⟨⟨hs.1, hs.2.trans_le hρR⟩, mem_univ _⟩, e⟩
    have h0sq : (0 : ℂ) ∈ {z : ℂ | |z.re| < ρ₀ ∧ |z.im| < ρ₀} := by simp [hρ₀]
    obtain ⟨e, hec, σ, d, hs, hev⟩ := hf 0 h0sq
    rw [hf0] at hs
    obtain ⟨τ, d', hev'⟩ := hg'.exists_reading M.compatible (mem_image_of_mem _ (mem_univ t)) hec
      (by simpa using hs)
    rw [FlatCover.nhdsWithin_real, eventually_map, nhdsWithin_univ] at hev'
    have hmem : ∀ (ρ : ℤˣ) (u : ℝ), u ∈ Ioo (-ρ₀) ρ₀ →
        ((ρ : ℤ) : ℂ) * u ∈ {z : ℂ | |z.re| < ρ₀ ∧ |z.im| < ρ₀} := fun ρ u hu => by
      have h := abs_lt.2 ⟨hu.1, hu.2⟩
      rcases Int.units_eq_one_or ρ with rfl | rfl <;> simp [h, hρ₀]
    set f₁ : ℝ → S := fun u => f (((σ * τ : ℤˣ) : ℤ) * (u : ℂ)) with hf₁
    set g₁ : ℝ → S := fun u => g' (((1 : ℤˣ) : ℤ) * u + t) with hg₁
    have hf₁' : IsNatural M.charts (fun z => f₁ z.re) (ofReal '' Ioo (-ρ₀) ρ₀) := by
      refine (hf.comp_affine (σ * τ) 0 (U := ofReal '' Ioo (-ρ₀) ρ₀) ?_).congr ?_
      · rintro _ ⟨u, hu, rfl⟩
        simpa only [add_zero] using hmem (σ * τ) u hu
      · rintro _ ⟨u, -, rfl⟩
        simp [hf₁]
    have hg₁' : IsNatural M.charts (fun z => g₁ z.re) (ofReal '' Ioo (-ρ₀) ρ₀) :=
      natural_comp_affine hg' 1 t (mapsTo_univ _ _)
    have h0 : (0 : ℝ) ∈ Ioo (-ρ₀) ρ₀ := ⟨neg_lt_zero.2 hρ₀, hρ₀⟩
    have heq : EqOn g₁ f₁ (Ioo (-ρ₀) ρ₀) := by
      refine eqOn_seg hg₁' hf₁' isPreconnected_Ioo h0 ?_
      have ha : Tendsto (fun u : ℝ => ((σ * τ : ℤˣ) : ℤ) * (u : ℂ)) (𝓝[Ioo (-ρ₀) ρ₀] 0)
          (𝓝[{z : ℂ | |z.re| < ρ₀ ∧ |z.im| < ρ₀}] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun u hu => hmem (σ * τ) u hu)
      have hb : Tendsto (fun u : ℝ => (((1 : ℤˣ) : ℤ) : ℝ) * u + t) (𝓝[Ioo (-ρ₀) ρ₀] 0) (𝓝 t) :=
        (Continuous.tendsto' (by fun_prop) 0 t (by simp)).mono_left nhdsWithin_le_nhds
      have h00 : d = ((τ : ℤ) : ℂ) * t + d' := by
        have h1 := (hev.self_of_nhdsWithin h0sq).2
        have h2 := hev'.self_of_nhds.2
        simp only [ofReal_re] at h2
        rw [hf0, mul_zero, zero_add] at h1
        rw [← h1, h2]
      filter_upwards [ha.eventually hev, hb.eventually hev'] with u ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only [ofReal_re] at h3 h4
      refine e.injOn h3 h1 ?_
      rw [h4, h2]
      push_cast
      linear_combination -h00 - ((τ : ℤ) : ℂ) * u * sign_mul_self σ
    have hQI : Q ∈ Ioo (-ρ₀) ρ₀ := ⟨by linarith, hQρ⟩
    have h1 : f (((σ * τ : ℤˣ) : ℤ) * (Q : ℂ)) = f 0 := by
      rw [hf0, ← hper' t]
      exact (heq hQI).symm.trans (by simp [hg₁, add_comm])
    have h2 := hfinj (hmem _ Q hQI) h0sq h1
    simp [hQ.ne'] at h2

end Surface.FlatModel
