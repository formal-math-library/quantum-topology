/-
Continuing the leaves of a flat structure.
-/
import Canon.Lemmas.Surface.FlatCover.HalfDisc

/-!
# Continuation of leaves

A horizontal segment with parameters `[0, T)` extends past `T` or ends as the horizontal edge of
a quarter at a special point, in which case it does not extend. So through each point without a
special point there is a complete horizontal leaf, or a segment which starts at a special point.

* `Surface.FlatCover.IsHSeg.exists_line_eq`, `IsHSeg.not_germ`, `IsHSeg.extends_or_germ`.
* `Surface.FlatCover.IsHSeg.exists_ray_or_germ`, `exists_leaf_or_segment`,
  `exists_leaf_or_segment_of_mem_source`.
-/

open Complex Filter Topology Set

namespace Surface

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {g h : ℝ → X} {s : Set ℝ}

namespace FlatCover

/-- A map which is a horizontal segment near each parameter is a horizontal segment. -/
theorem IsHSeg.of_nhdsWithin (H : ∀ t ∈ s, ∃ s', t ∈ s' ∧ s' ∈ 𝓝[s] t ∧ D.IsHSeg g s') :
    D.IsHSeg g s :=
  IsNatural.of_nhdsWithin (forall_mem_image.2 fun t ht => by
    obtain ⟨s', h1, h2, h3⟩ := H t ht
    exact ⟨ofReal '' s', mem_image_of_mem _ h1, by rw [nhdsWithin_real]; exact image_mem_map h2,
      h3⟩)

/-- Near a parameter a horizontal segment is a horizontal line of any natural map through the
same point. -/
theorem IsHSeg.exists_line_eq (hg : D.IsHSeg g s) {t₀ : ℝ} (ht : t₀ ∈ s) {f : ℂ → X} {W : Set ℂ}
    (hf : IsNatural D.charts f W) {z : ℂ} (hz : z ∈ W) (hW : ∀ᶠ r : ℝ in 𝓝 0, z + r ∈ W)
    (he : g t₀ = f z) : ∃ σ : ℤˣ, ∀ᶠ u : ℝ in 𝓝[s] t₀,
      g u = f (((σ : ℤ) : ℂ) * u + (z - ((σ : ℤ) : ℂ) * t₀)) := by
  obtain ⟨e, hec, τ, c, hs, hev⟩ := isHSeg_iff.1 hg t₀ ht
  obtain ⟨τ', d, hev'⟩ := D.exists_reading hf hz hec (he ▸ hs)
  refine ⟨τ * τ', ?_⟩
  have hlim : Tendsto (fun u : ℝ => (((τ * τ' : ℤˣ) : ℤ) : ℂ) * u +
      (z - (((τ * τ' : ℤˣ) : ℤ) : ℂ) * t₀)) (𝓝[s] t₀) (𝓝[W] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds) ?_
    have h0 : Tendsto (fun u : ℝ => (((τ * τ' : ℤˣ) : ℤ) : ℝ) * (u - t₀)) (𝓝[s] t₀) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds
    refine (h0.eventually hW).mono fun u hu => ?_
    convert hu using 1
    push_cast
    ring
  have h0 : ((τ : ℤ) : ℂ) * t₀ + c = ((τ' : ℤ) : ℂ) * z + d := by
    rw [← (hev.self_of_nhdsWithin ht).2, ← (hev'.self_of_nhdsWithin hz).2, he]
  filter_upwards [hev, hlim.eventually hev'] with u ⟨hu, hu'⟩ ⟨hv, hv'⟩
  refine e.injOn hu hv ?_
  rw [hu', hv']
  push_cast
  linear_combination h0 - ((τ : ℤ) : ℂ) * ((u : ℂ) - t₀) * sign_mul_self τ'

/-- A horizontal segment extends along a line which agrees with it near an earlier parameter. -/
theorem IsHSeg.exists_extension [T2Space X] {T T' t₀ : ℝ} (hg : D.IsHSeg g (Ico 0 T))
    (hh : D.IsHSeg h (Ico t₀ T')) (ht₀ : t₀ ∈ Ico 0 T) (hT : T < T')
    (he : ∀ᶠ u in 𝓝[Ico 0 T] t₀, g u = h u) :
    ∃ g', D.IsHSeg g' (Ico 0 T') ∧ EqOn g' g (Ico 0 T) := by
  have hgh : EqOn g h (Ico t₀ T) :=
    (hg.mono (Ico_subset_Ico_left ht₀.1)).eqOn (hh.mono (Ico_subset_Ico_right hT.le))
      isPreconnected_Ico ⟨le_rfl, ht₀.2⟩
      (he.filter_mono (nhdsWithin_mono _ (Ico_subset_Ico_left ht₀.1)))
  refine ⟨fun u => if u < T then g u else h u, IsHSeg.of_nhdsWithin fun t ht => ?_,
    fun u hu => if_pos hu.2⟩
  by_cases htT : t < T
  · exact ⟨Ico 0 T, ⟨ht.1, htT⟩,
      mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, htT, fun u hu => ⟨hu.2.1, hu.1⟩⟩,
      hg.congr fun u hu => (if_pos hu.2).symm⟩
  · have ht' : t₀ < t := ht₀.2.trans_le (not_lt.1 htT)
    refine ⟨Ioo t₀ T', ⟨ht', ht.2⟩,
      mem_nhdsWithin.2 ⟨Ioi t₀, isOpen_Ioi, ht', fun u hu => ⟨hu.1, hu.2.2⟩⟩,
      (hh.mono Ioo_subset_Ico_self).congr fun u hu => ?_⟩
    show h u = if u < T then g u else h u
    split_ifs with huT
    · exact (hgh ⟨hu.1.le, huT⟩).symm
    · rfl

/-- No horizontal segment contains the end of the edge of a quarter. -/
theorem IsHSeg.not_germ [T2Space X] {a b : ℝ} (hab : a < b) (hg : D.IsHSeg g (Icc a b))
    (q : D.Special) (k : ℤ) :
    ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ), g (b - t) = D.quarter q k t := by
  intro H
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, b - t ∈ Icc a b := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hab))]
      with t (ht : 0 < t) (ht' : t < b - a)
    exact ⟨by linarith, by linarith⟩
  cases hp : D.point q with
  | none =>
    obtain ⟨r, hr, hout⟩ := D.eventually_notMem_compact q hp _
      (isCompact_Icc.image_of_continuousOn hg.continuousOn)
    obtain ⟨t, ht, htm, ht0, htr⟩ := (H.and (hmem.and ((eventually_mem_nhdsWithin (s := Ioi 0)).and
      (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr))))).exists
    refine hout k t ⟨by simpa using le_of_lt ht0, by simp, ofReal_ne_zero.2 (ne_of_gt ht0), ?_⟩
      (ht ▸ mem_image_of_mem _ htm)
    rw [norm_real, Real.norm_of_nonneg (le_of_lt ht0)]
    exact htr
  | some y =>
    have htq : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝[quarterDisc D.radius] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.radius_pos)]
        with t (ht : 0 < t) (ht' : t < D.radius)
      exact ⟨by simpa using ht.le, by simp, ofReal_ne_zero.2 ht.ne',
        by rwa [norm_real, Real.norm_of_nonneg ht.le]⟩
    have h1 : Tendsto (fun t : ℝ => g (b - t)) (𝓝[>] 0) (𝓝 (g b)) :=
      (hg.continuousOn b ⟨hab.le, le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds) hmem)
    have hy : g b = y :=
      tendsto_nhds_unique_of_eventuallyEq h1 ((D.tendsto_point q y hp k).comp htq) H
    obtain ⟨e, he, -, -, hs, -⟩ := isHSeg_iff.1 hg b ⟨hab.le, le_rfl⟩
    exact D.notMem_source q y hp e he (hy ▸ hs)

/-- **Continuation.** A horizontal segment extends past its end or ends as the edge of a
quarter. -/
theorem IsHSeg.extends_or_germ [T2Space X] {T : ℝ} (hT : 0 < T) (hg : D.IsHSeg g (Ico 0 T)) :
    (∃ T' > T, ∃ g', D.IsHSeg g' (Ico 0 T') ∧ EqOn g' g (Ico 0 T)) ∨
      ∃ q k, ∀ᶠ t in 𝓝[>] (0 : ℝ), g (T - t) = D.quarter q k t := by
  obtain ⟨ρ₀, hρ₀, hsq⟩ := D.exists_square
  set ρ := min ρ₀ (D.radius / 4) with hρdef
  have hρ : 0 < ρ := lt_min hρ₀ (by linarith [D.radius_pos])
  have hρr : 4 * ρ ≤ D.radius := by linarith [min_le_right ρ₀ (D.radius / 4)]
  set t₀ := max 0 (T - ρ / 3) with ht₀def
  have ht₀ : t₀ ∈ Ico 0 T := ⟨le_max_left _ _, max_lt hT (by linarith)⟩
  have hTt : T - t₀ ≤ ρ / 3 := by linarith [le_max_right 0 (T - ρ / 3)]
  obtain ⟨e, he, -, -, hs, -⟩ := isHSeg_iff.1 hg t₀ ht₀
  have hreg : ∀ q, D.point q ≠ some (g t₀) := fun q hq => D.notMem_source q _ hq e he hs
  by_cases hx : ∃ q k z, z ∈ quarterDisc (2 * ρ) ∧ D.quarter q k z = g t₀
  · -- the line through a half disc at a special point
    obtain ⟨q, k, z, hz, hzx⟩ := hx
    obtain ⟨j, ν, hν, hνx⟩ := D.exists_halfMap_eq q k (by linarith : 2 * ρ ≤ D.radius) hz
    obtain ⟨hνim, hν0, hνn⟩ := hν
    have hνW : ν ∈ halfDisc D.radius := ⟨hνim, hν0, hνn.trans_le (by linarith)⟩
    have hW : ∀ᶠ r : ℝ in 𝓝 0, ν + r ∈ halfDisc D.radius := by
      have hc : Continuous fun r : ℝ => ν + r := by fun_prop
      filter_upwards [(hc.tendsto' 0 ν (by simp)).eventually (isOpen_compl_singleton.mem_nhds hν0),
        (hc.norm.tendsto' 0 ‖ν‖ (by simp)).eventually (Iio_mem_nhds hνW.2.2)] with r hr hr'
      exact ⟨by simpa using hνim, hr, hr'⟩
    obtain ⟨σ, hσ⟩ := hg.exists_line_eq ht₀ (D.isNatural_halfMap q j) hνW hW
      (hzx.symm.trans hνx.symm)
    set v := ν - ((σ : ℤ) : ℂ) * t₀ with hvdef
    have hmaps : ∀ u : ℝ, u ∈ Ico t₀ (t₀ + ρ) → ((σ : ℤ) : ℂ) * u + v ≠ 0 →
        ((σ : ℤ) : ℂ) * u + v ∈ halfDisc D.radius := fun u hu hne => by
      refine ⟨by simp [hvdef, hνim], hne, ?_⟩
      have e1 : ((σ : ℤ) : ℂ) * u + v = ((σ : ℤ) : ℂ) * ((u - t₀ : ℝ) : ℂ) + ν := by
        rw [hvdef]
        push_cast
        ring
      have hσn : ‖((σ : ℤ) : ℂ)‖ = 1 := by rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
      rw [e1]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_mul, hσn, norm_real, one_mul, Real.norm_of_nonneg (sub_nonneg.2 hu.1)]
      linarith [hu.2]
    by_cases hhit : ∃ u ∈ Ioc t₀ T, ((σ : ℤ) : ℂ) * u + v = 0
    · -- it runs into the special point
      obtain ⟨u, hu, hu0⟩ := hhit
      have hlin : ∀ w : ℝ, ((σ : ℤ) : ℂ) * w + v = ((σ : ℤ) : ℂ) * (w - u : ℂ) := fun w => by
        linear_combination hu0
      have hh : D.IsHSeg (fun w => D.halfMap q j (((σ : ℤ) : ℂ) * w + v)) (Ico t₀ u) := by
        refine isHSeg_comp (D.isNatural_halfMap q j) σ v fun w hw =>
          hmaps w ⟨hw.1, by linarith [hw.2, hu.2]⟩ ?_
        rw [hlin]
        exact mul_ne_zero (Int.cast_ne_zero.2 σ.ne_zero)
          (sub_ne_zero.2 (ofReal_injective.ne hw.2.ne))
      have hsub : Ico t₀ u ⊆ Ico 0 T := Ico_subset_Ico ht₀.1 hu.2
      have heq := (hg.mono hsub).eqOn hh isPreconnected_Ico ⟨le_rfl, hu.1⟩
        (hσ.filter_mono (nhdsWithin_mono _ hsub))
      obtain ⟨k', hk'⟩ : ∃ k', ∀ᶠ t in 𝓝[>] (0 : ℝ), g (u - t) = D.quarter q k' t := by
        have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < D.radius ∧
            g (u - t) = D.halfMap q j (((σ : ℤ) : ℂ) * (-t : ℂ)) := by
          filter_upwards [self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds D.radius_pos),
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 hu.1))]
            with t (ht : 0 < t) (htr : t < D.radius) (ht' : t < u - t₀)
          refine ⟨ht, htr, ?_⟩
          rw [heq (⟨by linarith, by linarith⟩ : u - t ∈ Ico t₀ u)]
          show D.halfMap q j (((σ : ℤ) : ℂ) * ((u - t : ℝ) : ℂ) + v) = _
          rw [hlin]
          congr 1
          push_cast
          ring
        rcases Int.units_eq_one_or σ with rfl | rfl
        · refine ⟨2 * j + 2, hev.mono fun t ⟨h1, h2, h3⟩ => ?_⟩
          rw [h3, ← D.halfMap_neg_ofReal q j h1 h2]
          simp
        · refine ⟨2 * j, hev.mono fun t ⟨h1, h2, h3⟩ => ?_⟩
          rw [h3, ← D.halfMap_ofReal q j h1.le]
          simp
      rcases hu.2.lt_or_eq with hlt | rfl
      · exact absurd hk' ((hg.mono fun w hw =>
          ⟨ht₀.1.trans hw.1, hw.2.trans_lt hlt⟩).not_germ hu.1 q k')
      · exact Or.inr ⟨q, k', hk'⟩
    · push Not at hhit
      have hT0 : ((σ : ℤ) : ℂ) * T + v ≠ 0 := hhit T ⟨ht₀.2, le_rfl⟩
      obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
        ((show Continuous fun u : ℝ => ((σ : ℤ) : ℂ) * u + v by fun_prop).continuousAt.eventually_ne
          hT0)
      set T' := min (T + δ) (t₀ + ρ)
      have hT' : T < T' := lt_min (by linarith) (by linarith)
      have hh : D.IsHSeg (fun w => D.halfMap q j (((σ : ℤ) : ℂ) * w + v)) (Ico t₀ T') := by
        refine isHSeg_comp (D.isNatural_halfMap q j) σ v fun w hw =>
          hmaps w ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩ ?_
        rcases hw.1.eq_or_lt with rfl | hw1
        · rwa [hvdef, add_sub_cancel]
        rcases le_or_gt w T with hwT | hwT
        · exact hhit w ⟨hw1, hwT⟩
        · refine hδ' ?_
          rw [Real.dist_eq, abs_of_pos (sub_pos.2 hwT)]
          linarith [hw.2.trans_le (min_le_left (T + δ) (t₀ + ρ))]
      exact Or.inl ⟨T', hT', hg.exists_extension hh ht₀ hT' hσ⟩
  · -- the line through a square
    push Not at hx
    obtain ⟨f, hf0, hf, -, -⟩ := hsq ρ ⟨hρ, min_le_left _ _⟩ _ hreg hx
    have hW : ∀ᶠ r : ℝ in 𝓝 0, (0 : ℂ) + r ∈ {z : ℂ | |z.re| < ρ ∧ |z.im| < ρ} := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ] with r hr
      simpa [hρ] using hr
    obtain ⟨σ, hσ⟩ := hg.exists_line_eq ht₀ hf (by simpa using hρ) hW hf0.symm
    have hh : D.IsHSeg (fun w => f (((σ : ℤ) : ℂ) * w + (0 - ((σ : ℤ) : ℂ) * t₀)))
        (Ico t₀ (t₀ + ρ)) := by
      refine isHSeg_comp hf σ _ fun w hw => ⟨?_, by simpa using hρ⟩
      have : |w - t₀| < ρ := abs_lt.2 ⟨by linarith [hw.1], by linarith [hw.2]⟩
      rcases Int.units_eq_one_or σ with rfl | rfl
      · simpa [sub_eq_add_neg] using this
      · rw [abs_sub_comm] at this
        simpa [sub_eq_add_neg, add_comm] using this
    exact Or.inl ⟨t₀ + ρ, by linarith, hg.exists_extension hh ht₀ (by linarith) hσ⟩

/-- A horizontal segment continues for ever or to the edge of a quarter. -/
theorem IsHSeg.exists_ray_or_germ [T2Space X] {η : ℝ} (hη : 0 < η) (hg : D.IsHSeg g (Ico 0 η)) :
    (∃ h, D.IsHSeg h (Ici 0) ∧ EqOn h g (Ico 0 η)) ∨
      ∃ T ≥ η, ∃ h, D.IsHSeg h (Ico 0 T) ∧ EqOn h g (Ico 0 η) ∧
        ∃ q k, ∀ᶠ t in 𝓝[>] (0 : ℝ), h (T - t) = D.quarter q k t := by
  classical
  set S := {T | η ≤ T ∧ ∃ h, D.IsHSeg h (Ico 0 T) ∧ EqOn h g (Ico 0 η)}
  have hS : η ∈ S := ⟨le_rfl, g, hg, fun _ _ => rfl⟩
  choose F hF hFg using fun T : S => T.2.2
  have hagree : ∀ T T' : S, ∀ u ∈ Ico (0 : ℝ) (min T T'), F T u = F T' u := fun T T' u hu => by
    have hm : 0 < min (T : ℝ) T' := lt_min (hη.trans_le T.2.1) (hη.trans_le T'.2.1)
    refine ((hF T).mono (Ico_subset_Ico_right (min_le_left _ _))).eqOn
      ((hF T').mono (Ico_subset_Ico_right (min_le_right _ _))) isPreconnected_Ico
      ⟨le_rfl, hm⟩ ?_ hu
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη)]
      with v hv hv'
    exact (hFg T ⟨hv.1, hv'⟩).trans (hFg T' ⟨hv.1, hv'⟩).symm
  let h : ℝ → X := fun u => if hu : ∃ T : S, u < T then F hu.choose u else g u
  have hh : ∀ T : S, EqOn h (F T) (Ico 0 T) := fun T u hu => by
    have hu' : ∃ T : S, u < T := ⟨T, hu.2⟩
    simp only [h, dif_pos hu']
    exact hagree _ _ _ ⟨hu.1, lt_min hu'.choose_spec hu.2⟩
  have hseg : ∀ s : Set ℝ, s ⊆ Ici 0 → (∀ t ∈ s, ∃ T ∈ S, t < T) → D.IsHSeg h s :=
    fun s hs0 hsS => IsHSeg.of_nhdsWithin fun t ht => by
      obtain ⟨T, hTS, htT⟩ := hsS t ht
      exact ⟨Ico 0 T, ⟨hs0 ht, htT⟩,
        mem_nhdsWithin.2 ⟨Iio T, isOpen_Iio, htT, fun u hu => ⟨hs0 hu.2, hu.1⟩⟩,
        (hF ⟨T, hTS⟩).congr (hh ⟨T, hTS⟩).symm⟩
  have hhg : EqOn h g (Ico 0 η) := (hh ⟨η, hS⟩).trans (hFg _)
  by_cases hb : BddAbove S
  · refine Or.inr ⟨sSup S, le_csSup hb hS, h, hseg _ Ico_subset_Ici_self
      fun t ht => exists_lt_of_lt_csSup ⟨η, hS⟩ ht.2, hhg, ?_⟩
    have hpos : 0 < sSup S := hη.trans_le (le_csSup hb hS)
    refine ((hseg _ Ico_subset_Ici_self fun t ht =>
      exists_lt_of_lt_csSup ⟨η, hS⟩ ht.2).extends_or_germ hpos).resolve_left ?_
    rintro ⟨T', hT', g', hg', he⟩
    have hη' : η ≤ sSup S := le_csSup hb hS
    exact hT'.not_ge (le_csSup hb ⟨hη'.trans hT'.le, g', hg',
      fun u hu => (he ⟨hu.1, hu.2.trans_le hη'⟩).trans (hhg hu)⟩)
  · exact Or.inl ⟨h, hseg _ subset_rfl fun t _ => not_bddAbove_iff.1 hb t, hhg⟩

/-- A short horizontal segment is part of a complete leaf, or of a segment starting at a special
point. -/
theorem IsHSeg.exists_leaf_or_segment [T2Space X] {η : ℝ} (hη : 0 < η)
    (hg : D.IsHSeg g (Ioo (-η) η)) :
    (∃ l, D.IsHSeg l univ ∧ EqOn l g (Ioo (-η) η)) ∨
      ∃ q k m τ b, 0 < τ ∧ τ < b ∧ D.IsHSeg m (Ioo 0 b) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), m t = D.quarter q k t) ∧ m τ = g 0 := by
  have key : ∀ g : ℝ → X, D.IsHSeg g (Ioo (-η) η) →
      (∃ h, D.IsHSeg h (Ici 0) ∧ EqOn h g (Ico 0 η)) ∨
        ∃ q k m τ b, 0 < τ ∧ τ < b ∧ D.IsHSeg m (Ioo 0 b) ∧
          (∀ᶠ t in 𝓝[>] (0 : ℝ), m t = D.quarter q k t) ∧ m τ = g 0 := fun g hg => by
    refine ((hg.mono fun u hu => ⟨by linarith [hu.1], hu.2⟩).exists_ray_or_germ hη).imp_right ?_
    rintro ⟨T, hT, h, hh, he, q, k, hqk⟩
    have hT0 : 0 < T := hη.trans_le hT
    have h0 : h 0 = g 0 := he ⟨le_rfl, hη⟩
    refine ⟨q, k, fun u => if u ≤ T then h (T - u) else g (T - u), T, T + η, hT0, by linarith,
      IsHSeg.of_nhdsWithin fun t ht => ?_, ?_, by simp [h0]⟩
    · rcases lt_or_ge t T with htT | htT
      · refine ⟨Ioo 0 T, ⟨ht.1, htT⟩, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 htT),
          (hh.comp_const_sub T fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr
            fun u hu => (if_pos hu.2.le).symm⟩
      · refine ⟨Ioo (T - η) (T + η), ⟨by linarith, ht.2⟩,
          mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) ht.2),
          (hg.comp_const_sub T fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩).congr
            fun u hu => ?_⟩
        show g (T - u) = if u ≤ T then h (T - u) else g (T - u)
        split_ifs with huT
        · exact (he ⟨by linarith, by linarith [hu.1]⟩).symm
        · rfl
    · filter_upwards [hqk, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT0)] with t ht (ht' : t < T)
      rw [if_pos ht'.le, ht]
  have hneg : MapsTo ((0 : ℝ) - ·) (Ioo (-η) η) (Ioo (-η) η) := fun u hu =>
    ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rcases key g hg with ⟨p, hp, hpg⟩ | hseg
  · rcases key _ (hg.comp_const_sub 0 hneg) with ⟨n, hn, hng⟩ | ⟨q, k, m, τ, b, h1, h2, h3, h4, h5⟩
    · refine Or.inl ⟨fun u => if 0 ≤ u then p u else n (0 - u),
        IsHSeg.of_nhdsWithin fun t _ => ?_, fun u hu => ?_⟩
      · rw [nhdsWithin_univ]
        rcases lt_trichotomy t 0 with ht | rfl | ht
        · exact ⟨Iio 0, ht, Iio_mem_nhds ht,
            (hn.comp_const_sub 0 fun u (hu : u < 0) => by simpa using hu.le).congr
              fun u (hu : u < 0) => (if_neg hu.not_ge).symm⟩
        · refine ⟨Ioo (-η) η, ⟨by linarith, hη⟩, Ioo_mem_nhds (by linarith) hη,
            hg.congr fun u hu => ?_⟩
          show g u = if 0 ≤ u then p u else n (0 - u)
          split_ifs with hu0
          · exact (hpg ⟨hu0, hu.2⟩).symm
          · rw [hng ⟨by linarith, by linarith [hu.1]⟩]
            simp
        · exact ⟨Ioi 0, ht, Ioi_mem_nhds ht, (hp.mono Ioi_subset_Ici_self).congr
            fun u (hu : 0 < u) => (if_pos hu.le).symm⟩
      · show (if 0 ≤ u then p u else n (0 - u)) = g u
        split_ifs with hu0
        · exact hpg ⟨hu0, hu.2⟩
        · rw [hng ⟨by linarith, by linarith [hu.1]⟩]
          simp
    · exact Or.inr ⟨q, k, m, τ, b, h1, h2, h3, h4, by simpa using h5⟩
  · exact Or.inr hseg

/-- Through a point with a chart there is a complete leaf, or a segment starting at a special
point. -/
theorem exists_leaf_or_segment_of_mem_source [T2Space X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ D.charts) {x : X} (hx : x ∈ e.source) :
    (∃ l, D.IsHSeg l univ ∧ l 0 = x) ∨
      ∃ q k m τ b, 0 < τ ∧ τ < b ∧ D.IsHSeg m (Ioo 0 b) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), m t = D.quarter q k t) ∧ m τ = x := by
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
    (e.open_target.mem_nhds (e.map_source hx))
  have hg : D.IsHSeg (fun u : ℝ => e.symm ((((1 : ℤˣ) : ℤ) : ℂ) * u + e x)) (Ioo (-η) η) :=
    isHSeg_comp (D.isNatural_symm he) 1 _ fun u hu => hsub (by
      simpa [dist_eq_norm, abs_lt] using hu)
  rcases hg.exists_leaf_or_segment hη with ⟨l, hl, hlg⟩ | ⟨q, k, m, τ, b, h1, h2, h3, h4, h5⟩
  · exact Or.inl ⟨l, hl, by rw [hlg ⟨by linarith, hη⟩]; simp [e.left_inv hx]⟩
  · exact Or.inr ⟨q, k, m, τ, b, h1, h2, h3, h4, by simpa [e.left_inv hx] using h5⟩

end FlatCover

end Surface
