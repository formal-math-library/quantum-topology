/-
Webs of smooth arcs and flat tangles.
-/
import Canon.Lemmas.Links3.Proofs.Tangle.WebChains
import Canon.Lemmas.FlatTangle.ArcPart
import Canon.Lemmas.FlatTangle.Comp

/-!
# Webs with the ends of a flat tangle

The subsets of the plane filled by a web of smooth arcs (`GilmerMasbaum.HasWeb`) of the strip
between the levels `0` and `1` whose free ends are the marked points are the flat tangles all of
whose circles are upright somewhere.  The arcs of a web start upright, so that every circle made of
them has an upright piece; conversely a circle is cut at such a piece.

## Main results

* `Published3.Links.FlatTangleWeb.hasWeb_iff`: the two notions agree.
-/

open Set Function Filter GilmerMasbaum
open scoped ContDiff Topology

namespace Published3.Links.FlatTangleWeb

variable {m n : ℕ}

/-- A circle of a flat tangle which is filled by a web is upright somewhere. -/
theorem exists_upright {A B : Set ℝ} {lo hi : ℝ} (p : FlatTangleEmbedding m n)
    (hU : HasWeb A B lo hi p.image) (j : Fin p.nL) :
    ∃ s₀, ∀ᶠ s in 𝓝 s₀, (p.loop j s).1 = (p.loop j s₀).1 := by
  obtain ⟨Z, fZ, γ, rev, mate, h, hU⟩ := hU
  have hmem : ∀ s, p.loop j s ∈ ⋃ z, γ z '' Icc 0 1 := fun s =>
    hU ▸ mem_union_right _ (mem_iUnion.2 ⟨j, mem_range_self s⟩)
  obtain ⟨z, hz⟩ := mem_iUnion.1 (hmem 0)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h.upright z)
  have hcont : ∀ w, Continuous (γ w) := fun w => (h.contDiff w).continuous
  -- the whole arc lies on the circle
  have hsub : γ z '' Icc 0 1 ⊆ range (p.loop j) := by
    refine Subset.trans ?_ (p.connectedComponentIn_image_loop_subset j 0)
    exact (isPreconnected_Icc.image _ (hcont z).continuousOn).subset_connectedComponentIn hz
      (hU ▸ subset_iUnion (fun w => γ w '' Icc 0 1) z)
  set t₀ : ℝ := min ε 1 / 2
  have hm : 0 < min ε 1 := lt_min hε one_pos
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hm, by
    have := min_le_right ε 1
    simp only [t₀]
    linarith⟩
  have ht₀' : t₀ < ε := (half_lt_self hm).trans_le (min_le_left ε 1)
  obtain ⟨s₀, hs₀⟩ := hsub (mem_image_of_mem (γ z) (Ioo_subset_Icc_self ht₀))
  -- the rest of the web stays away from the point
  set V : Set (ℝ × ℝ) :=
    (⋃ w ∈ {w | w ≠ z ∧ w ≠ rev z}, γ w '' Icc 0 1) ∪ γ z '' (Icc 0 1 \ Ioo 0 ε)
  have hV : IsClosed V :=
    (((toFinite _).isCompact_biUnion fun w _ => isCompact_Icc.image (hcont w)).union
      ((isCompact_Icc.diff isOpen_Ioo).image (hcont z))).isClosed
  have hnot : p.loop j s₀ ∉ V := by
    rw [hs₀]
    rintro (k | ⟨t, ht, e⟩)
    · obtain ⟨w, hw, t, ht, e⟩ := mem_iUnion₂.1 k
      exact (h.eq_or_eq z w t₀ ht₀ t ht e.symm).elim (fun k => hw.1 k.1) fun k => hw.2 k.1
    · rcases h.eq_or_eq z z t₀ ht₀ t ht.1 e.symm with k | k
      · exact ht.2 ⟨k.2 ▸ ht₀.1, k.2 ▸ ht₀'⟩
      · exact h.rev_ne z k.1.symm
  have hup : ∀ t ∈ Ioo (0 : ℝ) ε, (γ z t).1 = (γ z 0).1 := fun t ht => hball (by
    rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    exact ht.2)
  refine ⟨s₀, ?_⟩
  filter_upwards [(p.smooth_loop j).continuous.continuousAt.eventually
    (hV.isOpen_compl.mem_nhds hnot)] with s hs
  rw [hs₀, hup t₀ ⟨ht₀.1, ht₀'⟩]
  obtain ⟨w, hw⟩ := mem_iUnion.1 (hmem s)
  have hw' : p.loop j s ∈ γ z '' Icc 0 1 := by
    by_contra k
    refine hs (.inl (mem_iUnion₂.2 ⟨w, ⟨?_, ?_⟩, hw⟩))
    · rintro rfl
      exact k hw
    · rintro rfl
      exact k (image_rev h z ▸ hw)
  obtain ⟨t, ht, e⟩ := hw'
  have ht' : t ∈ Ioo (0 : ℝ) ε := by
    by_contra k
    exact hs (.inr ⟨t, ⟨ht, k⟩, e⟩)
  rw [← e, hup t ht']

/-- A parameter run forwards or backwards. -/
def turned (b : Bool) (t : ℝ) : ℝ := if b then 1 - t else t

/-- Turning the parameter is smooth. -/
theorem contDiff_turned (b : Bool) : ContDiff ℝ ∞ (turned b) := by
  cases b
  exacts [contDiff_id, contDiff_const.sub contDiff_id]

/-- The speed of a turned parameter. -/
theorem hasDerivAt_turned (b : Bool) (t : ℝ) :
    HasDerivAt (turned b) (if b then -1 else 1) t := by
  cases b
  exacts [hasDerivAt_id t, (hasDerivAt_id t).const_sub 1]

/-- Turning once more is turning the argument. -/
theorem turned_not (b : Bool) (t : ℝ) : turned (!b) t = turned b (1 - t) := by
  cases b <;> simp [turned]

/-- Turning keeps the unit interval. -/
theorem turned_mem_Icc (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    turned b t ∈ Icc (0 : ℝ) 1 := by
  cases b
  exacts [ht, ⟨by simp [turned, ht.2], by simp [turned, ht.1]⟩]

/-- Turning keeps the inside of the unit interval. -/
theorem turned_mem_Ioo (b : Bool) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    turned b t ∈ Ioo (0 : ℝ) 1 := by
  cases b
  exacts [ht, ⟨by simp [turned, ht.2], by simp [turned, ht.1]⟩]

/-- Equal turned parameters are equal or opposite. -/
theorem eq_of_turned_eq {b b' : Bool} {s t : ℝ} (h : turned b s = turned b' t) :
    (b' = b ∧ t = s) ∨ (b' = !b ∧ t = 1 - s) := by
  cases b <;> cases b' <;> simp only [turned, Bool.false_eq_true, if_true, if_false] at h
  · exact .inl ⟨rfl, h.symm⟩
  · exact .inr ⟨rfl, by linarith⟩
  · exact .inr ⟨rfl, h.symm⟩
  · exact .inl ⟨rfl, by linarith⟩

/-- The circles of a flat tangle which are all upright somewhere fill a web without free ends. -/
theorem hasWeb_loops (p : FlatTangleEmbedding m n)
    (hp : ∀ j, ∃ s₀, ∀ᶠ s in 𝓝 s₀, (p.loop j s).1 = (p.loop j s₀).1) :
    HasWeb ∅ ∅ 0 1 (⋃ j, range (p.loop j)) := by
  choose σ hσ using hp
  have hd : ∀ j, Differentiable ℝ (p.loop j) := fun j => (p.smooth_loop j).differentiable (by simp)
  let γ : Fin p.nL × Bool → ℝ → ℝ × ℝ := fun z t => p.loop z.1 (σ z.1 + turned z.2 t)
  have h0 : ∀ z, γ z 0 = p.loop z.1 (σ z.1) := by
    rintro ⟨j, b⟩
    cases b
    · simp [γ, turned]
    · simp [γ, turned, p.periodic j _]
  have hs : ∀ z, ContDiff ℝ ∞ (γ z) := fun z =>
    (p.smooth_loop z.1).comp (contDiff_const.add (contDiff_turned z.2))
  have hne : ∀ z t, deriv (γ z) t ≠ 0 := fun z t => by
    have h := (hd z.1 (σ z.1 + turned z.2 t)).hasDerivAt.scomp t
      ((hasDerivAt_turned z.2 t).const_add _)
    rw [show deriv (γ z) t = _ from h.deriv]
    exact smul_ne_zero (by split <;> norm_num)
      ((deriv_ne_zero_iff (hd _ _)).2 (p.immersion_loop _ _))
  have hrev : ∀ z t, γ (z.1, !z.2) t = γ z (1 - t) := fun z t => by simp only [γ, turned_not]
  have hper : ∀ z t, γ z (1 - t) = γ z (-t) := fun z t => by
    obtain ⟨j, b⟩ := z
    cases b
    · simpa [γ, turned, add_sub_assoc, add_assoc, sub_eq_add_neg, add_comm, add_left_comm]
        using p.periodic j (σ j - t)
    · simpa [γ, turned, add_sub_assoc, add_assoc, sub_eq_add_neg, add_comm, add_left_comm]
        using (p.periodic j (σ j + t)).symm
  have hup : ∀ z, ∀ᶠ t in 𝓝 (0 : ℝ), (γ z t).1 = (γ z 0).1 := fun z => by
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), (γ (z.1, false) t).1 = (γ (z.1, false) 0).1 := by
      have ht : Tendsto (fun t : ℝ => σ z.1 + t) (𝓝 0) (𝓝 (σ z.1)) := by
        simpa using (tendsto_const_nhds (x := σ z.1)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
      filter_upwards [ht.eventually (hσ z.1)] with t ht
      rw [h0]
      exact ht
    obtain ⟨j, b⟩ := z
    cases b
    · exact h1
    · have ht : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).neg
      filter_upwards [ht.eventually h1] with t ht
      rw [show (j, true) = ((j, false).1, !(j, false).2) from rfl, hrev, hper, ht, h0, h0]
  have hslope : ∀ z, startSlope (γ (z.1, !z.2)) = -startSlope (γ z) := fun z => by
    have e : (fun t => (γ (z.1, !z.2) t).2) = fun t => (γ z (-t)).2 :=
      funext fun t => by rw [hrev, hper]
    rw [startSlope, e, deriv_comp_neg (fun t => (γ z t).2), neg_zero, startSlope]
  have hinj : ∀ z z', ∀ s t, γ z s = γ z' t →
      z'.1 = z.1 ∧ ∃ k : ℤ, turned z'.2 t = turned z.2 s + k := by
    rintro ⟨j, b⟩ ⟨j', b'⟩ s t e
    obtain ⟨rfl, k, hk⟩ := p.loop_inj _ _ _ _ e
    exact ⟨rfl, k, by linarith⟩
  have hin : ∀ z t, (γ z t).2 ∈ Ioo (0 : ℝ) 1 := fun z t => p.loop_mem _ _
  refine ⟨Fin p.nL × Bool, inferInstance, γ, fun z => (z.1, !z.2), fun z => (z.1, !z.2),
    { contDiff := hs
      immersed := fun z t _ => hne z t
      rev_ne := fun z => by simp [Prod.ext_iff]
      rev_rev := fun z => by simp
      rev_apply := hrev
      upright := hup
      mate_mate := fun z => by simp
      mate_apply := fun z => by rw [h0, h0]
      turn := fun z _ => by
        have := startSlope_ne_zero ((hs z).differentiable (by simp) 0) (hup z) (hne z 0)
        rw [hslope, mul_neg, neg_lt_zero]
        exact mul_self_pos.2 this
      start_eq := fun z z' e => by
        obtain ⟨e₁, -⟩ := hinj z z' 0 0 e
        rcases Bool.eq_or_eq_not z'.2 z.2 with e₂ | e₂
        exacts [.inl (Prod.ext e₁ e₂), .inr (Prod.ext e₁ e₂)]
      eq_or_eq := fun z z' s hs t ht e => by
        obtain ⟨e₁, k, hk⟩ := hinj z z' s t e
        have h₁ := turned_mem_Ioo z.2 hs
        have h₂ := turned_mem_Icc z'.2 ht
        have k₁ : (-1 : ℝ) < k := by linarith [h₁.2, h₂.1]
        have k₂ : (k : ℝ) < 1 := by linarith [h₁.1, h₂.2]
        obtain rfl : k = 0 := by
          have : (-1 : ℤ) < k := by exact_mod_cast k₁
          have : k < (1 : ℤ) := by exact_mod_cast k₂
          omega
        exact (eq_of_turned_eq (by simpa using hk.symm)).imp (fun e => ⟨Prod.ext e₁ e.1, e.2⟩)
          fun e => ⟨Prod.ext e₁ e.1, e.2⟩
      inner := fun z t _ => hin z t
      start_inner := fun z _ => hin z 0
      free := fun z hz => by simp [Prod.ext_iff] at hz
      bottom := fun u hu => hu.elim
      top := fun u hu => hu.elim
      crossing := fun z t _ e => by
        rw [abs_of_pos (hin z t).1] at e
        linarith [(hin z t).2] }, ?_⟩
  refine subset_antisymm (iUnion_subset fun z => ?_) (iUnion_subset fun j => ?_)
  · rintro _ ⟨t, -, rfl⟩
    exact mem_iUnion.2 ⟨z.1, mem_range_self _⟩
  · rintro _ ⟨s, rfl⟩
    refine mem_iUnion.2 ⟨(j, false), Int.fract (s - σ j),
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    have e : σ j + Int.fract (s - σ j) = s - ⌊s - σ j⌋ • (1 : ℝ) := by
      rw [Int.fract, zsmul_one]
      ring
    show p.loop j (σ j + Int.fract (s - σ j)) = _
    rw [e]
    exact (p.periodic j).sub_zsmul_eq _

/-- A smooth curve which is upright at the ends of the unit interval inside of it can be changed
outside of it so that it is upright near these ends. -/
theorem exists_upright_ends {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    (hv : ∃ ε > 0, ∀ s ∈ Icc 0 ε, (c s).1 = (c 0).1 ∧ (c (1 - s)).1 = (c 1).1) :
    ∃ q : ℝ → ℝ × ℝ, ContDiff ℝ ∞ q ∧ (∀ t ∈ Icc (0 : ℝ) 1, q t = c t) ∧
      ∀ b, ∀ᶠ t in 𝓝 (0 : ℝ), (q (turned b t)).1 = (q (turned b 0)).1 := by
  obtain ⟨ε, hε, hv⟩ := hv
  set f : ℝ → ℝ := fun t => (c (max 0 (min 1 t))).1 with hf
  have hmid : ∀ t ∈ Icc (0 : ℝ) 1, f t = (c t).1 := fun t ht => by
    simp only [hf]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hlow : ∀ t, t < ε → t ≤ 1 → f t = (c 0).1 := fun t ht ht' => by
    rcases le_total t 0 with k | k
    · simp only [hf]
      rw [min_eq_right ht', max_eq_left k]
    · rw [hmid t ⟨k, ht'⟩, (hv t ⟨k, ht.le⟩).1]
  have hhigh : ∀ t, 1 - ε < t → 0 ≤ t → f t = (c 1).1 := fun t ht ht' => by
    rcases le_total 1 t with k | k
    · simp only [hf]
      rw [min_eq_left k, max_eq_right zero_le_one]
    · rw [hmid t ⟨ht', k⟩, ← (hv (1 - t) ⟨by linarith, by linarith⟩).2, sub_sub_cancel]
  have hlow' : ∀ t, t < ε → t < 1 → f =ᶠ[𝓝 t] fun _ => (c 0).1 := fun t h1 h2 => by
    filter_upwards [Iio_mem_nhds h1, Iio_mem_nhds h2] with s k k' using hlow s k k'.le
  have hhigh' : ∀ t, 1 - ε < t → 0 < t → f =ᶠ[𝓝 t] fun _ => (c 1).1 := fun t h1 h2 => by
    filter_upwards [Ioi_mem_nhds h1, Ioi_mem_nhds h2] with s k k' using hhigh s k k'.le
  have hsmooth : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun t => by
    rcases le_or_gt t 0 with h0 | h0
    · exact contDiffAt_const.congr_of_eventuallyEq (hlow' t (h0.trans_lt hε) (by linarith))
    rcases le_or_gt 1 t with h1 | h1
    · exact contDiffAt_const.congr_of_eventuallyEq (hhigh' t (by linarith) h0)
    · refine hc.fst.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h0 h1] with s hs using hmid s (Ioo_subset_Icc_self hs)
  refine ⟨fun t => (f t, (c t).2), hsmooth.prodMk hc.snd,
    fun t ht => Prod.ext (hmid t ht) rfl, fun b => ?_⟩
  have ht : Tendsto (turned b) (𝓝 0) (𝓝 (turned b 0)) :=
    (contDiff_turned b).continuous.continuousAt
  obtain ⟨x, hx⟩ : ∃ x, f =ᶠ[𝓝 (turned b 0)] fun _ => x := by
    cases b
    · exact ⟨_, hlow' _ (by simpa [turned] using hε) (by simp [turned])⟩
    · exact ⟨_, hhigh' _ (by simpa [turned] using hε) (by simp [turned])⟩
  exact ht.eventually (hx.mono fun t e => e.trans hx.self_of_nhds.symm)

/-- A function which is nowhere smaller than at the start of an interval does not decrease
there. -/
theorem deriv_nonneg_of_forall_le {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f 0)
    (h : ∀ t ∈ Ioo (0 : ℝ) 1, f 0 ≤ f t) : 0 ≤ deriv f 0 := by
  refine ge_of_tendsto hf.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
  rw [zero_add]
  exact smul_nonneg (inv_nonneg.2 ht.1.le) (sub_nonneg.2 (h t ht))

/-- The arcs of a flat tangle fill a web whose free ends are the marked points. -/
theorem hasWeb_arcs (p : FlatTangleEmbedding m n) :
    HasWeb (places n) (places m) 0 1 (⋃ i, p.arc i '' Icc 0 1) := by
  choose q hq hqc hup using fun i => exists_upright_ends (p.smooth_arc i) (p.vertical i)
  let γ : Fin p.nA × Bool → ℝ → ℝ × ℝ := fun z t => q z.1 (turned z.2 t)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hγ : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, γ z t = p.arc z.1 (turned z.2 t) := fun z t ht =>
    hqc _ _ (turned_mem_Icc _ ht)
  have hs : ∀ z, ContDiff ℝ ∞ (γ z) := fun z => (hq z.1).comp (contDiff_turned z.2)
  have hd : ∀ z, Differentiable ℝ (γ z) := fun z => (hs z).differentiable (by simp)
  have hne : ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, deriv (γ z) t ≠ 0 := fun z t ht => by
    have ht' := turned_mem_Icc z.2 ht
    have hda := (p.smooth_arc z.1).differentiable (by simp) (turned z.2 t)
    have hdq := (hq z.1).differentiable (by simp) (turned z.2 t)
    have e : deriv (q z.1) (turned z.2 t) = deriv (p.arc z.1) (turned z.2 t) :=
      UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc one_pos _ ht') hdq.hasDerivAt.hasDerivWithinAt
        (hda.hasDerivAt.hasDerivWithinAt.congr (fun s hs => hqc _ s hs) (hqc _ _ ht'))
    rw [show deriv (γ z) t = _ from (hdq.hasDerivAt.scomp t (hasDerivAt_turned z.2 t)).deriv, e]
    exact smul_ne_zero (by split <;> norm_num)
      ((deriv_ne_zero_iff hda).2 (p.immersion_arc _ _ ht'))
  have hinj : ∀ z z', ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, γ z s = γ z' t →
      (z' = z ∧ t = s) ∨ (z' = (z.1, !z.2) ∧ t = 1 - s) := fun z z' s hs t ht e => by
    rw [hγ z s hs, hγ z' t ht] at e
    obtain ⟨e₁, e₂⟩ := p.arc_inj _ _ _ (turned_mem_Icc _ hs) _ (turned_mem_Icc _ ht) e
    exact (eq_of_turned_eq e₂).imp (fun e => ⟨Prod.ext e₁.symm e.1, e.2⟩)
      fun e => ⟨Prod.ext e₁.symm e.1, e.2⟩
  have hin : ∀ z, ∀ t ∈ Ioo (0 : ℝ) 1, (γ z t).2 ∈ Ioo (0 : ℝ) 1 := fun z t ht => by
    rw [hγ z t (Ioo_subset_Icc_self ht)]
    exact p.arc_mem _ _ (turned_mem_Ioo _ ht)
  have hmem : ∀ z, γ z 0 ∈ FlatTangle.markedPoints m n := fun z => by
    rw [hγ z 0 h0]
    refine (p.ends _).2 ⟨z.1, ?_⟩
    cases z.2 <;> simp [turned]
  have hends : ∀ x ∈ FlatTangle.markedPoints m n, ∃ z, γ z 0 = x := fun x hx => by
    obtain ⟨i, e | e⟩ := (p.ends x).1 hx
    exacts [⟨(i, false), (hγ _ 0 h0).trans (by simpa [turned] using e)⟩,
      ⟨(i, true), (hγ _ 0 h0).trans (by simpa [turned] using e)⟩]
  have hslope : ∀ z, startSlope (γ z) ≠ 0 := fun z =>
    startSlope_ne_zero (hd z 0) (hup z.1 z.2) (hne z 0 h0)
  refine ⟨Fin p.nA × Bool, inferInstance, γ, fun z => (z.1, !z.2), id,
    { contDiff := hs
      immersed := hne
      rev_ne := fun z => by simp [Prod.ext_iff]
      rev_rev := fun z => by simp
      rev_apply := fun z t => by simp only [γ, turned_not]
      upright := fun z => hup z.1 z.2
      mate_mate := fun z => rfl
      mate_apply := fun z => rfl
      turn := fun z hz => absurd rfl hz
      start_eq := fun z z' e => (hinj z z' 0 h0 0 h0 e).imp And.left fun k => by norm_num at k
      eq_or_eq := fun z z' s hs t ht e => hinj z z' s (Ioo_subset_Icc_self hs) t ht e
      inner := hin
      start_inner := fun z hz => absurd rfl hz
      free := fun z _ => ?_
      bottom := fun u hu => ?_
      top := fun u hu => ?_
      crossing := fun z t ht e => by
        rw [hγ z t ht] at e
        have := p.arc_snd_mem_Icc z.1 (turned_mem_Icc z.2 ht)
        rw [abs_of_nonneg this.1] at e
        linarith [this.2] }, ?_⟩
  · refine (mem_markedPoints.1 (hmem z)).imp (fun k => ⟨k.1, k.2, ?_⟩) fun k => ⟨k.1, k.2, ?_⟩
    · refine lt_of_le_of_ne (deriv_nonneg_of_forall_le (hd z 0).snd fun t ht => ?_) (hslope z).symm
      rw [k.2]
      exact (hin z t ht).1.le
    · refine lt_of_le_of_ne ?_ (hslope z)
      have := deriv_nonneg_of_forall_le (hd z 0).snd.neg fun t ht => by
        simp only [Pi.neg_apply, k.2, neg_le_neg_iff]
        exact (hin z t ht).2.le
      rwa [deriv.neg, neg_nonneg] at this
  · obtain ⟨z, hz⟩ := hends (u, 0) (mem_markedPoints.2 (.inl ⟨hu, rfl⟩))
    exact ⟨z, rfl, hz⟩
  · obtain ⟨z, hz⟩ := hends (u, 1) (mem_markedPoints.2 (.inr ⟨hu, rfl⟩))
    exact ⟨z, rfl, hz⟩
  · refine subset_antisymm (iUnion_subset fun z => ?_) (iUnion_subset fun i => ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨z.1, _, turned_mem_Icc z.2 ht, (hγ z t ht).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact mem_iUnion.2 ⟨(i, false), t, ht, hγ (i, false) t ht⟩

/-- **Webs and flat tangles**: a set is filled by a web of the strip between the levels `0` and `1`
whose free ends are the marked points if and only if it is a flat tangle, each circle of which is
upright somewhere. -/
theorem hasWeb_iff {U : Set (ℝ × ℝ)} : HasWeb (places n) (places m) 0 1 U ↔
    ∃ p : FlatTangleEmbedding m n, p.image = U ∧
      ∀ j, ∃ s₀, ∀ᶠ s in 𝓝 s₀, (p.loop j s).1 = (p.loop j s₀).1 := by
  constructor
  · intro h
    obtain ⟨p, rfl⟩ := isFlatTangle h
    exact ⟨p, rfl, exists_upright p h⟩
  · rintro ⟨p, rfl, hp⟩
    have := (hasWeb_arcs p).beside (hasWeb_loops p hp) (disjoint_left.2 ?_)
    · rwa [union_empty, union_empty] at this
    · intro x hx hx'
      obtain ⟨i, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, s', e⟩ := mem_iUnion.1 hx'
      exact p.arc_ne_loop i j s hs s' e.symm

end Published3.Links.FlatTangleWeb
