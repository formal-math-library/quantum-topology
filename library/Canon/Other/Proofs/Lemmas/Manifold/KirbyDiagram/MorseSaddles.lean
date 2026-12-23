import Canon.Other.Proofs.Lemmas.Manifold.Morse.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BasinChart
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.ZeroIndex
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelConnected

/-!
# A saddle between two minima

For an ordered Morse function on a connected closed manifold of dimension at least three whose
branches into the saddles of index one come from minima, two minima force a saddle of index one
with branches from two different minima: otherwise the minimum met backwards is locally constant
on the connected level above the saddles of index one, which every minimum reaches.

## Main results

* `IsGradientLike.exists_saddle_between_minima`: the saddle.
-/

noncomputable section

open Set Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}
  {φ : ℝ → M → M}

/-- The points coming from a linear zero of index zero form an open set. -/
theorem IsLinearZero.isOpen_setOf_tendsto_atBot {p : M} (h : IsLinearZero X p 0)
    (hφ : IsFlowOf φ X)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M)) :
    IsOpen {x | Tendsto (fun t => φ t x) atBot (𝓝 p)} := by
  obtain ⟨e, he⟩ := h.exists_chart
  obtain ⟨E, hE, -⟩ := he.exists_isBasinMap hφ hX
  exact hE.range_eq ▸ hE.isOpen_range

namespace IsGradientLike

variable [CompactSpace M]

/-- With the saddles of index one below a regular level and the higher indices above it, and
branches into the saddles of index one from minima, two minima are joined through some saddle of
index one. -/
theorem exists_saddle_between_minima [ConnectedSpace M] (hn : 3 ≤ n) (h : IsGradientLike f X)
    (hf : IsMorseFunction (𝓡 n) f) (hφ : IsFlowOf φ X)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 n) f p}) {c : ℝ}
    (hlow : ∀ p i, IsLinearZero X p i → i ≤ 1 → f p < c)
    (hhigh : ∀ p i, IsLinearZero X p i → 2 ≤ i → c < f p)
    (hbr : ∀ x q, IsLinearZero X q 1 → x ≠ q → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      ∃ p, IsLinearZero X p 0 ∧ Tendsto (fun t => φ t x) atBot (𝓝 p))
    {p₁ p₂ : M} (hp₁ : IsLinearZero X p₁ 0) (hp₂ : IsLinearZero X p₂ 0) (h12 : p₁ ≠ p₂) :
    ∃ p p' q x x', IsLinearZero X p 0 ∧ IsLinearZero X p' 0 ∧ IsLinearZero X q 1 ∧ p ≠ p' ∧
      Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 q) ∧
      Tendsto (fun t => φ t x') atBot (𝓝 p') ∧ Tendsto (fun t => φ t x') atTop (𝓝 q) := by
  by_contra hno
  have hsame : ∀ {q x x' p p'}, IsLinearZero X q 1 → IsLinearZero X p 0 → IsLinearZero X p' 0 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
      Tendsto (fun t => φ t x') atBot (𝓝 p') → Tendsto (fun t => φ t x') atTop (𝓝 q) → p = p' :=
    fun hq hp hp' a b a' b' => by_contra fun e => hno ⟨_, _, _, _, _, hp, hp', hq, e, a, b, a', b'⟩
  have hc : ∀ p, IsCriticalPoint (𝓡 n) f p → f p ≠ c := fun p hp => by
    obtain ⟨i, hi⟩ := h.exists_isLinearZero hp
    rcases le_or_gt i 1 with h1 | h1
    exacts [(hlow p i hi h1).ne, (hhigh p i hi h1).ne']
  choose a ha hlim using h.exists_tendsto_atBot hφ hf
  -- the minimum behind a zero of index at most one
  classical
  let σ : M → M := fun z =>
    if hz : ∃ p x, IsLinearZero X z 1 ∧ IsLinearZero X p 0 ∧
        Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 z)
    then hz.choose else z
  have hσ0 : ∀ {z}, IsLinearZero X z 0 → σ z = z := fun {z} hz =>
    dif_neg fun ⟨p, x, h1, _⟩ => zero_ne_one (hz.unique h1)
  have hσ1 : ∀ {z p x}, IsLinearZero X z 1 → IsLinearZero X p 0 →
      Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 z) → σ z = p := by
    intro z p x h1 h0 hb ht
    have hz : ∃ p x, IsLinearZero X z 1 ∧ IsLinearZero X p 0 ∧
        Tendsto (fun t => φ t x) atBot (𝓝 p) ∧ Tendsto (fun t => φ t x) atTop (𝓝 z) :=
      ⟨p, x, h1, h0, hb, ht⟩
    simp only [σ, dif_pos hz]
    obtain ⟨y, -, hp', hyb, hyt⟩ := hz.choose_spec
    exact hsame h1 hp' h0 hyb hyt hb ht
  -- it is locally constant on the level
  have hloc : ∀ x, f x = c → ∀ᶠ y in 𝓝 x, σ (a x) = σ (a y) := fun x hx => by
    obtain ⟨i, hi⟩ := h.exists_isLinearZero (ha x)
    have hax : f (a x) ≤ c := by
      have := (h.monotone_height hφ hf.1 x).le_of_tendsto
        ((hf.1.continuous.tendsto _).comp (hlim x)) 0
      simpa [hφ.map_zero, hx] using this
    have hi1 : i ≤ 1 := not_lt.1 fun h2 => (hhigh _ i hi h2).not_ge hax
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · filter_upwards [(hi.isOpen_setOf_tendsto_atBot hφ h.1).mem_nhds (hlim x)] with y hy
      rw [tendsto_nhds_unique (hlim y) hy]
    -- near a saddle the orbits run back along its branches
    obtain ⟨q, hq⟩ : ∃ q, q = a x := ⟨_, rfl⟩
    rw [← hq] at hi
    obtain ⟨e, he⟩ := hi.exists_chart
    obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset
      (e.open_target.mem_nhds (he.map_center ▸ e.map_source he.mem_source))
    let o : Fin n := ⟨0, by omega⟩
    have ho : ∀ l : Fin n, (l : ℕ) < 1 ↔ l = o := fun l => by simp [o, Fin.ext_iff]
    -- where a point near the saddle is after flowing back to the face of the cube
    let face : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun s u =>
      WithLp.toLp 2 fun l => if l = o then s * (r / 2) else |u o| / (r / 2) * u l
    have hsym : e.symm (0 : EuclideanSpace ℝ (Fin n)) = q := by
      rw [← he.map_center, e.left_inv he.mem_source]
    have hfacebox : ∀ s : ℝ, |s| = 1 → ∀ u : EuclideanSpace ℝ (Fin n), u o = 0 →
        face s u ∈ coordBox r ∧ Tendsto (fun t => φ t (e.symm (face s u))) atTop (𝓝 q) ∧
          e.symm (face s u) ≠ q := fun s hs u hu => by
      have hmem : face s u ∈ coordBox r := fun l => by
        by_cases hl : l = o
        · simp only [face, hl, if_true, abs_mul, hs, one_mul, abs_of_pos (half_pos hr)]
          linarith
        · simp [face, hl, hu, hr.le]
      refine ⟨hmem, (he.tendsto_atTop_iff hφ h.1 hr hsub).2 ⟨0, ?_⟩, fun e' => ?_⟩
      · rw [hφ.map_zero, e.right_inv (hsub hmem)]
        refine ⟨e.map_target (hsub hmem), hmem, fun l hl => ?_⟩
        have hl' : l ≠ o := fun e => by
          rw [e] at hl; simp [morseSign, o] at hl; norm_num at hl
        simp [face, hl', hu]
      · have h1 := congrArg e e'
        rw [e.right_inv (hsub hmem), he.map_center] at h1
        have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v o) h1
        simp [face, hr.ne'] at h2
        simp [h2] at hs
    obtain ⟨t, hts, htb, htz⟩ := (he.tendsto_atBot_iff hφ h.1 (half_pos hr)
      fun u hu => hsub fun l => (hu l).trans (by linarith)).1 (hq ▸ hlim x)
    have htz' : e (φ t x) o = 0 := htz o (by simp [morseSign, o])
    -- nearby points flow back to the basin of the source of a branch
    have hside : ∀ s : ℝ, |s| = 1 → ∀ᶠ y in 𝓝 x,
        Tendsto (fun u => φ u (e.symm (face s (e (φ t y))))) atBot (𝓝 (σ q)) ∧
          face s (e (φ t y)) ∈ coordBox r := fun s hs => by
      obtain ⟨hmem, htop, hne⟩ := hfacebox s hs _ htz'
      obtain ⟨p, hp, hpb⟩ := hbr _ q hi hne htop
      have hcont : ContinuousAt (fun y => face s (e (φ t y))) x := by
        refine ((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun l => ?_)
        have hu : ContinuousAt (fun y => e (φ t y)) x :=
          (e.continuousAt hts).comp (hφ.contMDiff_time t).continuous.continuousAt
        have hcl : ∀ l, Tendsto (fun y => e (φ t y) l) (𝓝 x) (𝓝 (e (φ t x) l)) := fun l =>
          ((EuclideanSpace.proj l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.tendsto _).comp hu
        by_cases hl : l = o
        · simp only [hl, if_true]; exact tendsto_const_nhds
        · simp only [hl, if_false]; exact (((hcl o).abs).div_const _).mul (hcl l)
      rw [hσ1 hi hp hpb htop]
      have hint : face s (e (φ t x)) ∈ interior (coordBox r) := by
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [Metric.ball_mem_nhds _ (half_pos hr)] with v hv l
        have h1 := (PiLp.norm_apply_le (v - face s (e (φ t x))) l).trans
          (mem_ball_iff_norm.1 hv).le
        rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
        have h2 : |face s (e (φ t x)) l| ≤ r / 2 := by
          by_cases hl : l = o
          · simp [face, hl, abs_mul, hs, abs_of_pos (half_pos hr)]
          · simp [face, hl, htz']
            linarith
        have h3 := abs_add_le (v l - face s (e (φ t x)) l) (face s (e (φ t x)) l)
        rw [sub_add_cancel] at h3
        linarith
      filter_upwards [(hcont.tendsto.eventually (isOpen_interior.eventually_mem hint)),
        ((e.continuousAt_symm (hsub hmem)).tendsto.comp hcont.tendsto).eventually
          ((hp.isOpen_setOf_tendsto_atBot hφ h.1).eventually_mem hpb)] with y hy hy'
      exact ⟨hy', interior_subset hy⟩
    have hev : ∀ᶠ y in 𝓝 x, φ t y ∈ e.source ∧ e (φ t y) ∈ coordBox r := by
      refine ((hφ.contMDiff_time t).continuous.tendsto x).eventually
        ((e.open_source.eventually_mem hts).and ((e.continuousAt hts).eventually ?_))
      filter_upwards [Metric.ball_mem_nhds _ (half_pos hr)] with v hv l
      have h1 := (PiLp.norm_apply_le (v - e (φ t x)) l).trans (mem_ball_iff_norm.1 hv).le
      rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
      have h3 := abs_add_le (v l - e (φ t x) l) (e (φ t x) l)
      rw [sub_add_cancel] at h3
      linarith [htb l]
    filter_upwards [hev, hside 1 abs_one, hside (-1) (by simp)] with y hy hyp hym
    rw [← hq]
    set u := e (φ t y) with hu
    by_cases hu0 : u o = 0
    · suffices a y = q by rw [this]
      refine tendsto_nhds_unique (hlim y) ((he.tendsto_atBot_iff hφ h.1 hr hsub).2
        ⟨t, hy.1, hy.2, fun l hl => ?_⟩)
      have : l = o := (ho l).1 (not_le.1 fun hle => by
        simp [morseSign, not_lt.2 hle] at hl; norm_num at hl)
      rw [this]; exact hu0
    · obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u o = s * |u o| := by
        rcases lt_or_gt_of_ne hu0 with h' | h'
        exacts [⟨-1, .inr rfl, by rw [abs_of_neg h']; ring⟩, ⟨1, .inl rfl, by
          rw [abs_of_pos h']; ring⟩]
      have habs : 0 < |u o| := abs_pos.2 hu0
      have hlin : linFlow 1 (-Real.log (r / 2 / |u o|)) u = face s u := by
        ext l
        by_cases hl : l = o
        · subst hl
          simp only [linFlow_apply, morseSign, face, o, zero_lt_one, if_true, neg_mul, one_mul,
            neg_neg, Real.exp_log (div_pos (half_pos hr) habs)]
          calc r / 2 / |u o| * u o = r / 2 / |u o| * (s * |u o|) := by rw [← hsu]
            _ = s * (r / 2) := by field_simp
        · simp [morseSign, face, hl, mt (ho l).1 hl, Real.exp_neg,
            Real.exp_log (div_pos (half_pos hr) habs)]
      have hmem : face s u ∈ coordBox r ∧
          Tendsto (fun w => φ w (e.symm (face s u))) atBot (𝓝 (σ q)) := by
        rcases hs with rfl | rfl
        exacts [⟨hyp.2, hyp.1⟩, ⟨hym.2, hym.1⟩]
      have hflow := he.flow_eq hφ h.1 hsub hy.1 hy.2 (t := -Real.log (r / 2 / |u o|))
        (hlin ▸ hmem.1)
      rw [hlin] at hflow
      have hlim' := hmem.2
      rw [← hflow] at hlim'
      have e1 := tendsto_nhds_unique (hlim y)
        ((hφ.tendsto_atBot_iff_flow _).1 ((hφ.tendsto_atBot_iff_flow _).1 hlim'))
      have h0 : IsLinearZero X (σ q) 0 := by
        obtain ⟨hm, htop, hne⟩ := hfacebox 1 abs_one 0 rfl
        obtain ⟨p, hp, hpb⟩ := hbr _ q hi hne htop
        rwa [hσ1 hi hp hpb htop]
      rw [e1, hσ0 h0]
  -- every minimum reaches the level
  have hreach : ∀ p, IsLinearZero X p 0 → ∃ x, f x = c ∧ a x = p := fun p hp => by
    have hne : ({x | Tendsto (fun t => φ t x) atBot (𝓝 p)} : Set M).Nonempty :=
      ⟨p, by simp [hφ.eq_self_of_field_eq_zero h.1 hp.field_eq_zero]⟩
    obtain ⟨x, hx, m, hm, hxm⟩ := (h.neg.dense_setOf_tendsto_atBot_zero hf.neg hφ.reverse
      ).inter_open_nonempty _ (hp.isOpen_setOf_tendsto_atBot hφ h.1) hne
    have hxm' : Tendsto (fun t => φ t x) atTop (𝓝 m) := by
      simpa [Function.comp_def] using hxm.comp tendsto_neg_atTop_atBot
    have hmn : IsLinearZero X m n := by simpa using hm.neg
    have h1 : ∀ᶠ t in atBot, f (φ t x) < c :=
      ((hf.1.continuous.tendsto p).comp hx).eventually
        (eventually_lt_nhds (hlow p 0 hp zero_le_one))
    have h2 : ∀ᶠ t in atTop, c < f (φ t x) :=
      ((hf.1.continuous.tendsto m).comp hxm').eventually
        (eventually_gt_nhds (hhigh m n hmn (by omega)))
    obtain ⟨t₁, ht₁⟩ := h1.exists
    obtain ⟨t₂, ht₂⟩ := h2.exists
    obtain ⟨t, ht⟩ := intermediate_value_univ t₁ t₂ (f := fun t => f (φ t x))
      (hf.1.continuous.comp (hφ.continuous.comp (continuous_id.prodMk continuous_const)))
      ⟨ht₁.le, ht₂.le⟩
    exact ⟨φ t x, ht, tendsto_nhds_unique ((hφ.tendsto_atBot_iff_flow _).1 (hlim _)) hx⟩
  have hlevel := h.isPreconnected_level hφ hf.1 hc hinj hf.finite_setOf_isCriticalPoint
    (fun x => (isClosed_Icc.preimage hf.1.continuous).isCompact)
    (fun p i χ hχ hp => ?_) fun p i χ hχ hp => ?_
  · obtain ⟨x₁, hx₁, e₁⟩ := hreach p₁ hp₁
    obtain ⟨x₂, hx₂, e₂⟩ := hreach p₂ hp₂
    refine h12 ?_
    rw [← hσ0 hp₁, ← hσ0 hp₂, ← e₁, ← e₂]
    exact hlevel.induction₂ (fun u v => σ (a u) = σ (a v))
      (fun u hu => nhdsWithin_le_nhds (hloc u hu)) (fun u v w _ _ _ h1 h2 => h1.trans h2)
      (fun u v _ _ h1 => h1.symm) hx₁ hx₂
  all_goals
    have hcr := (hχ.isNondegenerateCriticalPoint
      (hf.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))).2.2.1
    have hz := h.isLinearZero_of_hasMorseIndex hcr (i := min i n) ⟨min_le_right _ _, χ, hχ.1,
      hχ.2.1, hχ.2.2.1, fun w hw => by simpa only [morseSign_min] using hχ.2.2.2 w hw⟩
  · by_contra hi
    exact (hhigh p _ hz (by omega)).not_gt hp
  · by_contra hi
    exact (hlow p _ hz (by omega)).not_gt hp

end IsGradientLike

end Canon

end
