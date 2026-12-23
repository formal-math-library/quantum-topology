/-
An oriented one-manifold from curves through its points, and its ends.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.BoundaryCount
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Curves as charts, half-lines as ends

Through each point of a Hausdorff space let a curve fill a neighbourhood.  The inverses of the
curves are charts in the line, which preserve the order as soon as each curve runs, at the points
near its centre, into the positive half of the curve there.  Half-lines which leave every compact
set and have compact complement of their far parts then form an end system.

## Main results

* `FarTopology.InstantonClosed.exists_curveAtlas`: the oriented atlas of the curves.
* `FarTopology.InstantonClosed.exists_curveAtlas_of_readings`: the same from a reading at each
  point, as a bordering functional gives it.
* `FarTopology.InstantonClosed.exists_isEndSystem`: the end system of the half-lines.
* `FarTopology.InstantonClosed.isCompact_compl_of_subseq`: the compactness they ask, from
  sequences.
* `FarTopology.InstantonClosed.sum_eq_zero_of_halfLines`: so their signs add up to zero.
* `FarTopology.InstantonClosed.tendsto_pathSpace_iff`: convergence of paths on a compact space.
-/

open Set Filter Topology TopologicalSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The inverse of a curve which fills a neighbourhood of its centre is a chart there. -/
theorem exists_curveChart {G : ℝ → X} {x : X} {δ : ℝ} (hδ : 0 < δ)
    (hc : ContinuousOn G (Icc (-1) 1)) (hi : InjOn G (Icc (-1) 1)) (h0 : G 0 = x)
    (hn : ∀ ε, 0 < ε → ε ≤ 1 → G '' Ioo (-ε) ε ∈ 𝓝 x) :
    ∃ φ : OpenPartialHomeomorph X ℝ, x ∈ φ.source ∧ φ x = 0 ∧ φ.target ⊆ Ioo (-δ) δ ∧
      φ.target ⊆ Ioo (-1) 1 ∧ ∀ t, φ.symm t = G t := by
  set ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  set A := Icc (-1 : ℝ) 1
  have hsub : Ioo (-ε) ε ⊆ A := fun t ht =>
    ⟨by linarith [ht.1, min_le_right δ 1], by linarith [ht.2, min_le_right δ 1]⟩
  set V := interior (G '' Ioo (-ε) ε)
  have hxV : x ∈ V := mem_interior_iff_mem_nhds.2 (hn ε hε (min_le_right _ _))
  have hinv : ∀ t ∈ A, Function.invFunOn G A (G t) = t := fun t ht => hi.leftInvOn_invFunOn ht
  let φ : OpenPartialHomeomorph X ℝ :=
    { toFun := Function.invFunOn G A
      invFun := G
      source := V
      target := Ioo (-ε) ε ∩ G ⁻¹' V
      map_source' := fun y hy => by
        obtain ⟨t, ht, rfl⟩ := interior_subset hy
        rw [hinv t (hsub ht)]
        exact ⟨ht, hy⟩
      map_target' := fun t ht => ht.2
      left_inv' := fun y hy => by
        obtain ⟨t, ht, rfl⟩ := interior_subset hy
        rw [hinv t (hsub ht)]
      right_inv' := fun t ht => hinv t (hsub ht.1)
      open_source := isOpen_interior
      open_target := (hc.mono hsub).isOpen_inter_preimage isOpen_Ioo isOpen_interior
      continuousOn_toFun := by
        refine ContinuousOn.mono (s := G '' A) ?_ (interior_subset.trans (image_mono hsub))
        refine continuousOn_iff_isClosed.2 fun C hC => ⟨G '' (A ∩ C),
          ((isCompact_Icc.inter_right hC).image_of_continuousOn
            (hc.mono inter_subset_left)).isClosed, ?_⟩
        ext y
        constructor
        · rintro ⟨hy, t, ht, rfl⟩
          rw [mem_preimage, hinv t ht] at hy
          exact ⟨mem_image_of_mem _ ⟨ht, hy⟩, mem_image_of_mem _ ht⟩
        · rintro ⟨⟨t, ⟨ht, htC⟩, rfl⟩, -⟩
          exact ⟨by rwa [mem_preimage, hinv t ht], mem_image_of_mem _ ht⟩
      continuousOn_invFun := hc.mono fun t ht => hsub ht.1 }
  have hzero : (0 : ℝ) ∈ A := hsub ⟨neg_lt_zero.2 hε, hε⟩
  refine ⟨φ, hxV, ?_, fun t ht => ?_,
    fun t ht => ?_, fun t => rfl⟩
  · show Function.invFunOn G A x = 0
    rw [← h0]
    exact hinv 0 hzero
  all_goals
    have h1 := ht.1.1; have h2 := ht.1.2
    exact ⟨by linarith [min_le_left δ 1, min_le_right δ 1],
      by linarith [min_le_left δ 1, min_le_right δ 1]⟩

/-- **The oriented atlas of the curves.**  If at the points `t` near `0` the curve of `x` runs on
into the positive half of the curve of `G x t`, the inverses of the curves are charts whose
changes preserve the order, increasing into the positive halves. -/
theorem exists_curveAtlas (G : X → ℝ → X) (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1))
    (hi : ∀ x, InjOn (G x) (Icc (-1) 1)) (h0 : ∀ x, G x 0 = x)
    (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hor : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), G x (t + h) ∈ G (G x t) '' Ioc 0 1) :
    ∃ φ : X → OpenPartialHomeomorph X ℝ, IsOrientedAtlas φ ∧
      ∀ x, x ∈ (φ x).source ∧ φ x x = 0 ∧ (φ x).target ⊆ Ioo (-1) 1 ∧
        ∀ t, (φ x).symm t = G x t := by
  have hδ : ∀ x, ∃ δ > 0, ∀ t ∈ Ioo (-δ) δ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      G x (t + h) ∈ G (G x t) '' Ioc 0 1 := fun x => by
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hor x)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hball
    exact ⟨δ, hδ, fun t ht => hball ht⟩
  choose δ hδ0 hδ using hδ
  choose φ hxs hx0 htδ ht1 hsymm using fun x =>
    exists_curveChart (hδ0 x) (hc x) (hi x) (h0 x) (hn x)
  refine ⟨φ, ⟨fun x => ⟨x, hxs x⟩, fun k l z hk hl => ?_⟩,
    fun x => ⟨hxs x, hx0 x, ht1 x, hsymm x⟩⟩
  -- near `z` every chart increases with the chart of `z`
  have key : ∀ k, z ∈ (φ k).source → ∀ᶠ w in 𝓝 z, φ k z < φ k w ↔ 0 < φ z w := by
    intro k hk
    set t := φ k z with ht
    have htt : t ∈ (φ k).target := (φ k).map_source hk
    have hGt : G k t = z := by rw [← hsymm, (φ k).left_inv hk]
    have hback : Tendsto (φ k).symm (𝓝 t) (𝓝 z) := by
      have h := ((φ k).continuousAt_symm htt).tendsto
      rwa [hsymm, hGt] at h
    obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
      (Filter.Eventually.and (p := fun s => s ∈ (φ k).target) ((φ k).open_target.mem_nhds htt)
        (hback.eventually ((φ z).open_source.mem_nhds (hxs z))))
    have hI : ∀ s ∈ Icc (t - η / 2) (t + η / 2),
        s ∈ (φ k).target ∧ (φ k).symm s ∈ (φ z).source := fun s hs => hball (by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    set f := fun s => φ z ((φ k).symm s) with hf
    have hf0 : f t = 0 := by simp [hf, hsymm, hGt, hx0]
    have hfc : ContinuousOn f (Icc (t - η / 2) (t + η / 2)) :=
      (φ z).continuousOn.comp ((φ k).continuousOn_symm.mono fun s hs => (hI s hs).1)
        fun s hs => (hI s hs).2
    have hfi : InjOn f (Icc (t - η / 2) (t + η / 2)) := fun a ha b hb hab =>
      (φ k).symm.injOn (hI a ha).1 (hI b hb).1 ((φ z).injOn (hI a ha).2 (hI b hb).2 hab)
    -- the positive step has positive image, so `f` increases
    have hpos := (hδ k t (htδ k htt)).and (p := fun h => G k (t + h) ∈ G (G k t) '' Ioc 0 1)
      (Ioo_mem_nhdsGT (show (0 : ℝ) < η / 2 by linarith))
    obtain ⟨h, ⟨u, hu, hux⟩, hh0, hh1⟩ := hpos.exists
    rw [hGt] at hux
    have hth : t + h ∈ Icc (t - η / 2) (t + η / 2) := ⟨by linarith, by linarith⟩
    have hfh : 0 < f (t + h) := by
      have e : f (t + h) = φ z (G z u) := by simp [hf, hsymm, ← hux]
      have hsrc : G z u ∈ (φ z).source := by rw [hux, ← hsymm]; exact (hI _ hth).2
      have htar := (φ z).map_source hsrc
      rw [e]
      have hu' : u ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
      have hmem : φ z (G z u) ∈ Icc (-1 : ℝ) 1 := Ioo_subset_Icc_self (ht1 z htar)
      have := hi z hmem hu' (by rw [← hsymm, (φ z).left_inv hsrc])
      rw [this]
      exact hu.1
    have hmono : StrictMonoOn f (Icc (t - η / 2) (t + η / 2)) := by
      have hle : t - η / 2 ≤ t + η / 2 := by linarith
      rcases le_total (f (t - η / 2)) (f (t + η / 2)) with hle' | hle'
      · exact hfc.strictMonoOn_of_injOn_Icc hle hle' hfi
      · have hanti := hfc.strictAntiOn_of_injOn_Icc hle hle' hfi
        have := hanti ⟨by linarith, by linarith⟩ hth (lt_add_of_pos_right t hh0)
        linarith
    filter_upwards [(φ k).open_source.mem_nhds hk, ((φ k).continuousAt hk).eventually
      (Ioo_mem_nhds (show t - η / 2 < t by linarith) (show t < t + η / 2 by linarith))]
      with w hw hwI
    have hfw : f (φ k w) = φ z w := by simp [hf, (φ k).left_inv hw]
    rw [← hfw, ← hf0]
    exact (hmono.lt_iff_lt ⟨by linarith, by linarith⟩ (Ioo_subset_Icc_self hwI)).symm
  filter_upwards [key k hk, key l hl] with w hw hw'
  exact hw.trans hw'.symm

/-- **The atlas of curves with readings.**  Let a function `g x` have along the curve of `x` the
sign of the parameter, and let the reading of each point near `x` on that curve increase along it.
Then the curves give an oriented atlas in which the chart of `x` has near `x` the sign of `g x`. -/
theorem exists_curveAtlas_of_readings (G : X → ℝ → X) (g : X → X → ℝ)
    (hc : ∀ x, ContinuousOn (G x) (Icc (-1) 1)) (hi : ∀ x, InjOn (G x) (Icc (-1) 1))
    (h0 : ∀ x, G x 0 = x) (hn : ∀ x ε, 0 < ε → ε ≤ 1 → G x '' Ioo (-ε) ε ∈ 𝓝 x)
    (hg : ∀ x, ∀ u ∈ Icc (-1 : ℝ) 1, (0 < g x (G x u) ↔ 0 < u) ∧ (g x (G x u) < 0 ↔ u < 0))
    (hinc : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < g (G x t) (G x (t + h))) :
    ∃ φ : X → OpenPartialHomeomorph X ℝ, IsOrientedAtlas φ ∧ ∀ x, x ∈ (φ x).source ∧
      φ x x = 0 ∧ ∀ᶠ w in 𝓝 x, (0 < φ x w ↔ 0 < g x w) ∧ (φ x w < 0 ↔ g x w < 0) := by
  have hor : ∀ x, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ),
      G x (t + h) ∈ G (G x t) '' Ioc 0 1 := by
    intro x
    filter_upwards [hinc x, Ioo_mem_nhds (neg_lt_zero.2 one_pos) (one_pos (α := ℝ))] with t ht htI
    have hcont : Tendsto (fun h => G x (t + h)) (𝓝[>] (0 : ℝ)) (𝓝 (G x t)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have h := (hc x).continuousAt (Icc_mem_nhds htI.1 htI.2)
      rw [ContinuousAt] at h
      exact h.comp (by simpa using ((continuous_const_add t).tendsto 0))
    filter_upwards [ht, hcont.eventually (hn (G x t) 1 one_pos le_rfl)] with h hh hmem
    obtain ⟨u, hu, hue⟩ := hmem
    exact ⟨u, ⟨((hg _ u (Ioo_subset_Icc_self hu)).1).1 (hue ▸ hh), hu.2.le⟩, hue⟩
  obtain ⟨φ, hφ, hcharts⟩ := exists_curveAtlas G hc hi h0 hn hor
  refine ⟨φ, hφ, fun x => ⟨(hcharts x).1, (hcharts x).2.1, ?_⟩⟩
  filter_upwards [(φ x).open_source.mem_nhds (hcharts x).1] with w hw
  have h1 := (hcharts x).2.2.1 ((φ x).map_source hw)
  have h2 := hg x _ (Ioo_subset_Icc_self h1)
  rw [← (hcharts x).2.2.2, (φ x).left_inv hw] at h2
  exact ⟨h2.1.symm, h2.2.symm⟩

omit [T2Space X] in
/-- A chart makes an injective curve strictly monotone near each time. -/
theorem exists_monotone_interval {e : ℝ → X} {T₀ t : ℝ} (hc : ContinuousOn e (Ici T₀))
    (hi : InjOn e (Ici T₀)) (ht : T₀ < t) (φ : OpenPartialHomeomorph X ℝ) (hφ : e t ∈ φ.source) :
    ∃ η > 0, Icc (t - η) (t + η) ⊆ Ioi T₀ ∧ MapsTo e (Icc (t - η) (t + η)) φ.source ∧
      (StrictMonoOn (fun s => φ (e s)) (Icc (t - η) (t + η)) ∨
        StrictAntiOn (fun s => φ (e s)) (Icc (t - η) (t + η))) ∧
      e '' Ioo (t - η) (t + η) ∈ 𝓝 (e t) := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.Eventually.and (p := fun s => s ∈ Ioi T₀) (Ioi_mem_nhds ht)
      ((hc.continuousAt (Ici_mem_nhds ht)).eventually (φ.open_source.mem_nhds hφ)))
  set a := t - η / 2 with ha
  set b := t + η / 2 with hb
  have hI : ∀ s ∈ Icc a b, s ∈ Ioi T₀ ∧ e s ∈ φ.source := fun s hs => hball (by
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  set f := fun s => φ (e s) with hf
  have hfc : ContinuousOn f (Icc a b) := φ.continuousOn.comp
    (hc.mono fun s hs => Ioi_subset_Ici_self (hI s hs).1) fun s hs => (hI s hs).2
  have hfi : InjOn f (Icc a b) := fun p hp q hq hpq => hi (Ioi_subset_Ici_self (hI p hp).1)
    (Ioi_subset_Ici_self (hI q hq).1) (φ.injOn (hI p hp).2 (hI q hq).2 hpq)
  have hab : a ≤ b := by linarith
  have hat : t ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hnear : ∀ p q, p < f t → f t < q → Ioo p q ⊆ f '' Ioo a b → e '' Ioo a b ∈ 𝓝 (e t) := by
    intro p q hp hq hsub
    filter_upwards [φ.open_source.mem_nhds hφ,
      (φ.continuousAt hφ).eventually (Ioo_mem_nhds hp hq)] with y hy hyI
    obtain ⟨s, hs, hse⟩ := hsub hyI
    exact ⟨s, hs, φ.injOn (hI s (Ioo_subset_Icc_self hs)).2 hy hse⟩
  refine ⟨η / 2, by linarith, fun s hs => (hI s hs).1, fun s hs => (hI s hs).2, ?_⟩
  rcases le_total (f a) (f b) with hle | hle
  · have hm := hfc.strictMonoOn_of_injOn_Icc hab hle hfi
    exact ⟨.inl hm, hnear _ _ (hm (left_mem_Icc.2 hab) hat (by linarith))
      (hm hat (right_mem_Icc.2 hab) (by linarith)) (intermediate_value_Ioo hab hfc)⟩
  · have hm := hfc.strictAntiOn_of_injOn_Icc hab hle hfi
    exact ⟨.inr hm, hnear _ _ (hm hat (right_mem_Icc.2 hab) (by linarith))
      (hm (left_mem_Icc.2 hab) hat (by linarith)) (intermediate_value_Ioo' hab hfc)⟩

omit [T2Space X] in
/-- The direction of a half-line in an oriented atlas does not change along it. -/
theorem eventually_direction {ι : Type*} {φ : ι → OpenPartialHomeomorph X ℝ}
    (hφ : IsOrientedAtlas φ) {e : ℝ → X} {T₀ : ℝ} (hc : ContinuousOn e (Ici T₀))
    (hi : InjOn e (Ici T₀)) {σ : ℤ} {t₁ : ℝ} (ht₁ : T₀ < t₁) {k₁ : ι}
    (hk₁ : e t₁ ∈ (φ k₁).source) (hsign : ∀ᶠ s in 𝓝[>] t₁,
      σ = 1 ∧ φ k₁ (e t₁) < φ k₁ (e s) ∨ σ = -1 ∧ φ k₁ (e s) < φ k₁ (e t₁))
    {t : ℝ} (ht : T₀ < t) {k : ι} (hk : e t ∈ (φ k).source) :
    ∀ᶠ s in 𝓝[>] t, σ = 1 ∧ φ k (e t) < φ k (e s) ∨ σ = -1 ∧ φ k (e s) < φ k (e t) := by
  classical
  let up : ℝ → Prop := fun t => ∀ k, e t ∈ (φ k).source → ∀ᶠ s in 𝓝[>] t, φ k (e t) < φ k (e s)
  let down : ℝ → Prop := fun t => ∀ k, e t ∈ (φ k).source → ∀ᶠ s in 𝓝[>] t, φ k (e s) < φ k (e t)
  -- near each time one direction holds throughout
  have hloc : ∀ u, T₀ < u → (∀ᶠ s in 𝓝 u, up s) ∨ ∀ᶠ s in 𝓝 u, down s := by
    intro u hu
    obtain ⟨k, hk⟩ := hφ.1 (e u)
    obtain ⟨η, hη, hsub, hmaps, hmono, -⟩ := exists_monotone_interval hc hi hu (φ k) hk
    have hnhds := Ioo_mem_nhds (show u - η < u by linarith) (show u < u + η by linarith)
    -- the order of `k` is the order of every chart
    have hcmp : ∀ s ∈ Ioo (u - η) (u + η), ∀ l, e s ∈ (φ l).source → ∀ᶠ r in 𝓝[>] s,
        r ∈ Icc (u - η) (u + η) ∧ s < r ∧ (φ k (e s) < φ k (e r) ↔ φ l (e s) < φ l (e r)) ∧
          φ l (e r) ≠ φ l (e s) := by
      intro s hs l hl
      have hsT : T₀ < s := hsub (Ioo_subset_Icc_self hs)
      have hcs : Tendsto e (𝓝[>] s) (𝓝 (e s)) :=
        (hc.continuousAt (Ici_mem_nhds hsT)).tendsto.mono_left nhdsWithin_le_nhds
      filter_upwards [hcs.eventually (hφ.2 k l _ (hmaps (Ioo_subset_Icc_self hs)) hl),
        hcs.eventually ((φ l).open_source.mem_nhds hl),
        Ioo_mem_nhdsGT hs.2] with r hr hrl hrI
      refine ⟨⟨by linarith [hs.1, hrI.1], hrI.2.le⟩, hrI.1, hr, fun heq => ?_⟩
      exact hrI.1.ne' (hi (hsT.trans hrI.1).le hsT.le ((φ l).injOn hrl hl heq))
    rcases hmono with hm | hm
    · refine .inl (mem_of_superset hnhds fun s hs l hl => ?_)
      filter_upwards [hcmp s hs l hl] with r ⟨hr, hlt, hiff, _⟩
      exact hiff.1 (hm (Ioo_subset_Icc_self hs) hr hlt)
    · refine .inr (mem_of_superset hnhds fun s hs l hl => ?_)
      filter_upwards [hcmp s hs l hl] with r ⟨hr, hlt, hiff, hne⟩
      exact lt_of_le_of_ne (not_lt.1 fun h => lt_asymm (hiff.2 h)
        (hm (Ioo_subset_Icc_self hs) hr hlt)) hne
  have hexcl : ∀ u, up u → ¬down u := fun u hu hd => by
    obtain ⟨k, hk⟩ := hφ.1 (e u)
    obtain ⟨s, h1, h2⟩ := ((hu k hk).and (hd k hk)).exists
    exact lt_asymm h1 h2
  have hconn : ∀ {P Q : ℝ → Prop}, (∀ u, T₀ < u → (∀ᶠ s in 𝓝 u, P s) ∨ ∀ᶠ s in 𝓝 u, Q s) →
      (∀ u, P u → ¬Q u) → P t₁ → P t := by
    intro P Q hor hex hP
    set A := {u | T₀ < u ∧ P u} with hA
    have hPne : ∀ u, T₀ < u → P u → ∀ᶠ s in 𝓝 u, P s := fun u hu hPu =>
      (hor u hu).resolve_right fun h => hex u hPu h.self_of_nhds
    have hAo : IsOpen A := isOpen_iff_mem_nhds.2 fun u hu =>
      Filter.Eventually.and (p := fun s => T₀ < s) (q := P) (Ioi_mem_nhds hu.1) (hPne u hu.1 hu.2)
    have := (isPreconnected_Ioi (a := T₀)).subset_of_closure_inter_subset hAo ⟨t₁, ht₁, ht₁, hP⟩
      fun u hu => ⟨hu.2, ((hor u hu.2).resolve_right fun h => by
        obtain ⟨s, hs1, hs2⟩ := mem_closure_iff_nhds.1 hu.1 _ h
        exact hex s hs2.2 hs1).self_of_nhds⟩
    exact (this ht).2
  obtain ⟨s, hs⟩ := hsign.exists
  rcases hs with ⟨hσ, -⟩ | ⟨hσ, -⟩
  · have hup : up t₁ := by
      rcases hloc t₁ ht₁ with h | h
      · exact h.self_of_nhds
      · obtain ⟨r, h1, h2⟩ := (hsign.and (h.self_of_nhds k₁ hk₁)).exists
        exact absurd h1 (by rintro (⟨-, h3⟩ | ⟨h3, -⟩); exacts [lt_asymm h3 h2, by omega])
    exact (hconn hloc hexcl hup k hk).mono fun r hr => .inl ⟨hσ, hr⟩
  · have hdown : down t₁ := by
      rcases hloc t₁ ht₁ with h | h
      · obtain ⟨r, h1, h2⟩ := (hsign.and (h.self_of_nhds k₁ hk₁)).exists
        exact absurd h1 (by rintro (⟨h3, -⟩ | ⟨-, h3⟩); exacts [by omega, lt_asymm h3 h2])
      · exact h.self_of_nhds
    exact (hconn (P := down) (Q := up) (fun u hu => (hloc u hu).symm)
      (fun u hd hu => hexcl u hu hd) hdown k hk).mono fun r hr => .inr ⟨hσ, hr⟩

/-- **The end system of half-lines.**  Finitely many injective half-lines which leave every
compact set, are disjoint far out and have compact complement of their far parts are, from a late
time on, an end system, with the sign read in one chart at one time. -/
theorem exists_isEndSystem {ι E : Type*} [Finite E] {φ : ι → OpenPartialHomeomorph X ℝ}
    (hφ : IsOrientedAtlas φ) (e : E → ℝ → X) (σ : E → ℤ) (T₀ : ℝ)
    (hc : ∀ i, ContinuousOn (e i) (Ici T₀)) (hi : ∀ i, InjOn (e i) (Ici T₀))
    (hleave : ∀ i, ∀ K, IsCompact K → ∀ᶠ t in atTop, e i t ∉ K)
    (hdisj : Pairwise fun i j => ∃ T, Disjoint (e i '' Ici T) (e j '' Ici T))
    (hcpt : ∀ T, T₀ ≤ T → IsCompact (⋃ i, e i '' Ioi T)ᶜ)
    (hsign : ∀ i, ∃ t > T₀, ∃ k, e i t ∈ (φ k).source ∧ ∀ᶠ s in 𝓝[>] t,
      σ i = 1 ∧ φ k (e i t) < φ k (e i s) ∨ σ i = -1 ∧ φ k (e i s) < φ k (e i t)) :
    ∃ T > T₀, IsEndSystem φ (fun i s => e i (T + s)) σ := by
  classical
  have hD : ∀ p : E × E, ∃ T, p.1 ≠ p.2 → Disjoint (e p.1 '' Ici T) (e p.2 '' Ici T) := fun p => by
    by_cases h : p.1 = p.2
    · exact ⟨0, fun hne => absurd h hne⟩
    · obtain ⟨T, hT⟩ := hdisj h
      exact ⟨T, fun _ => hT⟩
  choose τ hτ using hD
  obtain ⟨B, hB⟩ := (Set.finite_range τ).bddAbove
  set T := max B (T₀ + 1) with hT
  have hT0 : T₀ < T := lt_of_lt_of_le (lt_add_one T₀) (le_max_right _ _)
  have himage : ∀ i (S : Set ℝ), (fun s => e i (T + s)) '' S = e i '' ((T + ·) '' S) := fun i S =>
    (image_image (e i) (T + ·) S).symm
  have h1 : (T + ·) '' Ici (0 : ℝ) = Ici T := by simp
  have h2 : (T + ·) '' Ioi (0 : ℝ) = Ioi T := by simp
  have hcomp : ∀ y : X, ∃ K, IsCompact K ∧ K ∈ 𝓝 y := fun y => by
    obtain ⟨k, hk⟩ := hφ.1 y
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((φ k).open_target.mem_nhds ((φ k).map_source hk))
    refine ⟨(φ k).symm '' Metric.closedBall (φ k y) ε,
      (isCompact_closedBall _ _).image_of_continuousOn
      ((φ k).continuousOn_symm.mono hsub), mem_of_superset
        (((φ k).isOpen_image_symm_of_subset_target Metric.isOpen_ball
          (Metric.ball_subset_closedBall.trans hsub)).mem_nhds
            ⟨φ k y, Metric.mem_ball_self hε, (φ k).left_inv hk⟩)
        (image_mono Metric.ball_subset_closedBall)⟩
  refine ⟨T, hT0, fun i => ?_, fun i => ?_, fun i j hij => ?_, ?_, fun i k hk => ?_⟩
  · have hcont : Continuous ((Ici (0 : ℝ)).domRestrict fun s => e i (T + s)) :=
      continuousOn_iff_continuous_domRestrict.1 ((hc i).comp (by fun_prop) fun s hs =>
        mem_Ici.2 (by linarith [mem_Ici.1 hs]))
    refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont (fun a b hab => ?_)
      fun C hC => ?_
    · exact Subtype.ext (add_left_cancel (hi i (mem_Ici.2 (by linarith [mem_Ici.1 a.2]))
        (mem_Ici.2 (by linarith [mem_Ici.1 b.2])) hab))
    · refine isClosed_iff_nhds.2 fun y hy => ?_
      obtain ⟨K, hK, hKy⟩ := hcomp y
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hleave i K hK)
      have hcl : IsClosed ((Ici (0 : ℝ)).domRestrict (fun s => e i (T + s)) ''
          (C ∩ {s | (s : ℝ) ∈ Icc 0 (M - T)})) := by
        refine (IsCompact.image ?_ hcont).isClosed
        refine IsCompact.inter_left ?_ hC
        exact (isClosed_Ici.isClosedEmbedding_subtypeVal).isCompact_preimage isCompact_Icc
      refine image_mono inter_subset_left (hcl.closure_eq ▸ mem_closure_iff_nhds.2 fun U hU => ?_)
      obtain ⟨z, ⟨hzU, hzK⟩, s, hsC, rfl⟩ := hy (U ∩ K) (inter_mem hU hKy)
      refine ⟨_, hzU, s, ⟨hsC, s.2, ?_⟩, rfl⟩
      by_contra hlt
      exact hM (T + s) (by linarith [not_le.1 hlt]) hzK
  · rw [himage, h2, isOpen_iff_mem_nhds]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := hφ.1 (e i t)
    have hTi : T₀ ≤ T := hT0.le
    obtain ⟨η, -, hsub, -, -, hn⟩ := exists_monotone_interval ((hc i).mono (Ici_subset_Ici.2 hTi))
      ((hi i).mono (Ici_subset_Ici.2 hTi)) ht (φ k) hk
    exact mem_of_superset hn (image_mono (Ioo_subset_Icc_self.trans hsub))
  · simp only [himage, h1]
    have hb : τ (i, j) ≤ T := (hB (mem_range_self _)).trans (le_max_left _ _)
    exact (hτ (i, j) hij).mono (image_mono (Ici_subset_Ici.2 hb)) (image_mono (Ici_subset_Ici.2 hb))
  · simpa only [himage, h2] using hcpt T hT0.le
  · obtain ⟨t₁, ht₁, k₁, hk₁, hs₁⟩ := hsign i
    have ht : Tendsto (fun s : ℝ => T + s) (𝓝[>] 0) (𝓝[>] T) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun s hs => ?_⟩
      · simpa using ((continuous_const_add T).tendsto 0).mono_left nhdsWithin_le_nhds
      · exact mem_Ioi.2 (by linarith [mem_Ioi.1 hs])
    simpa using ht.eventually (eventually_direction hφ (hc i) (hi i) ht₁ hk₁ hs₁ hT0
      (k := k) (by simpa using hk))

omit [T2Space X] in
/-- In a metrisable space, half-lines of an oriented atlas have compact complement of their far
parts if each sequence has a subsequence which converges or goes out along them. -/
theorem isCompact_compl_of_subseq [MetrizableSpace X] {ι E : Type*}
    {φ : ι → OpenPartialHomeomorph X ℝ} (hφ : IsOrientedAtlas φ) (e : E → ℝ → X) (T₀ : ℝ)
    (hc : ∀ i, ContinuousOn (e i) (Ici T₀)) (hi : ∀ i, InjOn (e i) (Ici T₀))
    (hseq : ∀ u : ℕ → X, ∃ r : ℕ → ℕ, StrictMono r ∧ ((∃ x, Tendsto (u ∘ r) atTop (𝓝 x)) ∨
      ∀ T, T₀ ≤ T → ∀ᶠ n in atTop, u (r n) ∈ ⋃ i, e i '' Ioi T))
    (T : ℝ) (hT : T₀ ≤ T) : IsCompact (⋃ i, e i '' Ioi T)ᶜ := by
  let _ := TopologicalSpace.metrizableSpaceMetric X
  have hopen : IsOpen (⋃ i, e i '' Ioi T) := isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, hk⟩ := hφ.1 (e i t)
    obtain ⟨η, -, hsub, -, -, hn⟩ := exists_monotone_interval ((hc i).mono (Ici_subset_Ici.2 hT))
      ((hi i).mono (Ici_subset_Ici.2 hT)) ht (φ k) hk
    exact mem_of_superset hn (image_mono (Ioo_subset_Icc_self.trans hsub))
  refine isCompact_iff_isSeqCompact.2 fun u hu => ?_
  obtain ⟨r, hr, ⟨x, hx⟩ | hout⟩ := hseq u
  · exact ⟨x, hopen.isClosed_compl.mem_of_tendsto hx (.of_forall fun n => hu (r n)), r, hr, hx⟩
  · obtain ⟨n, hn⟩ := (hout T hT).exists
    exact absurd hn (hu (r n))

/-- The signs of half-line ends of a space of curves add up to zero. -/
theorem sum_eq_zero_of_halfLines {ι E : Type*} [Fintype E]
    {φ : ι → OpenPartialHomeomorph X ℝ} (hφ : IsOrientedAtlas φ) (e : E → ℝ → X) (σ : E → ℤ)
    (T₀ : ℝ) (hc : ∀ i, ContinuousOn (e i) (Ici T₀)) (hi : ∀ i, InjOn (e i) (Ici T₀))
    (hleave : ∀ i, ∀ K, IsCompact K → ∀ᶠ t in atTop, e i t ∉ K)
    (hdisj : Pairwise fun i j => ∃ T, Disjoint (e i '' Ici T) (e j '' Ici T))
    (hcpt : ∀ T, T₀ ≤ T → IsCompact (⋃ i, e i '' Ioi T)ᶜ)
    (hsign : ∀ i, ∃ t > T₀, ∃ k, e i t ∈ (φ k).source ∧ ∀ᶠ s in 𝓝[>] t,
      σ i = 1 ∧ φ k (e i t) < φ k (e i s) ∨ σ i = -1 ∧ φ k (e i s) < φ k (e i t)) :
    ∑ i, σ i = 0 := by
  obtain ⟨T, -, h⟩ := exists_isEndSystem hφ e σ T₀ hc hi hleave hdisj hcpt hsign
  exact h.sum_eq_zero hφ

omit [T2Space X] in
/-- Paths on a compact space converge iff they do uniformly on each bounded interval of time. -/
theorem tendsto_pathSpace_iff {M V α : Type*} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup V] {F : α → C(ℝ × M, V)} {l : Filter α} {f : C(ℝ × M, V)} :
    Tendsto F l (𝓝 f) ↔
      ∀ K, ∀ ε > 0, ∀ᶠ n in l, ∀ t ∈ Icc (-K) K, ∀ x, ‖F n (t, x) - f (t, x)‖ ≤ ε := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  constructor
  · intro h K ε hε
    have := Metric.tendstoUniformlyOn_iff.1
      (h (Icc (-K) K ×ˢ univ) (isCompact_Icc.prod isCompact_univ)) ε hε
    filter_upwards [this] with n hn t ht x
    rw [← dist_eq_norm, dist_comm]
    exact (hn (t, x) ⟨ht, mem_univ _⟩).le
  · intro h S hS
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := (hS.image continuous_fst).isBounded.subset_closedBall 0
    filter_upwards [h K (ε / 2) (half_pos hε)] with n hn p hp
    have hp' := hK (mem_image_of_mem Prod.fst hp)
    rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hp'
    rw [dist_comm, dist_eq_norm]
    exact (hn p.1 hp' p.2).trans_lt (half_lt_self hε)

end FarTopology.InstantonClosed

end
