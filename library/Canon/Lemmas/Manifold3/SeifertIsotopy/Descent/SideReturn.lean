/-
A curve of the level that comes back to a line of the dividing circle makes a bigon.
-/
import Canon.Lemmas.Jordan.HalfDiscs
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullBigon
import Canon.Lemmas.Surface.CrossingSides
import Canon.Lemmas.Surface.MinimalCrossings

/-!
# Returns to a side of a strip

Let a simple curve of the level off the bottom circle cross the dividing circle transversally and
let its lift to the plane of a frame leave a line `re = k/2` into a strip and come back to it
between the same two spots. The cell between the lift and the line has no spot. When the piece
of the line is as short as possible the cell meets no other lift, so it maps onto a bigon of the
dividing circle and the curve that misses the bottom circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_chartInverse`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_sides_mul_neg`
* `Manifold3.SeifertIsotopy.LevelFrame.exists_bigon_of_sideReturn`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (Φ : LevelFrame L A A' D D' α β)

/-- Near a point off the spots the chart is a chart of the level. -/
theorem exists_chartInverse {z : ℂ} (hz : z ∉ spots) :
    ∃ e : OpenPartialHomeomorph ℂ L, z ∈ e.source ∧
      ∀ w ∈ e.source, w ∉ spots ∧ ‖w - z‖ < 1 / 4 ∧ (e w : M) = Φ.chart w := by
  classical
  set U : Set ℂ := ball z (1 / 4) ∩ spotsᶜ
  have hU : IsOpen U := isOpen_ball.inter isClosed_spots.isOpen_compl
  let f : ℂ → L := fun w =>
    if hw : w ∈ spotsᶜ then ⟨_, (Φ.chart_mem hw).1⟩ else ⟨_, (Φ.chart_mem hz).1⟩
  have hf : ∀ w ∈ U, (f w : M) = Φ.chart w := fun w hw => by simp only [f, dif_pos hw.2]
  have hfc : ContinuousOn f U := IsInducing.subtypeVal.continuousOn_iff.2
    (ContinuousOn.congr (fun w hw => (Φ.continuousAt_chart hw.2).continuousWithinAt) hf)
  have hfi : InjOn f U := fun w hw w' hw' e => by
    refine Φ.eq_of_chart_eq hw.2 hw'.2 (by rw [← hf w hw, ← hf w' hw', e]) ?_
    rw [← dist_eq_norm]
    linarith [dist_triangle w' z w, mem_ball.1 hw'.1, (dist_comm z w).le, mem_ball.1 hw.1]
  have hopen : IsOpenMap (U.domRestrict f) := IsOpenMap.of_nhds_le fun w => by
    have h1 : Filter.map Subtype.val (𝓝 w) = 𝓝 (w : ℂ) := map_nhds_subtype_coe_eq_nhds w.2
      (hU.mem_nhds w.2)
    have h2 : Filter.map Subtype.val (Filter.map f (𝓝 (w : ℂ))) =
        Filter.map Subtype.val (𝓝 (f w)) := by
      rw [Filter.map_map, map_nhds_subtype_val, hf _ w.2, ← Φ.map_nhds _ w.2.2]
      exact Filter.map_congr (eventually_of_mem (hU.mem_nhds w.2) fun x hx => hf x hx)
    rw [domRestrict_eq, ← Filter.map_map, h1, Filter.map_injective Subtype.val_injective h2]
    exact le_rfl
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hfi.toPartialEquiv f U) hfc hopen hU,
    ⟨mem_ball_self (by norm_num), hz⟩,
    fun w hw => ⟨hw.2, by rw [← dist_eq_norm]; exact mem_ball.1 hw.1, hf w hw⟩⟩

variable {E : Set M} {g : ℝ → ℂ}

/-- **A crossing changes the side.** -/
theorem exists_sides_mul_neg (hg : Continuous g) (hoff : ∀ t, g t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), g t = g s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j)
    (hrange : range (Φ.chart ∘ g) = E ∩ L)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' D'))
    {x : ℝ} {m : ℤ} (hx : (g x).re = m / 2) :
    ∃ κ > 0, ∀ u₁ ∈ Ico (x - κ) x, ∀ u₂ ∈ Ioc x (x + κ),
      ((g u₁).re - m / 2) * ((g u₂).re - m / 2) < 0 := by
  obtain ⟨e, hxe, he⟩ := Φ.exists_chartInverse (hoff x)
  let θ : ℝ → L := fun t => ⟨Φ.chart (g t), (Φ.chart_mem (hoff t)).1⟩
  have hθ : Continuous θ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t =>
    (Φ.continuousAt_chart (hoff t)).comp hg.continuousAt) _
  have hθK : ∀ t, θ t ∈ (Subtype.val ⁻¹' E : Set L) := fun t =>
    (hrange.le (mem_range_self t)).1
  have hθx : θ x = e (g x) := Subtype.ext (he _ hxe).2.2.symm
  have hθi : InjOn θ (Icc (x - 1 / 4) (x + 1 / 4)) := fun s hs t ht h => by
    obtain ⟨m', n', h'⟩ := (Φ.chart_eq_iff _ (hoff s) _ (hoff t)).1 (congrArg Subtype.val h)
    obtain ⟨j, rfl⟩ := hsimple s t m' n' h'
    have hj : |(j : ℝ)| < 1 := abs_lt.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    simp [Int.abs_lt_one_iff.1 (show |j| < 1 by exact_mod_cast hj)]
  set φ : L → ℝ := fun y => (e.symm y).re - m / 2
  have hφ : ∀ᶠ y in 𝓝 (θ x), ContinuousAt φ y ∧ (y ∈ Subtype.val ⁻¹' D' ↔ φ y = 0) := by
    rw [hθx]
    filter_upwards [e.open_target.mem_nhds (e.map_source hxe)] with y hy
    refine ⟨((Complex.continuous_re.continuousAt).comp (e.continuousAt_symm hy)).sub
      continuousAt_const, ?_⟩
    obtain ⟨hw, hwz, hwy⟩ := he _ (e.map_target hy)
    rw [e.right_inv hy] at hwy
    show (y : M) ∈ D' ↔ _
    rw [hwy, Φ.chart_mem_dividing _ hw]
    refine ⟨fun ⟨k, hk⟩ => ?_, fun h0 => ⟨m, by simpa [φ, sub_eq_zero] using h0⟩⟩
    have h1 := (Complex.abs_re_le_norm _).trans_lt hwz
    rw [Complex.sub_re, hk, hx, ← sub_div, abs_div, abs_two] at h1
    have hkm : |(k : ℝ) - m| < 1 := by linarith
    have : k - m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hkm)
    simp [φ, hk, show k = m by omega]
  have hfreq : ∀ {σ : ℝ}, σ = 1 ∨ σ = -1 → ∃ᶠ y in 𝓝 (θ x), 0 < σ * φ y := by
    intro σ hσ
    have hlim : Tendsto (fun d : ℝ => g x + ((σ * d : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (g x)) :=
      ((by fun_prop : Continuous fun d : ℝ => g x + ((σ * d : ℝ) : ℂ)).tendsto' 0 _
        (by simp)).mono_left nhdsWithin_le_nhds
    rw [hθx]
    refine ((e.continuousAt hxe).tendsto.comp hlim).frequently (Eventually.frequently ?_)
    filter_upwards [hlim.eventually (e.open_source.mem_nhds hxe), self_mem_nhdsWithin] with d hd hd0
    simp only [φ, comp_apply, e.left_inv hd, Complex.add_re, Complex.ofReal_re, hx]
    have : 0 < d := hd0
    rcases hσ with rfl | rfl <;> linarith
  have hc : ∃ c : OpenPartialHomeomorph L ℂ, θ x ∈ c.source ∧ c (θ x) = 0 ∧
      c '' (Subtype.val ⁻¹' D' ∩ c.source) = {z | z.im = 0} ∩ c.target ∧
      c '' (Subtype.val ⁻¹' E ∩ c.source) = {z | z.re = 0} ∩ c.target := by
    obtain ⟨d, hd, hd0, hdE, hdD⟩ := htr.1 (θ x)
      ⟨hθK x, (Φ.chart_mem_dividing _ (hoff x)).2 ⟨m, hx⟩⟩ (notMem_empty _)
    rw [MarkedSurface.image_inter_source_eq_iff] at hdE hdD
    let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero
    have hR : ∀ z, R z = Complex.I * z := fun z => rfl
    refine ⟨d.transHomeomorph R, hd, by simp [hR, hd0], ?_, ?_⟩ <;>
      rw [MarkedSurface.image_inter_source_eq_iff] <;> intro y hy
    · rw [hdD y hy]; simp [hR]
    · rw [hdE y hy]; simp [hR]
  obtain ⟨σ, κ₀, hσ, hκ₀, hup, hdn⟩ := Surface.exists_sides_of_crossing hθ hθK
    (by norm_num : (0 : ℝ) < 1 / 4) hθi hφ (by simpa using hfreq (Or.inl rfl))
    (by simpa using hfreq (Or.inr rfl)) hc
  obtain ⟨κ₁, hκ₁, hκ₁e⟩ := Metric.eventually_nhds_iff.1
    (hg.continuousAt.eventually (e.open_source.mem_nhds hxe))
  refine ⟨min κ₀ (κ₁ / 2), lt_min hκ₀ (half_pos hκ₁), fun u₁ hu₁ u₂ hu₂ => ?_⟩
  have h0 := min_le_left κ₀ (κ₁ / 2)
  have h1 := min_le_right κ₀ (κ₁ / 2)
  have hval : ∀ u, dist u x < κ₁ → φ (θ u) = (g u).re - m / 2 := fun u hu => by
    rw [show θ u = e (g u) from Subtype.ext (he _ (hκ₁e hu)).2.2.symm]
    simp only [φ, e.left_inv (hκ₁e hu)]
  have ha := hdn u₁ ⟨by linarith [hu₁.1], hu₁.2⟩
  have hb := hup u₂ ⟨hu₂.1, by linarith [hu₂.2]⟩
  rw [hval u₁ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu₁.1, hu₁.2])] at ha
  rw [hval u₂ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hu₂.1, hu₂.2])] at hb
  rcases hσ with rfl | rfl <;> nlinarith

/-- The fractional heights of the crossings take finitely many values. -/
private theorem exists_least_return (hfin : (D' ∩ E ∩ L).Finite) (hoff : ∀ t, g t ∉ spots)
    (hrange : range (Φ.chart ∘ g) = E ∩ L) {P : ℤ → ℝ → ℝ → Prop}
    (hP : ∀ k s t, P k s t → (g s).re = k / 2 ∧ (g t).re = k / 2 ∧ ⌊(g s).im⌋ = ⌊(g t).im⌋)
    (hne : ∃ k s t, P k s t) :
    ∃ k s t, P k s t ∧ ∀ k' s' t', P k' s' t' →
      |(g t).im - (g s).im| ≤ |(g t').im - (g s').im| := by
  set Λ : Set ℝ :=
    (fun p => Int.fract (Function.invFunOn Φ.chart spotsᶜ p).im) '' (D' ∩ E ∩ L)
  have hΛ : ∀ x (m : ℤ), (g x).re = m / 2 → Int.fract (g x).im ∈ Λ := by
    intro x m hm
    have hp := hrange.le (mem_range_self x)
    refine ⟨Φ.chart (g x), ⟨⟨(Φ.chart_mem_dividing _ (hoff x)).2 ⟨m, hm⟩, hp.1⟩, hp.2⟩, ?_⟩
    set w := Function.invFunOn Φ.chart spotsᶜ (Φ.chart (g x))
    have hex : ∃ a ∈ (spotsᶜ : Set ℂ), Φ.chart a = Φ.chart (g x) := ⟨g x, hoff x, rfl⟩
    have hw : Φ.chart w = Φ.chart (g x) := Function.invFunOn_eq hex
    obtain ⟨m', n', h'⟩ :=
      (Φ.chart_eq_iff w (Function.invFunOn_mem hex) (g x) (hoff x)).1 hw
    show Int.fract w.im = _
    rw [show (g x).im = w.im + n' by rw [h']; simp, Int.fract_add_intCast]
  set S : Set ℝ := {l | ∃ k s t, P k s t ∧ l = |(g t).im - (g s).im|}
  have hS : S.Finite := by
    have hΛf : Λ.Finite := hfin.image _
    refine (hΛf.image2 (fun a b => |a - b|) hΛf).subset ?_
    rintro _ ⟨k, s, t, h, rfl⟩
    obtain ⟨hs, ht, hfl⟩ := hP k s t h
    refine ⟨_, hΛ t k ht, _, hΛ s k hs, ?_⟩
    show |Int.fract (g t).im - Int.fract (g s).im| = _
    rw [← Int.self_sub_floor, ← Int.self_sub_floor, hfl]
    congr 1
    ring
  obtain ⟨k₀, s₀, t₀, h₀⟩ := hne
  obtain ⟨_, ⟨k, s, t, h, rfl⟩, hmin⟩ := Set.exists_min_image S id hS ⟨_, k₀, s₀, t₀, h₀, rfl⟩
  exact ⟨k, s, t, h, fun k' s' t' h' => hmin _ ⟨k', s', t', h', rfl⟩⟩

/-- **A return to a side makes a bigon.** -/
theorem exists_bigon_of_sideReturn (hfin : (D' ∩ E ∩ L).Finite)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' E : Set L) (Subtype.val ⁻¹' D'))
    {v : ℂ} (hv : v ≠ 0) (hg : Continuous g) (hgv : ∀ t, g (t + 1) = g t + v)
    (hoff : ∀ t, g t ∉ spots)
    (hsimple : ∀ s t (m n : ℤ), g t = g s + (m + n * Complex.I) → ∃ j : ℤ, t = s + j)
    (hrange : range (Φ.chart ∘ g) = E ∩ L)
    (hret : ∃ k : ℤ, ∃ s t : ℝ, s < t ∧ (g s).re = k / 2 ∧ (g t).re = k / 2 ∧
      (∀ u ∈ Ioo s t, |(g u).re - k / 2| ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ⌊(g s).im⌋ = ⌊(g t).im⌋) :
    ∃ d : ℂ → L, ContinuousOn d (closedBall 0 1) ∧ InjOn d (closedBall 0 1) ∧
      (∀ z, ‖z‖ = 1 → 0 ≤ z.im → d z ∈ Subtype.val ⁻¹' D') ∧
      (∀ z, ‖z‖ = 1 → z.im ≤ 0 → d z ∈ Subtype.val ⁻¹' E) ∧
      (∀ z ∈ ball 0 1, d z ∉ Subtype.val ⁻¹' D' ∪ Subtype.val ⁻¹' E) ∧
      (∀ z, ‖z‖ = 1 → z.im ≠ 0 → d z ∉ Subtype.val ⁻¹' D' ∩ Subtype.val ⁻¹' E) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (d z : M) ∉ D := by
  classical
  obtain ⟨k, s, t, ⟨hst, hs, ht, hbet, hfl⟩, hmin⟩ := Φ.exists_least_return hfin hoff hrange
    (P := fun k s t => s < t ∧ (g s).re = k / 2 ∧ (g t).re = k / 2 ∧
      (∀ u ∈ Ioo s t, |(g u).re - k / 2| ∈ Ioo (0 : ℝ) (1 / 2)) ∧ ⌊(g s).im⌋ = ⌊(g t).im⌋)
    (fun _ _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩) hret
  set c : ℝ := k / 2 with hcdef
  set N : ℤ := ⌊(g s).im⌋
  have hgj : ∀ (j : ℤ) x, g (x + j) = g x + j * v := by
    intro j x
    have hp : Periodic (fun x => g x - x * v) 1 := fun x => by
      show g (x + 1) - _ = _
      rw [hgv]
      push_cast
      ring
    have := hp.int_mul j x
    simp only [mul_one] at this
    rw [sub_eq_sub_iff_add_eq_add] at this
    push_cast at this
    linear_combination this
  -- the side into which the curve leaves the line
  obtain ⟨σ, hσ, hσside⟩ := Surface.exists_sign_of_isPreconnected
    (isPreconnected_Ioo (a := s) (b := t)) (h := fun u => (g u).re - c)
    ((Complex.continuous_re.comp hg).sub continuous_const).continuousOn
    fun u hu h => (abs_pos.1 (hbet u hu).1) h
  have hσ1 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσlt : ∀ {y : ℝ}, |y| < 1 / 2 → σ * y < 1 / 2 := fun hy => by
    rcases hσ with rfl | rfl <;> linarith [abs_lt.1 hy]
  have habs : ∀ {y : ℝ}, 0 < σ * y → |y| = σ * y := fun hy => by
    rcases hσ with rfl | rfl
    · rw [abs_of_pos (by linarith), one_mul]
    · rw [abs_of_neg (by linarith)]; ring
  -- the two arcs
  set a := g s
  set b := g t
  have hgi : InjOn g (Icc s t) := fun x _ y _ e => by
    obtain ⟨j, rfl⟩ := hsimple x y 0 0 (by simp [e])
    rw [hgj j x, left_eq_add, mul_eq_zero, or_iff_left hv, Int.cast_eq_zero] at e
    simp [e]
  have hab : a ≠ b := fun e => hst.ne
    (hgi (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le) e)
  have hP : Jordan.IsArc (g '' Icc s t) a b := Jordan.IsArc.of_Icc hst hg.continuousOn hgi
  have hQ : Jordan.IsArc (segment ℝ a b) a b := Jordan.isArc_segment hab
  have hheight : ∀ x, (g x).re = c → ⌊(g x).im⌋ = N → (g x).im ∈ Ioo (N : ℝ) (N + 1) :=
    fun x hx hxN => ⟨lt_of_le_of_ne (hxN ▸ Int.floor_le _)
      fun e => hoff x ⟨k, N, hx, e.symm⟩, hxN ▸ Int.lt_floor_add_one _⟩
  have haI : a.im ∈ Ioo (N : ℝ) (N + 1) := hheight s hs rfl
  have hbI : b.im ∈ Ioo (N : ℝ) (N + 1) := hheight t ht hfl.symm
  have hQmem : ∀ z ∈ segment ℝ a b, z.re = c ∧ z.im ∈ Ioo (N : ℝ) (N + 1) := by
    rintro z ⟨p, q, hp, hq, hpq, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul, a, b, hs, ht]
      linear_combination c * hpq
    · rw [Complex.add_im, Complex.smul_im, Complex.smul_im]
      exact convex_Ioo _ _ haI hbI hp hq hpq
  have hPmem : ∀ z ∈ g '' Icc s t, z = a ∨ z = b ∨ 0 < σ * (z.re - c) ∧ σ * (z.re - c) < 1 / 2 := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hx.1.eq_or_lt with rfl | h1
    · exact Or.inl rfl
    rcases hx.2.eq_or_lt with rfl | h2
    · exact Or.inr (Or.inl rfl)
    exact Or.inr (Or.inr ⟨hσside x ⟨h1, h2⟩, hσlt (hbet x ⟨h1, h2⟩).2⟩)
  have hends : ∀ z ∈ g '' Icc s t, z.re = c → z = a ∨ z = b := fun z hz hzc => by
    rcases hPmem z hz with h | h | h
    exacts [Or.inl h, Or.inr h, absurd h.1 (by simp [hzc])]
  have hPQ : g '' Icc s t ∩ segment ℝ a b = {a, b} := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact hends z h1 (hQmem z h2).1
    · rintro (rfl | rfl)
      exacts [⟨hP.left_mem, hQ.left_mem⟩, ⟨hP.right_mem, hQ.right_mem⟩]
  have hJ := hP.isJordanCurve_union hQ.symm hPQ
  set J := g '' Icc s t ∪ segment ℝ a b with hJdef
  have hJstrip : ∀ z ∈ J, 0 ≤ σ * (z.re - c) ∧ σ * (z.re - c) < 1 / 2 := by
    rintro z (hz | hz)
    · rcases hPmem z hz with rfl | rfl | h
      · simp [a, hs]
      · simp [b, ht]
      · exact ⟨h.1.le, h.2⟩
    · simp [(hQmem z hz).1]
  -- the inside is in the open strip
  have hins : ∀ z ∈ Jordan.inside J, 0 < σ * (z.re - c) ∧ σ * (z.re - c) < 1 / 2 := by
    intro z hz
    have hray : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
        (∀ r > 0, z + (ε * σ * r : ℝ) ∉ J) → False := by
      intro ε hε hr
      have hsub : (fun r : ℝ => z + ((ε * σ * r : ℝ) : ℂ)) '' Ici 0 ⊆ Jordan.inside J := by
        refine Jordan.subset_inside_of_isPreconnected
          (isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))) ?_
          ⟨0, self_mem_Ici, by simp⟩ hz
        rw [disjoint_left]
        rintro _ ⟨r, hr0, rfl⟩ hJr
        rcases (show 0 ≤ r from hr0).eq_or_lt with rfl | h
        · exact hz.1 (by simpa using hJr)
        · exact hr r h hJr
      obtain ⟨C, hC⟩ := (hJ.isCompact_cell.isBounded.subset
        (Jordan.inside_subset_cell J)).subset_closedBall (0 : ℂ)
      have h0 := hC (hsub ⟨|C| + ‖z‖ + 1, (by positivity : (0 : ℝ) ≤ _), rfl⟩)
      rw [mem_closedBall_zero_iff] at h0
      have h1 := norm_sub_norm_le ((ε * σ * (|C| + ‖z‖ + 1) : ℝ) : ℂ) (-z)
      rw [sub_neg_eq_add, norm_neg, add_comm ((ε * σ * (|C| + ‖z‖ + 1) : ℝ) : ℂ) z,
        Complex.norm_real, Real.norm_eq_abs] at h1
      have h2 : |ε * σ * (|C| + ‖z‖ + 1)| = |C| + ‖z‖ + 1 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ |C| + ‖z‖ + 1)]
        rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
      linarith [le_abs_self C, norm_nonneg z]
    constructor <;> by_contra hcon
    · refine hray (-1) (Or.inr rfl) fun r hr hJr => ?_
      have := (hJstrip _ hJr).1
      simp at this
      nlinarith [not_lt.1 hcon]
    · refine hray 1 (Or.inl rfl) fun r hr hJr => ?_
      have := (hJstrip _ hJr).2
      simp at this
      nlinarith [not_lt.1 hcon]
  have hcell : ∀ z ∈ Jordan.cell J, z ∉ spots ∧ 0 ≤ σ * (z.re - c) ∧ σ * (z.re - c) < 1 / 2 := by
    rintro z (hz | hz)
    · refine ⟨fun ⟨m, n, hm, _⟩ => ?_, (hins z hz).1.le, (hins z hz).2⟩
      obtain ⟨h1, h2⟩ := hins z hz
      rw [hm, hcdef, ← sub_div] at h1 h2
      rcases hσ with rfl | rfl
      · have h1' : (k : ℝ) < m := by linarith
        have h2' : (m : ℝ) < k + 1 := by linarith
        have : k < m ∧ m < k + 1 := ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
        omega
      · have h1' : (m : ℝ) < k := by linarith
        have h2' : (k : ℝ) < m + 1 := by linarith
        have : m < k ∧ k < m + 1 := ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
        omega
    · refine ⟨?_, hJstrip z hz⟩
      rcases hz with ⟨x, -, rfl⟩ | hz
      · exact hoff x
      · rintro ⟨m, n, -, hn⟩
        obtain ⟨-, h1, h2⟩ := hQmem z hz
        rw [hn] at h1 h2
        have : N < n ∧ n < N + 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        omega
  -- the cell holds each class once
  have hclass : ∀ z ∈ Jordan.cell J, ∀ (m n : ℤ), z + (m + n * Complex.I) ∈ Jordan.cell J →
      m = 0 ∧ n = 0 := by
    intro z hz m n hw
    obtain ⟨-, h1, h2⟩ := hcell z hz
    obtain ⟨-, h3, h4⟩ := hcell _ hw
    simp at h3 h4
    obtain rfl : m = 0 := by
      have hm : |(m : ℝ)| < 1 := by
        rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hm)
    refine ⟨rfl, ?_⟩
    by_contra hn
    refine (hJ.disjoint_cell_translate (v := ((0 : ℤ) : ℂ) + (n : ℂ) * Complex.I)
      (by simp [hn]) ?_).le_bot ⟨hw, z, hz, rfl⟩
    rw [disjoint_left]
    rintro p hp ⟨q, hq, rfl⟩
    by_cases hqc : q.re = c
    · have hQ' : ∀ y ∈ J, y.re = c → y ∈ segment ℝ a b := fun y hy hyc =>
        hy.elim (fun h => (hends y h hyc).elim (· ▸ hQ.left_mem) (· ▸ hQ.right_mem)) id
      obtain ⟨-, h5, h6⟩ := hQmem q (hQ' q hq hqc)
      obtain ⟨-, h7, h8⟩ := hQmem _ (hQ' _ hp (by simp [hqc]))
      simp at h7 h8
      have hn' : |(n : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
      exact hn (Int.abs_lt_one_iff.1 (by exact_mod_cast hn'))
    · have hP' : ∀ y ∈ J, y.re ≠ c → y ∈ g '' Icc s t := fun y hy hyc =>
        hy.resolve_right fun h => hyc (hQmem y h).1
      obtain ⟨x, hx, rfl⟩ := hP' q hq hqc
      obtain ⟨y, hy, hyx⟩ := hP' _ hp (by simpa using hqc)
      obtain ⟨j, rfl⟩ := hsimple x y 0 n hyx
      have hjv : (j : ℂ) * v = n * Complex.I := by
        rw [hgj] at hyx
        simpa using hyx
      have hj : j ≠ 0 := fun e => hn (by simpa [e] using hjv.symm)
      have hvre : v.re = 0 := by
        have := congrArg Complex.re hjv
        simpa [hj] using this
      have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
      have hend : s + |(j : ℝ)| = t := by
        have hle : s + |(j : ℝ)| ≤ t := by
          rcases abs_choice (j : ℝ) with e | e <;> rw [e] <;>
            linarith [hx.1, hx.2, hy.1, hy.2]
        rcases hle.eq_or_lt with e | h
        · exact e
        have hh := (hbet (s + |(j : ℝ)|) ⟨by linarith, h⟩).1
        rw [← Int.cast_abs, hgj] at hh
        simp [hvre, a, hs] at hh
      have hb : b = a + (|j| : ℤ) * v := by
        rw [← hgj, show (((|j| : ℤ)) : ℝ) = |(j : ℝ)| from Int.cast_abs ..]
        exact congrArg g hend.symm
      have him : (|j| : ℤ) * v.im = n ∨ (|j| : ℤ) * v.im = -n := by
        have h := congrArg Complex.im hjv
        simp at h
        rcases abs_choice j with e | e <;> rw [e]
        · exact Or.inl h
        · exact Or.inr (by push_cast; linarith)
      have hbim : b.im = a.im + (|j| : ℤ) * v.im := by rw [hb]; simp
      have hn' : |(n : ℝ)| < 1 := by
        rw [abs_lt]
        rcases him with e | e <;> rw [e] at hbim <;>
          constructor <;> linarith [haI.1, haI.2, hbI.1, hbI.2]
      exact hn (Int.abs_lt_one_iff.1 (by exact_mod_cast hn'))
  -- points of the strip side near the line are inside
  have hhalf : ∀ z ∈ openSegment ℝ a b, ∃ ε > 0, ∀ w ∈ ball z ε, 0 < σ * (w.re - c) →
      w ∈ Jordan.inside J := by
    intro z hz
    have hzQ := openSegment_subset_segment ℝ a b hz
    have hzP : z ∉ g '' Icc s t := fun h => by
      rcases (hPQ.le ⟨h, hzQ⟩ : z ∈ ({a, b} : Set ℂ)) with rfl | rfl
      · exact hab (left_mem_openSegment_iff.1 hz)
      · exact hab (right_mem_openSegment_iff.1 hz)
    obtain ⟨ε, hε, hεP⟩ := Metric.isOpen_iff.1 hP.isCompact.isClosed.isOpen_compl z hzP
    obtain ⟨y, hy, hyi⟩ : (ball z ε ∩ Jordan.inside J).Nonempty := by
      have : z ∈ closure (Jordan.inside J) := by
        rw [hJ.closure_inside]
        exact Or.inr (Or.inr hzQ)
      exact mem_closure_iff.1 this _ isOpen_ball (mem_ball_self hε)
    refine ⟨ε, hε, fun w hw hwc => ?_⟩
    have hconv : Convex ℝ (ball z ε ∩ {w : ℂ | 0 < σ * (w.re - c)}) := by
      refine (convex_ball _ _).inter ?_
      rcases hσ with rfl | rfl
      · simpa [sub_pos] using convex_halfSpace_re_gt c
      · simpa [sub_pos] using convex_halfSpace_re_lt c
    refine Jordan.subset_inside_of_isPreconnected hconv.isPreconnected ?_
      ⟨hy, (hins y hyi).1⟩ hyi ⟨hw, hwc⟩
    rw [disjoint_left]
    rintro p ⟨hp, hpc⟩ (h | h)
    · exact hεP hp h
    · simp [(hQmem p h).1] at hpc
  -- the curve touches no line from one side
  have hnotouch : ∀ (x : ℝ) (m : ℤ), (g x).re = m / 2 → ∀ p < x, ∀ q > x,
      (∀ u ∈ Ioo p x, 0 < σ * ((g u).re - m / 2)) →
      (∀ u ∈ Ioo x q, 0 < σ * ((g u).re - m / 2)) → False := by
    intro x m hx p hp q hq h1 h2
    obtain ⟨κ, hκ, hopp⟩ := Φ.exists_sides_mul_neg hg hoff hsimple hrange htr hx
    obtain ⟨u₁, hu₁, hu₁'⟩ : ∃ u, u ∈ Ioo p x ∧ u ∈ Ioo (x - κ) x :=
      ⟨max (x - κ / 2) ((p + x) / 2), ⟨lt_max_of_lt_right (by linarith), max_lt (by linarith)
        (by linarith)⟩, lt_max_of_lt_left (by linarith), max_lt (by linarith) (by linarith)⟩
    obtain ⟨u₂, hu₂, hu₂'⟩ : ∃ u, u ∈ Ioo x q ∧ u ∈ Ioo x (x + κ) :=
      ⟨min (x + κ / 2) ((x + q) / 2), ⟨lt_min (by linarith) (by linarith),
        min_lt_of_right_lt (by linarith)⟩, lt_min (by linarith) (by linarith),
        min_lt_of_left_lt (by linarith)⟩
    have := hopp u₁ ⟨hu₁'.1.le, hu₁'.2⟩ u₂ ⟨hu₂'.1, hu₂'.2.le⟩
    nlinarith [mul_pos (h1 u₁ hu₁) (h2 u₂ hu₂)]
  -- no lift of the curve enters the cell
  have hno : ∀ (u : ℝ) (m n : ℤ), g u + (m + n * Complex.I) ∉ Jordan.inside J := by
    intro u m n hu
    set f : ℝ → ℂ := fun x => g x + (m + n * Complex.I)
    have hf : Continuous f := hg.add continuous_const
    obtain ⟨C, hC⟩ := (hJ.isCompact_cell.isBounded.subset
      (Jordan.inside_subset_cell J)).subset_closedBall (0 : ℂ)
    have hfar : ∀ ε : ℤ, ε = 1 ∨ ε = -1 → ∃ j : ℕ, f (u + (ε * j : ℤ)) ∉ Jordan.inside J := by
      intro ε hε
      obtain ⟨j, hj⟩ := exists_nat_gt ((C + ‖f u‖) / ‖v‖)
      refine ⟨j, fun h => ?_⟩
      have h0 := mem_closedBall_zero_iff.1 (hC h)
      simp only [f, hgj] at h0
      rw [show g u + ((ε * j : ℤ) : ℂ) * v + (m + n * Complex.I) =
        ((ε * j : ℤ) : ℂ) * v + f u by simp only [f]; ring] at h0
      have h1 := norm_sub_norm_le (((ε * j : ℤ) : ℂ) * v) (-f u)
      rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_intCast] at h1
      rw [div_lt_iff₀ (norm_pos_iff.2 hv)] at hj
      rcases hε with rfl | rfl <;> simp at h0 h1 <;> linarith
    have hcl : IsClosed (f ⁻¹' (Jordan.inside J)ᶜ) :=
      hJ.isOpen_inside.isClosed_compl.preimage hf
    obtain ⟨p, ⟨hpu, hp⟩, hpmax⟩ : ∃ p, (p ≤ u ∧ f p ∉ Jordan.inside J) ∧
        ∀ x, p < x → x ≤ u → f x ∈ Jordan.inside J := by
      obtain ⟨j, hj⟩ := hfar (-1) (Or.inr rfl)
      obtain ⟨p, hp, hpmax⟩ := ((isCompact_Icc (a := u + ((-1 * j : ℤ) : ℝ)) (b := u)).inter_right
        hcl).exists_isGreatest ⟨_, ⟨le_rfl, by simp⟩, hj⟩
      exact ⟨p, ⟨hp.1.2, hp.2⟩, fun x h1 h2 => by
        by_contra h
        exact h1.not_ge (hpmax ⟨⟨hp.1.1.trans h1.le, h2⟩, h⟩)⟩
    obtain ⟨q, ⟨huq, hq⟩, hqmin⟩ : ∃ q, (u ≤ q ∧ f q ∉ Jordan.inside J) ∧
        ∀ x, u ≤ x → x < q → f x ∈ Jordan.inside J := by
      obtain ⟨j, hj⟩ := hfar 1 (Or.inl rfl)
      obtain ⟨q, hq, hqmin⟩ := ((isCompact_Icc (a := u) (b := u + ((1 * j : ℤ) : ℝ))).inter_right
        hcl).exists_isLeast ⟨_, ⟨by simp, le_rfl⟩, hj⟩
      exact ⟨q, ⟨hq.1.1, hq.2⟩, fun x h1 h2 => by
        by_contra h
        exact h2.not_ge (hqmin ⟨⟨h1, h2.le.trans hq.1.2⟩, h⟩)⟩
    have hpu' : p < u := lt_of_le_of_ne hpu fun e => hp (e ▸ hu)
    have huq' : u < q := lt_of_le_of_ne huq fun e => hq (e.symm ▸ hu)
    have hin : ∀ x ∈ Ioo p q, f x ∈ Jordan.inside J := fun x hx =>
      (le_total x u).elim (hpmax x hx.1) fun h => hqmin x h hx.2
    have hend : ∀ x ∈ ({p, q} : Set ℝ), f x ∈ openSegment ℝ a b := by
      intro x hx
      have hxcl : f x ∈ closure (Jordan.inside J) := by
        have hxI : x ∈ closure (Ioo p q) := by
          rw [closure_Ioo (hpu'.trans huq').ne]
          rcases hx with rfl | rfl
          exacts [⟨le_rfl, (hpu'.trans huq').le⟩, ⟨(hpu'.trans huq').le, le_rfl⟩]
        exact closure_mono (image_subset_iff.2 (show Ioo p q ⊆ f ⁻¹' Jordan.inside J from hin))
          (image_closure_subset_closure_image hf ⟨x, hxI, rfl⟩)
      rw [hJ.closure_inside] at hxcl
      have hxJ : f x ∈ J := hxcl.resolve_left (by rcases hx with rfl | rfl <;> assumption)
      have hxP : f x ∉ g '' Icc s t := by
        rintro ⟨y, hy, hyx⟩
        obtain ⟨j, rfl⟩ := hsimple x y m n hyx
        have hfj : ∀ z, f z = g (z + j) := fun z => by
          rw [hgj] at hyx ⊢
          exact congrArg (g z + ·) (add_left_cancel hyx).symm
        have hdis : ∀ z ∈ Ioo p q, z + j ∉ Icc s t := fun z hz h =>
          (hin z hz).1 (hfj z ▸ Or.inl (mem_image_of_mem g h))
        have hright : ∀ z ∈ Ioo p q, 0 < σ * ((g (z + j)).re - k / 2) := fun z hz => by
          rw [← hfj]
          exact (hins _ (hin z hz)).1
        rcases hx with rfl | rfl
        · obtain h : x + j = t := by
            by_contra h
            refine hdis (min ((x + u) / 2) ((x + (t - j)) / 2)) ⟨lt_min (by linarith)
              (by linarith [lt_of_le_of_ne hy.2 h]), min_lt_of_left_lt (by linarith)⟩
              ⟨?_, ?_⟩
            · rw [← min_add_add_right]
              exact le_min (by linarith [hy.1]) (by linarith [hy.1, hy.2])
            · linarith [min_le_right ((x + u) / 2) ((x + (t - j)) / 2), hy.2]
          exact hnotouch t k ht s hst (q + j) (by linarith) hσside fun z hz => by
            simpa using hright (z - j) ⟨by linarith [hz.1], by linarith [hz.2]⟩
        · obtain h : x + j = s := by
            by_contra h
            refine hdis (max ((x + u) / 2) ((x + (s - j)) / 2)) ⟨lt_max_of_lt_left (by linarith),
              max_lt (by linarith) (by linarith [lt_of_le_of_ne hy.1 (Ne.symm h)])⟩ ⟨?_, ?_⟩
            · linarith [le_max_right ((x + u) / 2) ((x + (s - j)) / 2), hy.1]
            · rw [← max_add_add_right]
              exact max_le (by linarith [hy.2]) (by linarith [hy.1, hy.2])
          exact hnotouch s k hs (p + j) (by linarith) t hst (fun z hz => by
            simpa using hright (z - j) ⟨by linarith [hz.1], by linarith [hz.2]⟩) hσside
      exact mem_openSegment_of_ne_left_right (fun e => hxP (e ▸ hP.left_mem))
        (fun e => hxP (e ▸ hP.right_mem)) (hxJ.resolve_left hxP)
    -- a shorter return
    have hline : ∀ x ∈ ({p, q} : Set ℝ), (g x).re = ((k - 2 * m : ℤ) : ℝ) / 2 ∧
        ⌊(g x).im⌋ = N - n ∧ (g x).im + n ∈ Ioo (min a.im b.im) (max a.im b.im) := by
      intro x hx
      obtain ⟨h1, h2, h3⟩ := hQmem _ (openSegment_subset_segment ℝ a b (hend x hx))
      simp [f] at h1 h2 h3
      refine ⟨by push_cast; rw [hcdef] at h1; linarith, ?_, ?_⟩
      · rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      · obtain ⟨p', q', hp', hq', hpq', e⟩ := hend x hx
        obtain rfl : p' = 1 - q' := by linarith
        have him := congrArg Complex.im e
        simp [f] at him
        have hq1 : q' < 1 := by linarith
        have hne : a.im ≠ b.im := fun e' => hab
          (Complex.ext (by simp [a, b, hs, ht]) e')
        rcases hne.lt_or_gt with h | h
        · rw [min_eq_left h.le, max_eq_right h.le, ← him]
          constructor <;> nlinarith [mul_pos hq' (sub_pos.2 h), mul_pos hp' (sub_pos.2 h)]
        · rw [min_eq_right h.le, max_eq_left h.le, ← him]
          constructor <;> nlinarith [mul_pos hq' (sub_pos.2 h), mul_pos hp' (sub_pos.2 h)]
    obtain ⟨hp1, hp2, hp3⟩ := hline p (mem_insert _ _)
    obtain ⟨hq1, hq2, hq3⟩ := hline q (mem_insert_of_mem _ rfl)
    have hle := hmin (k - 2 * m) p q ⟨hpu'.trans huq', hp1, hq1, fun x hx => ?_, hp2.trans hq2.symm⟩
    · rw [← max_sub_min_eq_abs] at hle
      have h5 : |(g q).im - (g p).im| < max a.im b.im - min a.im b.im := by
        rw [abs_lt]
        constructor <;> linarith [hp3.1, hp3.2, hq3.1, hq3.2]
      linarith
    · obtain ⟨h1, h2⟩ := hins _ (hin x hx)
      have e : (f x).re - c = (g x).re - ((k - 2 * m : ℤ) : ℝ) / 2 := by
        simp [f, hcdef]
        ring
      rw [e] at h1 h2
      rw [habs h1]
      exact ⟨h1, h2⟩
  -- no lift of the curve meets the open piece of the line
  have hnoQ : ∀ (u : ℝ) (m n : ℤ), g u + (m + n * Complex.I) ∉ openSegment ℝ a b := by
    intro u m n hu
    obtain ⟨ε, hε, hεin⟩ := hhalf _ hu
    have hre : (g u).re = ((k - 2 * m : ℤ) : ℝ) / 2 := by
      have := (hQmem _ (openSegment_subset_segment ℝ a b hu)).1
      simp [hcdef] at this
      push_cast
      linarith
    obtain ⟨κ, hκ, hopp⟩ := Φ.exists_sides_mul_neg hg hoff hsimple hrange htr hre
    obtain ⟨η, hη, hηε⟩ := Metric.continuousAt_iff.1
      ((hg.add (continuous_const (y := (m + n * Complex.I : ℂ)))).continuousAt (x := u)) ε hε
    set d := min κ (η / 2)
    have hd : 0 < d := lt_min hκ (half_pos hη)
    have hd' : d ≤ κ ∧ d ≤ η / 2 := ⟨min_le_left _ _, min_le_right _ _⟩
    have h := hopp (u - d) ⟨by linarith, by linarith⟩ (u + d) ⟨by linarith, by linarith⟩
    have key : ∀ x, |x - u| < η → 0 < σ * ((g x).re - ((k - 2 * m : ℤ) : ℝ) / 2) → False :=
      fun x hx hpos => hno x m n (hεin _ (hηε (by rwa [Real.dist_eq])) (by
        convert hpos using 2
        simp [hcdef]
        ring))
    rcases lt_or_ge 0 (σ * ((g (u - d)).re - ((k - 2 * m : ℤ) : ℝ) / 2)) with h' | h'
    · exact key _ (by rw [abs_lt]; constructor <;> linarith) h'
    · refine key (u + d) (by rw [abs_lt]; constructor <;> linarith) ?_
      rcases hσ with rfl | rfl <;> nlinarith
  -- the disc
  obtain ⟨H, hHc, hHi, hHm, hHin, hup, hdn, hrim⟩ :=
    Jordan.exists_disc_of_arcs hQ hP (by rw [inter_comm, hPQ])
  rw [union_comm, ← hJdef] at hHm hHin
  let d : ℂ → L := fun z => if hz : H z ∉ spots then ⟨_, (Φ.chart_mem hz).1⟩
    else ⟨_, (Φ.chart_mem (hoff 0)).1⟩
  have hd : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : M) = Φ.chart (H z) := fun z hz => by
    simp only [d, dif_pos (hcell _ (hHm hz)).1]
  have hEmem : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : M) ∈ E →
      ∃ (u : ℝ) (m n : ℤ), H z = g u + (m + n * Complex.I) := by
    intro z hz hzE
    obtain ⟨u, hu⟩ := hrange.ge ⟨hzE, (d z).2⟩
    rw [hd z hz] at hu
    obtain ⟨m, n, h⟩ := (Φ.chart_eq_iff _ (hoff u) _ (hcell _ (hHm hz)).1).1 hu
    exact ⟨u, m, n, h⟩
  have hDmem : ∀ z ∈ closedBall (0 : ℂ) 1, (d z : M) ∈ D' ↔ ∃ i : ℤ, (H z).re = i / 2 :=
    fun z hz => by rw [hd z hz, Φ.chart_mem_dividing _ (hcell _ (hHm hz)).1]
  have hopen : ∀ y, 0 < σ * (y - c) → σ * (y - c) < 1 / 2 → ¬∃ i : ℤ, y = i / 2 := by
    rintro _ h1 h2 ⟨i, rfl⟩
    rw [hcdef, ← sub_div] at h1 h2
    have h3 : |((i - k : ℤ) : ℝ)| < 1 := by
      push_cast
      rcases hσ with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    obtain rfl : i = k := by
      have := Int.abs_lt_one_iff.1 (show |i - k| < 1 by exact_mod_cast h3)
      omega
    simp at h1
  have hball : ∀ {z : ℂ}, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun h =>
    mem_closedBall_zero_iff.2 h.le
  refine ⟨d, ?_, fun z hz w hw e => ?_, fun z hz h => ?_, fun z hz h => ?_,
    fun z hz => ?_, fun z hz h0 => ?_, fun z hz => ?_⟩
  · exact IsInducing.subtypeVal.continuousOn_iff.2 (ContinuousOn.congr (fun z hz =>
      (Φ.continuousAt_chart (hcell _ (hHm hz)).1).comp_continuousWithinAt (hHc z hz)) hd)
  · have e' := congrArg Subtype.val e
    rw [hd z hz, hd w hw] at e'
    obtain ⟨m, n, h⟩ := (Φ.chart_eq_iff _ (hcell _ (hHm hz)).1 _ (hcell _ (hHm hw)).1).1 e'
    obtain ⟨rfl, rfl⟩ := hclass _ (hHm hz) m n (h ▸ hHm hw)
    exact hHi hz hw (by simpa using h.symm)
  · exact (hDmem z (hball hz)).2 ⟨k, (hQmem _ (hup z hz h)).1⟩
  · obtain ⟨x, -, hx⟩ := hdn z hz h
    show (d z : M) ∈ E
    rw [hd z (hball hz), ← hx]
    exact (hrange.le (mem_range_self x)).1
  · have hzi := hHin hz
    rintro (h | h)
    · exact hopen _ (hins _ hzi).1 (hins _ hzi).2 ((hDmem z (ball_subset_closedBall hz)).1 h)
    · obtain ⟨u, m, n, e⟩ := hEmem z (ball_subset_closedBall hz) h
      exact hno u m n (e ▸ hzi)
  · rintro ⟨hD', hE⟩
    rcases le_total 0 z.im with h | h
    · obtain ⟨u, m, n, e⟩ := hEmem z (hball hz) hE
      refine hnoQ u m n (e ▸ mem_openSegment_of_ne_left_right ?_ ?_ (hup z hz h))
      · exact fun e => hrim z hz h0 (Or.inl e.symm)
      · exact fun e => hrim z hz h0 (Or.inr e.symm)
    · rcases hPmem _ (hdn z hz h) with e | e | e
      · exact hrim z hz h0 (Or.inl e)
      · exact hrim z hz h0 (Or.inr e)
      · exact hopen _ e.1 e.2 ((hDmem z (hball hz)).1 hD')
  · rw [hd z hz]
    exact (Φ.chart_mem (hcell _ (hHm hz)).1).2

end LevelFrame

end Manifold3.SeifertIsotopy
