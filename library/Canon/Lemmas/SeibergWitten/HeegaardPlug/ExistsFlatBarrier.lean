/-
Barriers in the flat balls of a plug with small handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BackTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BarrierFactor
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatBarriers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatHandle
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnBounds

/-!
# Barriers exist in the flat balls

If the handles of an aligned field are small, then there are barriers in the flat balls about the
zeros, with factors that grow as fast as we like.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isFlatBarrier`
-/

open Complex Filter Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin₀ : Set (S × ℝ)} {T L w d : ℝ}
  {F₀ : PlugField o ι a b c thin₀ T L} {F : PlugField o ι a b c thin T L} {A : Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ δ₀ r : ℝ}

/-- The neck is bounded up to any time. -/
theorem Handle.exists_neckPoint_mem_ball (H : Handle w d) (hw : 0 ≤ w) (s B' : ℝ) :
    ∃ B > B', H.radius s < B ∧ ∀ t ∈ Ioc 0 s, ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 B := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := s)).exists_bound_of_continuousOn
    (H.contDiff_stretch.continuous.pow 2).continuousOn
  have h0 : 0 ≤ w * |K| / (π * H.core ^ 2) := by positivity
  refine ⟨max B' (H.radius s + w * |K| / (π * H.core ^ 2)) + 1,
    (le_max_left _ _).trans_lt (lt_add_one _), ?_, fun t ht z hz => mem_ball_zero_iff.2 ?_⟩
  · linarith [le_max_right B' (H.radius s + w * |K| / (π * H.core ^ 2))]
  · have h1 := ((le_abs_self _).trans (hK t ⟨ht.1.le, ht.2⟩)).trans (le_abs_self K)
    exact ((H.norm_neckPoint_le hw ⟨ht.1.le, ht.2⟩ (hz.trans h1)).trans (le_max_right _ _)).trans_lt
      (lt_add_one _)

/-- A function that is at least `ε` on the axis is at least `ε / 2` near the axis. -/
private theorem exists_le_of_axis {t : ℂ × ℝ → ℝ} (hε : 0 < ε)
    (ht : ContinuousOn t {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1}) {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1)
    (h : ∀ y : ℝ, |y| < 1 → ε ≤ t (0, y)) :
    ∃ κ > 0, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → ‖q.1‖ ≤ κ → ε / 2 ≤ t q := by
  set K : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2}
  have hr : r₀ ^ 2 < 1 := pow_lt_one₀ hr₀.1.le hr₀.2 two_ne_zero
  have hKc : IsClosed K := isClosed_le (by fun_prop) continuous_const
  have hK : IsCompact K := by
    refine Metric.isCompact_of_isClosed_isBounded hKc
      (isBounded_iff_forall_norm_le.2 ⟨1, fun q hq => norm_prod_le_iff.2 ⟨?_, ?_⟩⟩)
    · exact (sq_le_one_iff₀ (norm_nonneg _)).1
        (by linarith [sq_nonneg q.2, show ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 from hq])
    · exact (sq_le_one_iff_abs_le_one q.2).1
        (by linarith [sq_nonneg ‖q.1‖, show ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 from hq])
  have h1 := (ht.mono fun q (hq : q ∈ K) => lt_of_le_of_lt hq hr).preimage_isClosed_of_isClosed hKc
    (isClosed_Iic (a := ε / 2))
  obtain ⟨κ, hκ, h2⟩ := (hK.of_isClosed_subset h1 inter_subset_left).exists_forall_le'
    (f := fun q => ‖q.1‖) (a := 0) (by fun_prop) fun q hq => norm_pos_iff.2 fun h0 => by
      have h2 : q.2 ^ 2 < 1 := by
        linarith [sq_nonneg ‖q.1‖, show ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 from hq.1]
      have h3 := h q.2 ((sq_lt_one_iff_abs_lt_one q.2).1 h2)
      rw [← h0] at h3
      linarith [show t q ≤ ε / 2 from hq.2]
  refine ⟨κ / 2, half_pos hκ, fun q hq hqκ => ?_⟩
  by_contra! h3
  linarith [h2 q ⟨hq, h3.le⟩]

/-- The time decreases along the axis, if it increases along the linear field. -/
private theorem mul_time_axis_le {σ : ℝ} {s : Set (ℂ × ℝ)} (hs : s = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1})
    {τ : ℂ × ℝ → ℝ} (hτ : ContDiffOn ℝ ∞ τ s)
    (hτ' : ∀ q ∈ s, q ≠ 0 → 0 < σ * fderiv ℝ τ q (q.1, -2 * q.2)) {y : ℝ} (hy : |y| < 1) :
    σ * τ (0, y) ≤ σ * τ 0 := by
  rcases eq_or_ne y 0 with rfl | hy0
  · exact le_rfl
  have hso : IsOpen s := by
    rw [hs]
    exact isOpen_lt (by fun_prop) continuous_const
  have h1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ((0 : ℂ), x * y) ∈ s := by
    rw [hs]
    change ‖(0 : ℂ)‖ ^ 2 + (x * y) ^ 2 < 1
    rw [norm_zero, zero_pow two_ne_zero, zero_add, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg y) (pow_le_one₀ hx.1 hx.2)).trans_lt
      ((sq_lt_one_iff_abs_lt_one y).2 hy)
  have h2 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun x : ℝ => σ * τ (0, x * y))
      (σ * fderiv ℝ τ (0, x * y) (0, y)) x := by
    have h2 : HasDerivAt (fun x : ℝ => ((0 : ℂ), x * y)) (0, y) x := by
      simpa using (hasDerivAt_const x (0 : ℂ)).prodMk ((hasDerivAt_id x).mul_const y)
    exact (((hτ.contDiffAt (hso.mem_nhds (h1 x hx))).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt x h2).const_mul σ
  have h3 := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1)
    (fun x hx => (h2 x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h2 x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => ?_) (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  · simpa only [one_mul, zero_mul, Prod.mk_zero_zero] using h3
  · rw [interior_Icc] at hx
    have hx' := Ioo_subset_Icc_self hx
    rw [(h2 x hx').deriv]
    have h4 := hτ' _ (h1 x hx') fun h => mul_ne_zero hx.1.ne' hy0 (congrArg Prod.snd h)
    have h5 : (((0 : ℂ), -2 * (x * y)) : ℂ × ℝ) = (-2 * x) • (0, y) := by
      refine Prod.ext (by simp) ?_
      simp
      ring
    rw [h5, map_smul, smul_eq_mul] at h4
    nlinarith [hx.1]

/-- The coordinates of the handles are small. -/
theorem eventually_mul_le_of_cube_eq {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 < κ) (B : ℝ) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ l : ℝ, ρ ^ 2 * l ^ 3 = μ ^ 2 → l * B ≤ κ := by
  have h1 : Tendsto (fun μ : ℝ => μ ^ 2 * B ^ 3) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Continuous fun μ : ℝ => μ ^ 2 * B ^ 3 := by fun_prop
    simpa using (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [h1.eventually_lt_const (by positivity : 0 < ρ ^ 2 * κ ^ 3)] with μ hμ l hl
  by_contra! h
  have h2 := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hκ.le three_ne_zero)
    (by positivity : 0 < ρ ^ 2)
  rw [mul_pow, ← mul_assoc, hl] at h2
  exact h2.not_gt hμ

/-- **Barriers exist in the flat balls**, for small handles. -/
theorem exists_isFlatBarrier [T2Space M] (hD : IsPlugDiagram a b c T)
    (hform : F.form = F₀.form) (hpage : F.page = F₀.page) (hw : 0 < w) (hd : 0 < d)
    (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₀ →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (hε : 0 < ε) (hδ : δ ∈ Ioo 0 δ₀)
    (hr : r ^ 2 + (w * r / (π * F₀.scale ^ 2)) ^ 2 < 1) {τ : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
    (hτ : ∀ j, ContDiffOn ℝ ∞ (τ j) (Sum.elim F₀.lower F₀.upper j).source)
    (hτ0 : ∀ j, τ j 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ j, ∀ p ∈ (Sum.elim F₀.lower F₀.upper j).source,
      F₀.winding (Sum.elim F₀.lower F₀.upper j p) = exp (2 * π / T * (τ j p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ (τ j) p (p.1, -2 * p.2)))
    {e : ℝ → ℝ} (he : ContDiff ℝ ∞ e) (he' : ∀ y, e y ≤ y ^ 2 ∧ (y ≠ 0 → 0 < e y))
    (heδ : ∀ y, |y| ≤ δ / 2 → e y = y ^ 2) {r₀ s₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1) (hs₀ : 0 < s₀)
    (H : Handle w d) {G : EuclideanSpace ℝ (Fin 3) → ℝ} (hG : ContDiff ℝ ∞ G)
    (hG' : ∀ p, H.radius (1 / 2) ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 → G p =
      (π * (p 0 ^ 2 + p 1 ^ 2) * p 2 / w) ^ 2 * (1 + 1 / (1 + (p 0 ^ 2 + p 1 ^ 2))))
    (hG0 : ∀ p, p 2 ≠ 0 → 0 < G p ∧ fderiv ℝ G p (H.vector (H.field p) p) < 0) (B' : ℝ) :
    ∃ B > B', (∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| ≤ H.stretch t ^ 2 →
        neckPoint w H.radius (z, t) ∈ ball 0 B) ∧
      ∃ k > 0, ∀ C, ∃ M₀ > 0, ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ N : AlignedField F A H P ν ε δ μ B,
        N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) →
        N.HasFlatLines F₀.scale r (Sum.elim F₀.lower F₀.upper) →
        ∃ m h, N.IsFlatBarrier F₀.scale r₀ s₀ B' (M₀ * μ ^ 3) (Sum.elim F₀.lower F₀.upper)
          (fun j => backTime (zeroSign j) ε (τ j)) e m G h ∧
            ∀ j, N.IsBarrierFactor (k * μ) C j (m j) := by
  have hρ := F₀.scale_pos
  have hf := F₀.isFlatZero
  set f := Sum.elim F₀.lower F₀.upper
  have hfs (j) : (f j).source = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1} := (hf j).source_eq
  obtain ⟨t, ht⟩ : ∃ t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ,
      t = fun j => backTime (zeroSign j) ε (τ j) := ⟨_, rfl⟩
  rw [← ht]
  have htc (j) : ContDiffOn ℝ ∞ (t j) (f j).source := ht ▸ contDiffOn_backTime (hτ j)
  -- the constants
  obtain ⟨c₁, hc₁, C₁, hturn⟩ := exists_turn_bounds (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (thin := thin) (T := T) (L := L) hw hd hδ.2 hν hP H
  obtain ⟨s, hs1, hsd, hB's⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop d).and
    (H.tendsto_radius.eventually_ge_atTop B'))).exists
  obtain ⟨B, hBB', hB, hneck⟩ := H.exists_neckPoint_mem_ball hw.le (s + 1) B'
  choose κ hκ hκt using fun j => exists_le_of_axis hε ((hfs j) ▸ (htc j).continuousOn) hr₀
    fun y hy => by
      have h1 := mul_time_axis_le (hfs j) (hτ j) (fun q hq => (hτF j q hq).2) hy
      rw [hτ0] at h1
      rw [ht]
      simp only [backTime]
      linarith
  obtain ⟨⟨κ₀, hκ₀⟩, hκκ⟩ := Finite.exists_ge fun j => (⟨κ j, hκ j⟩ : Ioi (0 : ℝ))
  replace hκκ (j) : κ₀ ≤ κ j := hκκ j
  have hκ₀' : 0 < κ₀ := hκ₀
  refine ⟨B, hBB', fun u hu z hz => hneck u ⟨hu.1, by linarith [hu.2]⟩ z hz, 64 * |C₁| + 1,
    by positivity, fun C => ?_⟩
  obtain ⟨M₀, hM₀, hfac⟩ := exists_barrierFactor H.contDiff_radius H.deriv_radius_pos
    (H.radius_pos le_rfl) (C₁ := C₁) (s := s) hc₁ (|C| * (64 * |C₁| + 1) / c₁)
  refine ⟨M₀, hM₀, ?_⟩
  have hev {k e : ℝ} (he : 0 < e) : ∀ᶠ μ in 𝓝[>] (0 : ℝ), k * μ < e :=
    (((continuous_const.mul continuous_id).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds).eventually_lt_const he
  filter_upwards [self_mem_nhdsWithin, hfac, eventually_mul_le_of_cube_eq hρ (lt_min hκ₀' (lt_min
    (by positivity : 0 < s₀ / 4) hr₀.1)) B, hev (k := 1) (half_pos hε), hev (k := 1) one_pos,
    hev (k := |C₁|) (Real.exp_pos (-2 * (s + 2)))] with μ hμ hfac hlB hμε hμ1 hμC N hflat hlines
  have hμ0 : 0 < μ := hμ
  replace hturn := hturn F A ε δ μ B hμ hδ.1 le_rfl N
  have hdelay (j) : μ / 16 ≤ N.delay j - μ * (s + 1) := by
    have h1 : C₁ * μ ^ 2 ≤ |C₁| * μ := by
      have h1 : μ ^ 2 ≤ μ := by nlinarith
      exact mul_le_mul (le_abs_self C₁) h1 (sq_nonneg μ) (abs_nonneg C₁)
    have h2 := Real.exp_lt_exp.1 (((hturn j).1.2.trans h1).trans_lt hμC)
    rw [div_lt_iff₀ hμ0] at h2
    linarith
  have hcore : H.core < B := by
    linarith [H.le_radius 0 le_rfl, H.strictMono_radius (by linarith : 0 < s + 1)]
  choose m hm hm0 hms hmt using fun j => hfac (N.delay j) (hturn j).1
  have hmd (j) (u) (hu : u < N.delay j) : 0 < deriv (m j) u := by
    obtain ⟨h1, -, -, -, h2, -⟩ := hmt j u hu
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < 8 * μ)).1 ((by positivity :
      0 < Real.exp (-2 * max u 0 / μ) * m j u ^ 2).trans_le h2)
  have him (j) (p : ℂ × ℝ) (hp : |p.1.im| ≤ δ) (hu : p.2 < N.delay j) :
      (N.turn j p).im ≤ |C₁| * Real.exp (-2 * max p.2 0 / μ) :=
    ((hturn j).2 p hp hu).2.trans (mul_le_mul_of_nonneg_right (le_abs_self C₁) (Real.exp_pos _).le)
  choose l E hl hlμ hE hEN using hflat.exists_linear
  -- the time
  have htd (j) (q) (hq : q ∈ (f j).source) (hq0 : q ≠ 0) :
      fderiv ℝ (t j) q (q.1, -2 * q.2) < 0 :=
    ht ▸ fderiv_backTime_neg (((hτ j).contDiffAt ((f j).open_source.mem_nhds hq)).differentiableAt
      (by simp)) ((hτF j q hq).2 hq0)
  have htN (j) (p) (hp : p ∈ lineDomain δ μ (-δ) (μ / 16)) :
      t j ((f j).symm (N.line j p)) = p.2 :=
    ht ▸ hlines.backTime_line hD hpage hw hd.le hμ0 hδ.1.le hr (hτ j) (hτ0 j)
      (fun q hq => (hτF j q hq).1) hp
  choose h hh hedge hline hhandle hrest using fun j => N.exists_flatBarrier hw hμ hδ.1 hform.symm hf
    hρ hlines hr j (hl j) (hlμ j) (fun p => ⟨(hE j p).1, (hE j p).2.1, (hE j p).2.2.1⟩) (hEN j) hs1
    hB's hB hneck (hdelay j) hM₀ hG hG' hG0 (hm j) (hms j) (fun u hu => ⟨(hmt j u hu).1, hmd j u hu,
      (hmt j u hu).2.1, (hmt j u hu).2.2.1⟩) he he' heδ (htc j) (htd j) (htN j) hr₀.2
    (fun q hq hq1 => by
      linarith [hκt j q hq (hq1.trans ((hlB _ (hlμ j)).trans ((min_le_left _ _).trans (hκκ j))))])
    hs₀ ((hlB _ (hlμ j)).trans ((min_le_right _ _).trans (min_le_left _ _)))
    ((hlB _ (hlμ j)).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨m, h, ⟨hh, hedge, hline, fun j p hp => ?_, fun j q hq h0 => ((hrest j q hq).1 h0).1,
    fun j q hq h0 hqN => ((hrest j q hq).1 h0).2 fun p hp hpq => hqN ⟨p, hp, ?_⟩,
    fun j q hq hs hqN => ((hrest j q hq).2 hs hqN).1,
    fun j q hq hs hqN => ((hrest j q hq).2 hs hqN).2⟩, fun j => ⟨hm j, hm0 j,
      fun u hu => ⟨(hmt j u hu).1, hmd j u hu⟩, fun u hu => (hmt j u hu).2.2.2.1,
      fun u hu => (hmt j u hu).2.2.2.2.1, fun p hp hu => ?_, fun p hp hu => ?_, fun p hp hu => ?_⟩⟩
  · have h1 := hEN j p (ball_subset_ball hBB'.le hp)
    have h2 : E j p ∈ (f j).source := by
      rw [hfs]
      change ‖(E j p).1‖ ^ 2 + (E j p).2 ^ 2 < 1
      have h2 : (l j * ‖p‖) ^ 2 < 1 := pow_lt_one₀ (by have := hl j; positivity) h1.1 two_ne_zero
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h2
      rw [(hE j p).1, (hE j p).2.1]
      linarith
    rw [h1.2, (f j).left_inv h2]
    exact hhandle j p hp
  · rw [(hEN j p (closedBall_subset_ball hcore hp)).2, hpq]
  · have h1 := mul_pos hμ0 (hmd j p.2 hu)
    calc 8 * (N.turn j p).im * m j p.2 ^ 2
        ≤ 8 * (|C₁| * Real.exp (-2 * max p.2 0 / μ)) * m j p.2 ^ 2 := by
          gcongr
          exact him j p hp hu
      _ = 8 * |C₁| * (Real.exp (-2 * max p.2 0 / μ) * m j p.2 ^ 2) := by ring
      _ ≤ 8 * |C₁| * (8 * μ * deriv (m j) p.2) :=
          mul_le_mul_of_nonneg_left (hmt j p.2 hu).2.2.2.2.1 (by positivity)
      _ ≤ (64 * |C₁| + 1) * μ * deriv (m j) p.2 := by linarith
  · have h1 := hmd j p.2 hu.2
    have h2 := ((hturn j).2 p hp hu.2).1
    rw [max_eq_left hu.1.le] at h2
    calc C * ((64 * |C₁| + 1) * μ) ≤ |C| * ((64 * |C₁| + 1) * μ) := by
          gcongr
          exact le_abs_self C
      _ = μ * (c₁ * (|C| * (64 * |C₁| + 1) / c₁)) := by field_simp
      _ ≤ μ * (c₁ * (Real.exp (-2 * p.2 / μ) * deriv (m j) p.2)) := by
          gcongr
          exact (hmt j p.2 hu.2).2.2.2.2.2.1 hu.1
      _ = μ * (c₁ * Real.exp (-2 * p.2 / μ)) * deriv (m j) p.2 := by ring
      _ ≤ μ * (N.turn j p).im * deriv (m j) p.2 := by gcongr
  · have h1 := hmd j p.2 hu.2
    calc μ ^ 2 * (N.turn j p).im * deriv (m j) p.2
        ≤ μ ^ 2 * (|C₁| * Real.exp (-2 * max p.2 0 / μ)) * deriv (m j) p.2 := by
          gcongr
          exact him j p hp hu.2
      _ = |C₁| * μ * (μ * (Real.exp (-2 * max p.2 0 / μ) * deriv (m j) p.2)) := by ring
      _ ≤ |C₁| * μ * 10 := by
          gcongr
          exact (hmt j p.2 hu.2).2.2.2.2.2.2
      _ ≤ (64 * |C₁| + 1) * μ := by
          have h2 := mul_nonneg (abs_nonneg C₁) hμ0.le
          linarith

end SeibergWitten.HeegaardPlug
