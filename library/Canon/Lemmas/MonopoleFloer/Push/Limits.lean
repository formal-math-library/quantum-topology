/-
Limits of critical points of monopole Floer theory that are pushed off the boundary of the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Push.Convergence
import Canon.Lemmas.MonopoleFloer.Push.RadialTame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Decay.GradientBound
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Limits of pushed critical points

At a pushed critical point the gradient of the old functional is a bounded multiple of the spinor.
So the pairs below subconverge to a zero of this gradient.  If it is irreducible, the points
converge to the critical point over it.  If it is reducible, they converge to an eigenspinor, and
their radii are those at which the hill has minus the eigenvalue as its height.

## Main results

* `MonopoleFloer.IsPush.gradient_blowDown_eq`: the gradient at a pushed critical point.
* `MonopoleFloer.exists_tendsToPair_of_isCriticalPoint`: the limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter FurtherProofs.MonopoleKnot
open SeibergWitten

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0

omit [ConnectedSpace Y] in
/-- **Zeros of gradients converge** in suitable gauges and for a subsequence, if the perturbations
form a tame family. -/
theorem exists_subseq_tendsto_of_isTameFamily {p : ℕ → Field Y → Field Y}
    (hp : IsTameFamily he u ⊤ fun n _ => p n) {x : ℕ → Field Y} (hx : ∀ n, IsSmoothField (x n))
    (h0 : ∀ᶠ n in atTop, gradient he u (p n) (x n) = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ y, IsSmoothField y ∧ ∀ k, Tendsto (fun n =>
        fieldNorm e k (gaugeField he u (g n) (x (φ n)) - y)) atTop (𝓝 0) := by
  have hx0 (n : ℕ) : timeDeriv 1 (fun _ : ℝ => x n) = 0 := funext fun t =>
    Prod.ext (funext fun y => by simp [timeDeriv]) (funext fun y => by simp [timeDeriv])
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := hp.exists_tendsToPath he hu hu0
    (isClosed_Icc (a := (0 : ℝ)) (b := 1)) ordConnected_Icc (nonempty_Icc.2 zero_le_one)
    (E := fun _ _ => 0) (z := fun n _ => x n) (fun n => isSmoothFamily_const (hx n))
    (fun a ha b hb hab => h0.mono fun n hn => ⟨⟨isSmoothFamily_const (hx n), fun t _ => by
      rw [hx0, hn]; simp⟩, by simp [hx0, fieldNorm, derivNormSq]⟩)
  refine ⟨φ, hφ, g, hg, w 0, isSmoothField_slice hw 0, fun k => tendsto_order.2
    ⟨fun a ha => .of_forall fun n => ha.trans_le (Real.sqrt_nonneg _), fun ε hε => ?_⟩⟩
  refine (h.eventually_fieldNorm_le he (fun n => isSmoothFamily_const (isSmoothField_gaugeField
    (contMDiff_direction he u hu hu0) (hg n) (hx (φ n)))) hw (a := 0) (b := 1) (by norm_num)
      (by norm_num) (by norm_num) k (half_pos hε)).mono fun n hn => ?_
  exact (hn 0 (by norm_num)).trans_lt (half_lt_self hε)

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- The gradient of a function of the norm of the spinor below a point of the blow-up. -/
theorem radialTerm_blowDown (κ : ℝ → ℝ) {c : BlownUp Y} (hc : IsConfiguration e c) :
    radialTerm e κ c.blowDown = (0, κ (c.radius ^ 2) • c.blowDown.2) := by
  have h : ∫ y, ‖c.blowDown.2 y‖ ^ 2 ∂frameVolume e = c.radius ^ 2 := by
    simp only [BlownUp.blowDown, Pi.smul_apply, norm_smul, mul_pow, integral_const_mul, hc.2.2,
      mul_one, Real.norm_eq_abs, sq_abs]
  rw [radialTerm, h]

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] hu hu0 in
/-- **The gradient at a pushed critical point** is a multiple of the spinor. -/
theorem IsPush.gradient_blowDown_eq {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) {δ : ℕ → ℝ}
    {q' : ℕ → Field Y → Field Y} (hq' : IsPush e k q δ q') {n : ℕ} {c : BlownUp Y}
    (hc : IsCriticalPoint he u (q' n) c) (hr : 0 < c.radius) :
    gradient he u q c.blowDown = (0, -k (min (c.radius ^ 2 / δ n ^ 2) 1) • c.blowDown.2) := by
  have h1 := ((isCriticalPoint_iff hc.1 hr.ne').1 hc).gradient_eq_zero
  rw [hq'.eq_add, gradient_eq_add, Pi.add_apply, ← add_assoc, ← gradient_eq_add,
    radialTerm_blowDown _ hc.1] at h1
  have h2 : k (min (c.radius ^ 2 / δ n ^ 2) 1) = k (c.radius ^ 2 / δ n ^ 2) := by
    obtain h | h := le_total (c.radius ^ 2 / δ n ^ 2) 1
    · rw [min_eq_left h]
    · rw [min_eq_right h, hk.eq_zero _ h, hk.eq_zero _ le_rfl]
  rw [h2]
  refine (eq_neg_of_add_eq_zero_left h1).trans (Prod.ext (by simp) (by simp))

variable (hq : IsTame he u q) (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  {k : ℝ → ℝ} {C K : ℝ} (hk : IsHillProfile k C K) {δ : ℕ → ℝ} {q' : ℕ → Field Y → Field Y}
  (hq' : IsPush e k q δ q')

include hq hk hq'

/-- **Pushed critical points converge below the blow-up** to a zero of the gradient. -/
private theorem exists_subseq_tendsto_blowDown {c : ℕ → BlownUp Y}
    (h : ∀ n, IsCriticalPoint he u (q' n) (c n)) (hr : ∀ n, 0 < (c n).radius) {s : ℝ}
    (hs : Tendsto (fun n => min ((c n).radius ^ 2 / δ n ^ 2) 1) atTop (𝓝 s)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ y, IsSmoothField y ∧ gradient he u q y = 0 ∧ ∀ m, Tendsto (fun n =>
        fieldNorm e m (((c (φ n)).gauge (e := e) he u (g n)).blowDown - y)) atTop (𝓝 0) := by
  set t : ℕ → ℝ := fun n => min ((c n).radius ^ 2 / δ n ^ 2) 1
  have h1 (n : ℕ) : gradient he u q (c n).blowDown = (0, -k (t n) • (c n).blowDown.2) :=
    hq'.gradient_blowDown_eq hk (h n) (hr n)
  have hkt : Tendsto (fun n => k (t n)) atTop (𝓝 (k s)) :=
    (hk.contDiff.continuous.tendsto s).comp hs
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (2 - r)
  have hχ : IsTame he u (radialTerm e χ) := isTame_radialTerm hu hu0
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)) (R := 2)
      fun r hr => Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hr)
  have hp : IsTameFamily he u ⊤ fun n _ x => q x + k (t n) • radialTerm e χ x := by
    refine (isTameFamily_const he hu hu0 hq).add hu hu0 ((isTameFamily_const he hu hu0 hχ).smul
      hu hu0 (β := fun n _ => k (t n)) (β₀ := fun _ => k s) (fun _ => contDiff_const)
        (fun i => ?_) fun i => ?_)
    · obtain ⟨B, hB⟩ := hkt.abs.bddAbove_range
      refine ⟨B, fun n r => ?_⟩
      rw [iteratedDeriv_const]
      split_ifs
      · exact hB ⟨n, rfl⟩
      · exact abs_zero.trans_le ((abs_nonneg _).trans (hB ⟨n, rfl⟩))
    · have h2 (r : ℝ) : iteratedDeriv i (fun _ : ℝ => r) = fun _ => if i = 0 then r else 0 :=
        funext fun _ => iteratedDeriv_const
      simp only [h2]
      refine (tendstoUniformlyOn_univ.1 (Tendsto.tendstoUniformlyOn_const ?_ _)
        ).tendstoLocallyUniformly
      split_ifs
      exacts [hkt, tendsto_const_nhds]
  have h2 : ∀ᶠ n in atTop, gradient he u (fun x => q x + k (t n) • radialTerm e χ x)
      (c n).blowDown = 0 := by
    filter_upwards [hq'.tendsto.eventually_le_const one_pos] with n hn
    have h3 : k (t n) * χ ((c n).radius ^ 2) = k (t n) := by
      obtain h3 | h3 := le_total ((c n).radius ^ 2) 1
      · rw [show χ ((c n).radius ^ 2) = 1 from
          Real.smoothTransition.one_of_one_le (le_sub_comm.1 (h3.trans (by norm_num))), mul_one]
      · have h4 : t n = 1 := min_eq_right ((one_le_div (by have := hq'.pos n; positivity)).2
          ((pow_le_one₀ (hq'.pos n).le hn).trans h3))
        rw [h4, hk.eq_zero 1 le_rfl, zero_mul]
    rw [gradient_eq_add, ← add_assoc, ← gradient_eq_add, h1, radialTerm_blowDown _ (h n).1]
    refine Prod.ext (by simp) ?_
    simp [smul_smul, h3]
  have hx (n : ℕ) : IsSmoothField (c n).blowDown :=
    ((isCriticalPoint_iff (h n).1 (hr n).ne').1 (h n)).smooth
  obtain ⟨φ, hφ, g, hg, y, hy, hlim⟩ := exists_subseq_tendsto_of_isTameFamily hu hu0 hp hx h2
  refine ⟨φ, hφ, g, hg, y, hy, ?_, fun m => by simpa only [blowDown_gauge] using hlim m⟩
  -- the gradient tends to zero
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨ε, hε, D, hD, hD'⟩ := exists_fieldNorm_gradient_near hu hu0 hq le_rfl hy
  obtain ⟨B, hB⟩ := hkt.abs.bddAbove_range
  have h3 (n : ℕ) : fieldNorm e 0 (gradient he u q (gaugeField he u (g n) (c (φ n)).blowDown)) ≤
      B * δ (φ n) := by
    have h4 : ((0, -k (t (φ n)) • (c (φ n)).blowDown.2) : Field Y) =
        (-k (t (φ n)) * (c (φ n)).radius) • (0, (c (φ n)).spinor) :=
      Prod.ext (by simp) (by simp [BlownUp.blowDown, smul_smul])
    have h5 : fieldNorm e 0 (0, (c (φ n)).spinor) = 1 := by
      simp [fieldNorm, derivNormSq, (h (φ n)).1.2.2]
    rw [gradient_gaugeField hq hu0 hn (hg n) (hx _), fieldNorm_zero_turnField hu0 (hg n), h1, h4,
      fieldNorm_smul he 0 (x := (0, _)) ⟨contMDiff_const, (h _).1.1.2⟩, h5, mul_one, abs_mul,
      abs_neg, abs_of_nonneg (h _).1.2.1]
    obtain h6 | h6 := le_total (c (φ n)).radius (δ (φ n))
    · exact mul_le_mul (hB ⟨φ n, rfl⟩) h6 (h _).1.2.1 ((abs_nonneg _).trans (hB ⟨φ n, rfl⟩))
    · have h7 : t (φ n) = 1 := min_eq_right ((one_le_div (by have := hq'.pos (φ n); positivity)).2
        (pow_le_pow_left₀ (hq'.pos _).le h6 2))
      rw [h7, hk.eq_zero 1 le_rfl, abs_zero, zero_mul]
      exact mul_nonneg ((abs_nonneg _).trans (hB ⟨φ n, rfl⟩)) (hq'.pos _).le
  have h4 := ((hlim 3).const_mul D).add ((hq'.tendsto.comp hφ.tendsto_atTop).const_mul B)
  simp only [mul_zero, add_zero] at h4
  have h5 {z : Field Y} (hz : IsSmoothField z) : IsSmoothField (gradient he u q z) :=
    isSmoothField_apply (isSmoothMap_gradient hn hq.smooth) hz
  have h6 : IsSmoothField (0 : Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  refine eq_of_fieldNorm_sub_le_zero he (h5 hy) h6 (k := 0)
    (ge_of_tendsto h4 (((hlim 2).eventually_le_const hε).mono fun n hnε => ?_))
  have h7 := isSmoothField_gaugeField hn (hg n) (hx (φ n))
  refine (fieldNorm_sub_le he (h5 hy) (h5 h7) h6 0).trans (add_le_add ?_ ?_)
  · rw [fieldNorm_sub_comm he (h5 hy) (h5 h7)]
    exact (fieldNorm_zero_le 2 _).trans (hD' _ h7 hnε)
  · rw [sub_zero]
    exact h3 n

include hc in
/-- **Pushed critical points subconverge** to critical points, off the boundary or in the range of
the hill. -/
theorem exists_tendsToPair_of_isCriticalPoint {c : ℕ → BlownUp Y}
    (h : ∀ n, IsCriticalPoint he u (q' n) (c n)) (hr : ∀ n, 0 < (c n).radius) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧ ∃ c₀,
      IsCriticalPoint he u q c₀ ∧
      TendsToPair e (fun n => (c (φ n)).gauge (e := e) he u (g n)) c₀ ∧
      (0 < c₀.radius ∨ ∃ s ∈ Ico 0 1, k s = -rate he u q c₀ ∧
        Tendsto (fun n => (c (φ n)).radius ^ 2 / δ (φ n) ^ 2) atTop (𝓝 s)) := by
  have hn := contMDiff_direction he u hu hu0
  set t : ℕ → ℝ := fun n => min ((c n).radius ^ 2 / δ n ^ 2) 1
  have ht (n : ℕ) : t n ∈ Icc (0 : ℝ) 1 := ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hx (n : ℕ) : IsSmoothField (c n).blowDown :=
    ((isCriticalPoint_iff (h n).1 (hr n).ne').1 (h n)).smooth
  obtain ⟨s, hs, φ₁, hφ₁, hlim₁⟩ := isCompact_Icc.tendsto_subseq ht
  have hq₁ : IsPush e k q (δ ∘ φ₁) (q' ∘ φ₁) :=
    ⟨fun n => hq'.pos _, hq'.tendsto.comp hφ₁.tendsto_atTop, fun n => hq'.eq_add _⟩
  obtain ⟨φ₂, hφ₂, g, hg, y, hy, hy0, hlim⟩ := exists_subseq_tendsto_blowDown hu hu0 hq hk hq₁
    (c := c ∘ φ₁) (fun n => h _) (fun n => hr _) hlim₁
  set c' : ℕ → BlownUp Y := fun n => (c (φ₁ (φ₂ n))).gauge (e := e) he u (g n)
  have hc' (n : ℕ) : IsConfiguration e (c' n) := by
    have h1 (y : Y) := norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu0 y)) ((hg n).2 y)
    refine ⟨isSmoothField_gaugeField hn (hg n) (h _).1.1, (h _).1.2.1, ?_⟩
    simpa only [c', BlownUp.gauge, gaugeField, BlownUp.spinor_mk, h1] using (h _).1.2.2
  have hr' (n : ℕ) : 0 < (c' n).radius := hr _
  by_cases hy2 : y.2 = 0
  · obtain ⟨a, b⟩ := y
    obtain rfl : b = 0 := hy2
    have ha := (isMorse_of_isNondegenerate hu hu0 hq hc).isMorseAt _ (mem_univ _) ⟨hy, hy0⟩
    obtain ⟨ψ, hψ, w, hw, hw', h1⟩ := exists_subseq_tendsToPair hu hu0 hq ha hc' hr' hlim
      (((hk.contDiff.continuous.tendsto s).comp (hlim₁.comp hφ₂.tendsto_atTop)).neg) fun n => by
        rw [blowDown_gauge, gradient_gaugeField hq hu0 hn (hg n) (hx _),
          hq'.gradient_blowDown_eq hk (h _) (hr _)]
        exact funext fun y => spinorSMul_smul ..
    have h2 : s < 1 := hs.2.lt_of_ne fun h2 => by
      have h3 := ((isNondegenerate_reducible_iff hu hu0 hq hw).1 (hc _ hw)).2.1
      rw [hw', h2, hk.eq_zero 1 le_rfl, neg_zero] at h3
      exact h3 rfl
    have h3 := hlim₁.comp (hφ₂.comp hψ).tendsto_atTop
    refine ⟨φ₁ ∘ φ₂ ∘ ψ, hφ₁.comp (hφ₂.comp hψ), g ∘ ψ, fun n => hg _, _, hw, h1,
      .inr ⟨s, ⟨hs.1, h2⟩, by rw [hw', neg_neg], h3.congr' ?_⟩⟩
    filter_upwards [h3.eventually_lt_const h2] with n hn
    exact min_eq_left_of_lt (lt_of_not_ge fun h4 => hn.not_ge (min_eq_right h4).ge)
  · exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, g, hg, blowUp e y, IsMonopole.isCriticalPoint ⟨⟨hy, hy0⟩, hy2⟩,
      tendsToPair_blowUp he hc' (fun n => (hr' n).ne') hy hy2 hlim,
      .inl (isConfiguration_blowUp he hy hy2).2⟩

end MonopoleFloer
