/-
Phases between solutions with the same zeros in the tube of an orbit.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.PhaseOfLength
import Canon.Lemmas.SeibergWitten.VortexEnd.SlopeBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatLine
import Canon.Lemmas.SeibergWitten.VortexPosition.MovingTubeBall
import Canon.Lemmas.SeibergWitten.VortexPosition.RootsNear
import Canon.Lemmas.SeibergWitten.VortexPosition.TubeLength

/-!
# Phases in the tube of an orbit

If the zeros of two solutions in the tube of an orbit are near the same sheets, then the solutions
differ by a phase far out on the ends, and near the orbit.

## Main result

* `SeibergWitten.VortexPosition.exists_hasPhaseNear_of_hasRootsNear`
-/

open Complex EmbeddedContact EmbeddedContact.Ends Filter Manifold Metric Set Topology
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.VortexEnd SeibergWitten.VortexLine
open scoped ContDiff Matrix Quaternion

noncomputable section

namespace SeibergWitten

/-- Coordinates with larger constants. -/
private theorem MovingPath.IsFieldChart.of_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}
    {K K' : ℝ} {V : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (h : IsFieldChart he v K V Φ J) (hK : K ≤ K') : IsFieldChart he v K' V Φ J :=
  ⟨h.contMDiffOn, h.injOn, h.contDiffOn, h.isNearlyStandard.of_le hK, h.boxQuaternion_apply,
    fun p hp x => (h.norm_le p hp x).trans (by gcongr),
    fun p hp k hk => (h.norm_iteratedFDeriv_le p hp k hk).trans hK⟩

namespace VortexPosition

/-- The sheets of a curve are nearly parallel to the orbit far out on its ends. -/
private theorem exists_norm_append_sub_le {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (k : ℕ) (ρ : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ M, ∀ c : ℂ, M ≤ c.re → ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ i,
      ‖Fin.append (0 : Fin k → ℂ) (a · (c + ζ)) i - Fin.append (0 : Fin k → ℂ) (a · c) i‖ ≤
        η * ‖ζ‖ := by
  obtain ⟨M, hM, h⟩ := ha.exists_norm_iteratedDeriv_le 1 hη
  refine ⟨M + |ρ| + 1, fun c hc ζ hζ i => ?_⟩
  have h1 {c' : ℂ} (hc' : c' ∈ ball c |ρ|) : M < c'.re := by
    have h2 := (abs_le.1 ((abs_re_le_norm _).trans (mem_ball_iff_norm.1 hc').le)).1
    rw [sub_re] at h2
    linarith
  induction i using Fin.addCases with
  | left i => simpa using by positivity
  | right i =>
    simp only [Fin.append_right]
    have h2 := (convex_ball c |ρ|).norm_image_sub_le_of_norm_deriv_le (f := a i) (C := η)
      (fun c' hc' => (ha.differentiableOn i).differentiableAt
        ((isOpen_lt continuous_const continuous_re).mem_nhds (hM.trans_lt (h1 hc'))))
      (fun c' hc' => by simpa using h i c' (h1 hc')) (x := c) (y := c + ζ)
      (mem_ball_self (by
        have := (norm_nonneg ζ).trans_lt (mem_ball_zero_iff.1 hζ)
        positivity))
      (mem_ball_iff_norm.2 (by
        rw [add_sub_cancel_left]
        exact (mem_ball_zero_iff.1 hζ).trans_le (le_abs_self ρ)))
    rwa [add_sub_cancel_left] at h2

/-- On bounded parts of the ends the sheets are not near the orbit. -/
private theorem exists_le_norm_sheet {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (hτ : 0 < τ) (h0 : ∀ b : ℂ, S < b.re → ∀ i, a i b ≠ 0) (M : ℝ) :
    ∃ δ > 0, ∀ i b, S + 1 ≤ b.re → b.re ≤ M → δ ≤ ‖a i b‖ := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  let N : ℂ → ℝ := fun b => ∑ i, ‖a i b‖⁻¹
  have h3 {x : ℝ} (hx : S < x) : Function.Periodic (fun t : ℝ => N ⟨x, t⟩) τ := fun t => by
    have h4 (i : Fin m) : ‖a i ⟨x, t + τ⟩‖ = ‖a (σ i) ⟨x, t⟩‖ := by
      have h5 : (⟨x, t + τ⟩ : ℂ) = ⟨x, t⟩ + τ * I := Complex.ext (by simp) (by simp)
      rw [h5, hσ i _ hx, norm_mul, ← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I, one_mul]
    simp only [N, h4]
    exact Equiv.sum_comp σ fun i => ‖a i ⟨x, t⟩‖⁻¹
  have h4 : IsCompact ((fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) '' Icc (S + 1) M ×ˢ Icc 0 τ) :=
    (isCompact_Icc.prod isCompact_Icc).image equivRealProdCLM.symm.continuous
  have h5 {b : ℂ} (hb : b ∈ (fun q : ℝ × ℝ => (⟨q.1, q.2⟩ : ℂ)) '' Icc (S + 1) M ×ˢ Icc 0 τ) :
      S < b.re := by
    obtain ⟨q, hq, rfl⟩ := hb
    change S < q.1
    linarith [hq.1.1]
  obtain ⟨C, hC⟩ := h4.exists_bound_of_continuousOn (f := N) (continuousOn_finsetSum _ fun i _ =>
    ((ha.differentiableOn i).continuousOn.mono fun b hb => h5 hb).norm.inv₀ fun b hb =>
      norm_ne_zero_iff.2 (h0 b (h5 hb) i))
  refine ⟨(|C| + 1)⁻¹, by positivity, fun i b hb hbM => ?_⟩
  have h6 : S < b.re := by linarith
  have h7 : 0 < ‖a i b‖ := norm_pos_iff.2 (h0 b h6 i)
  obtain ⟨y, hy, h8⟩ := (h3 h6).exists_mem_Ico₀ hτ b.im
  have h9 := Finset.single_le_sum (f := fun i => ‖a i b‖⁻¹) (fun _ _ => by positivity)
    (Finset.mem_univ i)
  exact inv_le_of_inv_le₀ h7 (h9.trans (h8.trans_le (((le_abs_self _).trans (hC _ ⟨(b.re, y),
    ⟨⟨hb, hbM⟩, Ico_subset_Icc_self hy⟩, rfl⟩)).trans (by linarith [le_abs_self C]))))

/-- If the zeros of functions on the fibres are near the sheets, then those near the orbit are near
its multiple. -/
private theorem exists_hasRootsNear_core {τ φ S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ}
    {a' : Fin q' → ℂ → ℂ} (hs : IsStableTube τ φ S k a a') {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {w : ℕ → ℂ → ℂ → ℂ} {S' d d₀ : ℝ} (hS : S ≤ S') (hd : 0 < d) (hd₀ : 0 < d₀)
    (hw : ∀ η > 0, ∀ᶠ n in atTop,
      (∀ c : ℂ, S' < c.re →
        HasRootsNear (w n c) d (η / √(r n)) (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (w n (-c)) d (η / √(r n)) (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
      ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w n c) d₀ (η / √(r n)) (0 : Fin k → ℂ)) (M : ℝ) :
    ∃ ρ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ c : ℂ, |c.re| ≤ M →
      HasRootsNear (w n c) ρ (η / √(r n)) (0 : Fin k → ℂ) := by
  obtain ⟨t, ht, h1⟩ := exists_le_norm_sheet hs.isSheets hs.pos (fun b hb => (hs.ne_zero b hb).1) M
  obtain ⟨t', ht', h2⟩ := exists_le_norm_sheet hs.isSheets_neg hs.pos
    (fun b hb => (hs.ne_zero b hb).2) M
  obtain ⟨ρ, hρ0, hρ⟩ := exists_between (lt_min hd₀ (lt_min hd (lt_min (half_pos ht)
    (half_pos ht'))))
  simp only [lt_min_iff] at hρ
  refine ⟨ρ, hρ0, fun η hη => ?_⟩
  have h4 : Tendsto (fun n => η / √(r n)) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp hr).const_div_atTop η
  filter_upwards [hw η hη, h4.eventually_le_const (lt_min (half_pos ht) (half_pos ht'))]
    with n h5 h6 c hc
  have h7 : 0 ≤ η / √(r n) := by positivity
  rw [le_min_iff] at h6
  rw [abs_le] at hc
  rcases lt_or_ge |c.re| (S' + 1) with h8 | h8
  · exact (h5.2 c h8).mono hρ.1.le le_rfl
  rcases le_abs.1 h8 with h8 | h8
  · exact ((h5.1 c (by linarith)).1.mono hρ.2.1.le le_rfl).of_append h7 fun i => by
      linarith [h1 i c (by linarith) hc.2]
  · have h9 := (h5.1 (-c) (by rw [neg_re]; linarith)).2
    rw [neg_neg] at h9
    exact (h9.mono hρ.2.1.le le_rfl).of_append h7 fun i => by
      linarith [h2 i (-c) (by rw [neg_re]; linarith) (by rw [neg_re]; linarith)]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {ν : ℝ}

/-- The part along the field of a multiple of a path. -/
theorem tubeSection_smul (z : ℝ → MonopoleFloer.Field Y) (s : ℝ) (p : ℂ × ℂ) :
    tubeSection he u T ν (fun t => ((z t).1, s • (z t).2)) p = s * tubeSection he u T ν z p := by
  have h1 (t : ℝ) (y : Y) :
      alphaPath he u (fun _ => ![1, 0, 0]) (fun t => ((z t).1, s • (z t).2)) t y =
        s • alphaPath he u (fun _ => ![1, 0, 0]) z t y := by
    simp only [alphaPath, alphaPart, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, smul_sub,
      smul_comm s]
  exact (congrArg (spinorInner _ · _) (h1 _ _)).trans (spinorInner_smul_left _ _ _ _)

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hT : T.IsAdapted he u (fun _ => ![1, 0, 0]) 0) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hdir hn hν

/-- **Phases from lengths** in the tube. -/
theorem exists_hasPhaseNear_flatBox (κ : ℝ) {t R : ℝ} (ht : t ∈ Ioc 0 1) (htT : t ≤ T.period / 2)
    (hR : R ≤ T.radius) : ∃ K' : ℝ, 0 < K' ∧ ∀ {ε X : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ r, C ≤ r →
      ∀ z : Fin 2 → ℝ → MonopoleFloer.Field Y,
        (∀ j, IsBoundedOnTube he u T κ R r fun t => ((z j t).1, (√r)⁻¹ • (z j t).2)) →
        ∀ c x : ℂ, ‖x‖ + 2 * t ≤ R →
          (∀ p ∈ ball (0 : ℂ × ℂ) t, let q := T.flatBox ν (c + p.1, x + p.2)
            C * |‖alphaPath he u (fun _ => ![1, 0, 0]) (z 0) q.1 q.2‖ -
              ‖alphaPath he u (fun _ => ![1, 0, 0]) (z 1) q.1 q.2‖| ≤ √r) →
          HasPhaseNear he u K' X ε √r (z 0) (z 1) (T.flatBox ν (c, x)) := by
  by_cases htR : t < T.radius
  swap
  · exact ⟨1, one_pos, fun _ => ⟨1, one_pos, fun r _ z _ c x hx => absurd
      (by linarith [norm_nonneg x, ht.1]) htR⟩⟩
  have hv1 (_ : Y) : (![1, 0, 0] : Fin 3 → ℝ) ⬝ᵥ ![1, 0, 0] = 1 := by simp
  obtain ⟨D, hD⟩ := MovingPath.exists_isFieldAt_const he (l := fun _ => 1)
    (v := fun _ => ![1, 0, 0]) contMDiff_const contMDiff_const (fun _ => one_pos) hv1
  obtain ⟨K₀, h0⟩ := exists_isFieldChart_flatBox (he := he) hν htR htT
  obtain ⟨K₁, h1⟩ := exists_setIntegral_flatBox_le (he := he) (u := u) hν κ ht htT hR
  obtain ⟨K', hK', h2⟩ := MovingPath.exists_hasPhaseNear_of_norm_sub_le (he := he) hdir hn D κ
    (max 1 (max K₀ K₁)) ht.1
  refine ⟨K', hK', fun {ε X} hε => ?_⟩
  obtain ⟨C, hC, h3⟩ := h2 (X := X) hε
  refine ⟨C, hC, fun r hr z hz c x hx hl => ?_⟩
  have hr0 : 0 ≤ r := hC.le.trans hr
  have h4 := h3 r √r (fun _ _ => 1) (fun _ _ => ![1, 0, 0]) z
    (fun p => T.flatBox ν (c + p.1, x + p.2)) _ 0 hr
    (le_mul_of_one_le_left (Real.sqrt_nonneg r) (le_max_left _ _))
    (le_mul_of_one_le_left (Real.sqrt_nonneg r) (le_max_left _ _))
    (ball_subset_ball (by linarith [ht.2])) ((h0 c x (by linarith [ht.1])).of_le
      ((le_max_left _ _).trans (le_max_right _ _))) (fun p hp => ⟨hD _ _, fun j => ?_⟩)
    ((h1 r hr0 _ (hz 0) c x hx).trans ((le_max_right _ _).trans (le_max_right _ _))) hl
  · simpa using h4
  · refine (hz j).isBoundedAt _ ((c + p.1).im, exp (ν * (c + p.1).im * I) * (x + p.2))
      ((LinearTube.norm_exp_mul_snd ν (c + p.1, x + p.2)).trans_lt ?_)
    have h5 := (norm_snd_le p).trans_lt (mem_ball_zero_iff.1 hp)
    linarith [norm_add_le x p.2, ht.1]

include hT

/-- **In the tube** two solutions with the same zeros have nearly the same length, where the sheets
are nearly parallel to the orbit. -/
theorem eventually_abs_norm_sub_norm_le {κ R : ℝ} {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    (hR : R ≤ T.radius) {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ j, ∀ᶠ n in atTop, IsBoundedOnTube he u T κ R (r n) (z j n)) {l : Filter ℂ}
    [l.IsCountablyGenerated] {ρ : ℝ} (hρ : ρ ∈ Ioo 0 R) {m : ℕ} {y : ℂ → Fin m → ℂ}
    (hy : ∀ η > 0, ∀ᶠ c in l, ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ i, ‖y (c + ζ) i - y c i‖ ≤ η * ‖ζ‖)
    (hw : ∀ η > 0, ∀ᶠ p : ℕ × ℂ in atTop ×ˢ l, ∀ ζ ∈ ball (0 : ℂ) ρ, ∀ j,
      HasRootsNear (fun x => tubeSection he u T ν (z j p.1) (p.2 + ζ, x)) ρ (η / √(r p.1))
        (y (p.2 + ζ))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ × ℂ in atTop ×ˢ l, ∀ x : ℂ, ‖x‖ ≤ ρ / 4 →
      |‖tubeSection he u T ν (z 0 p.1) (p.2, x)‖ - ‖tubeSection he u T ν (z 1 p.1) (p.2, x)‖| ≤
        δ := by
  by_contra h
  obtain ⟨p, hp, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at h1
  choose x hx h1 using h1
  have hp1 : Tendsto (fun n => (p n).1) atTop atTop := tendsto_fst.comp hp
  have hp2 : Tendsto (fun n => (p n).2) atTop l := tendsto_snd.comp hp
  obtain ⟨σ, hσ0, hσ⟩ := exists_between (lt_min one_pos (lt_min (div_pos T.period_pos
    (by norm_num : (0 : ℝ) < 8)) (div_pos hρ.1 (by norm_num : (0 : ℝ) < 4))))
  simp only [lt_min_iff] at hσ
  have hxσ (n : ℕ) : ‖x n‖ + 2 * σ ≤ R := by linarith [hx n, hρ.1, hρ.2]
  have hxσ' (n : ℕ) : ‖x n‖ + σ ≤ ρ := by linarith [hx n, hρ.1]
  obtain ⟨K, -, hK⟩ := exists_isVortexSection_of_isBoundedOnTube hdir hn hT hν κ ⟨hσ0, hσ.1.le⟩
    hσ.2.1.le hR
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp1.eventually ((hr.eventually_ge_atTop K).and
    (eventually_all.2 hz)))
  have hN' := tendsto_add_atTop_nat N
  choose A hA using fun (j : Fin 2) n => hK _ (hN (n + N) (by omega)).1 _
    ((hN (n + N) (by omega)).2 j) (p (n + N)).2 (x (n + N)) (hxσ _)
  have h2 := tendsto_norm_sub_norm_of_hasRootsNear (r := fun n => σ ^ 2 * r (p (n + N)).1)
    ((hr.comp (hp1.comp hN')).const_mul_atTop (pow_pos hσ0 2)) (fun _ _ => ⟨rfl, rfl⟩) hA
    (y := fun n ζ i => (y ((p (n + N)).2 + σ * ζ) i - x (n + N)) / σ) (fun η hη => ?_)
    (z := fun _ => 0) (by simp)
  · obtain ⟨n, hn⟩ := ((tendsto_zero_iff_abs_tendsto_zero _).1 h2 |>.eventually_lt_const hδ).exists
    have h3 := h1 (n + N)
    simp only [Function.comp_apply, mul_zero, add_zero] at hn
    exact absurd hn h3.not_gt
  · have hσ' : (σ : ℂ) ≠ 0 := ofReal_ne_zero.2 hσ0.ne'
    filter_upwards [hN'.eventually (hp2.eventually (hy η hη)),
      hN'.eventually (hp.eventually (hw η hη))] with n h3 h4 ζ hζ
    have h5 : ‖(σ * ζ : ℂ)‖ = σ * ‖ζ‖ := by rw [norm_mul, norm_real, Real.norm_of_nonneg hσ0.le]
    have h6 : σ * ζ ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff] at hζ ⊢
      nlinarith [hρ.1]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · rw [← sub_div, sub_sub_sub_cancel_right, mul_zero, add_zero, norm_div, norm_real,
        Real.norm_of_nonneg hσ0.le, div_le_iff₀ hσ0]
      exact (h3 _ h6 i).trans_eq (by rw [h5]; ring)
    · rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ0.le, mul_comm σ √_, ← div_div]
      exact (h4 _ h6 j).of_forall_eq hσ0 (hxσ' (n + N)) fun x' hx' => rfl

section Lengths

variable {κ R d : ℝ} {k : ℕ} {r : ℕ → ℝ}
  {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop) (hR : R ≤ T.radius)
  (hz : ∀ j, ∀ᶠ n in atTop, IsBoundedOnTube he u T κ R (r n) (z j n)) (hd : d ∈ Ioo 0 R)

include hr hR hz hd

/-- The lengths of two solutions far out on an end. -/
private theorem exists_abs_norm_sub_norm_le_end {τ φ S : ℝ} {q : ℕ} {a : Fin q → ℂ → ℂ}
    (ha : IsSheets τ φ S a) {ς : ℂ} (hς : ς = 1 ∨ ς = -1) {S' : Fin 2 → ℝ}
    (hw : ∀ j, ∀ η > 0, ∀ᶠ n in atTop, ∀ c : ℂ, S' j < c.re →
      HasRootsNear (fun x => tubeSection he u T ν (z j n) (ς * c, x)) d (η / √(r n))
        (Fin.append (0 : Fin k → ℂ) (a · c))) {δ : ℝ} (hδ : 0 < δ) :
    ∃ M, ∀ᶠ n in atTop, ∀ c x : ℂ, M ≤ (ς * c).re → ‖x‖ ≤ d / 4 →
      |‖tubeSection he u T ν (z 0 n) (c, x)‖ - ‖tubeSection he u T ν (z 1 n) (c, x)‖| ≤ δ := by
  have hς1 : ‖ς‖ = 1 := by rcases hς with rfl | rfl <;> simp
  have hς2 (c : ℂ) : ς * (ς * c) = c := by rcases hς with rfl | rfl <;> simp
  have hb (c ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) d) : (ς * c).re - d < (ς * (c + ζ)).re := by
    have h1 := (abs_le.1 (abs_re_le_norm (ς * ζ))).1
    rw [norm_mul, hς1, one_mul] at h1
    rw [mul_add, add_re]
    linarith [mem_ball_zero_iff.1 hζ]
  have h := eventually_abs_norm_sub_norm_le hdir hn hT hν hr hR hz
    (l := comap (fun c => (ς * c).re) atTop) hd
    (y := fun c => Fin.append (0 : Fin k → ℂ) (a · (ς * c))) (fun η hη => ?_) (fun η hη => ?_) hδ
  · obtain ⟨P, hP, Q, hQ, h1⟩ := eventually_prod_iff.1 h
    obtain ⟨M, -, hM⟩ := (atTop_basis.comap _).eventually_iff.1 hQ
    exact ⟨M, hP.mono fun n hn c x hc hx => h1 hn (hM hc) x hx⟩
  · obtain ⟨M, hM⟩ := exists_norm_append_sub_le ha k d hη
    refine (atTop_basis.comap _).eventually_iff.2 ⟨M, trivial, fun c hc ζ hζ i => ?_⟩
    have h1 := hM (ς * c) hc (ς * ζ) (by simpa [hς1] using hζ) i
    rwa [← mul_add, norm_mul, hς1, one_mul] at h1
  · refine eventually_prod_iff.2 ⟨_, eventually_all.2 fun j => hw j η hη,
      fun c => ∀ j, S' j + d ≤ (ς * c).re, eventually_all.2 fun j =>
        tendsto_comap.eventually_ge_atTop _, fun {n} hn {c} hc ζ hζ j => ?_⟩
    have h1 := hn j (ς * (c + ζ)) (by linarith [hb c ζ hζ, hc j])
    rwa [hς2] at h1

/-- The lengths of two solutions near the orbit. -/
private theorem exists_abs_norm_sub_norm_le_core {M : ℝ}
    (hw : ∀ j, ∃ ρ > 0, ∀ η > 0, ∀ᶠ n in atTop, ∀ c : ℂ, |c.re| ≤ M + 1 →
      HasRootsNear (fun x => tubeSection he u T ν (z j n) (c, x)) ρ (η / √(r n))
        (0 : Fin k → ℂ)) : ∃ ρ > 0, ∀ δ > 0, ∀ᶠ n in atTop, ∀ c x : ℂ, |c.re| ≤ M → ‖x‖ ≤ ρ →
      |‖tubeSection he u T ν (z 0 n) (c, x)‖ - ‖tubeSection he u T ν (z 1 n) (c, x)‖| ≤ δ := by
  choose ρ₀ hρ₀ hw using hw
  obtain ⟨ρ, hρ0, hρ⟩ := exists_between (lt_min one_pos (lt_min hd.1
    (lt_min (hρ₀ 0) (hρ₀ 1))))
  simp only [lt_min_iff] at hρ
  have hρj : ∀ j, ρ ≤ ρ₀ j := Fin.forall_fin_two.2 ⟨hρ.2.2.1.le, hρ.2.2.2.le⟩
  refine ⟨ρ / 4, by positivity, fun δ hδ => ?_⟩
  have h4 := eventually_abs_norm_sub_norm_le hdir hn hT hν hr hR hz (l := 𝓟 {c | |c.re| ≤ M})
    ⟨hρ0, hρ.2.1.trans hd.2⟩ (y := fun _ => (0 : Fin k → ℂ))
    (fun η hη => .of_forall fun c ζ _ i => by simpa using by positivity)
    (fun η hη => eventually_prod_principal_iff.2 ((eventually_all.2 fun j => hw j η hη).mono
      fun n hn c hc ζ hζ j => (hn j (c + ζ) ?_).mono (hρj j) le_rfl)) hδ
  · exact (eventually_prod_principal_iff.1 h4).mono fun n hn c x hc hx => hn c hc x hx
  · have h5 := (abs_re_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
    rw [add_re]
    exact (abs_add_le _ _).trans (add_le_add hc (by linarith [hρ.1]))

end Lengths

omit [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y] hdir hν in
/-- The length of the part along the field in the tube. -/
theorem norm_alphaPath_flatBox (z : ℝ → MonopoleFloer.Field Y) {s : ℝ} (hs : 0 < s)
    {p : ℂ × ℂ} (hp : ‖p.2‖ < T.radius) : ‖alphaPath he u (fun _ => ![1, 0, 0]) z
      (T.flatBox ν p).1 (T.flatBox ν p).2‖ =
        s * ‖tubeSection he u T ν (fun t => ((z t).1, s⁻¹ • (z t).2)) p‖ := by
  rw [tubeSection_smul, norm_mul, norm_real, Real.norm_of_nonneg (inv_nonneg.2 hs.le),
    mul_inv_cancel_left₀ hs.ne']
  exact (norm_lineCoordinate_flatBox hn (fun _ => by simp) hT z hp).symm

/-- **Phases in the tube**: two solutions whose zeros are near the same sheets differ by a phase
far out on the ends and near the orbit. -/
theorem exists_hasPhaseNear_of_hasRootsNear {κ R S : ℝ} {k q q' : ℕ} {a : Fin q → ℂ → ℂ}
    {a' : Fin q' → ℂ → ℂ} {r : ℕ → ℝ} (hs : IsStableTube T.period (ν * T.period) S k a a')
    (hR : R ≤ T.radius) {z : Fin 2 → ℕ → ℝ → MonopoleFloer.Field Y} (hr : Tendsto r atTop atTop)
    (h : ∀ j, ∀ᶠ n in atTop,
      IsBoundedOnTube he u T κ R (r n) fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2))
    {d : ℝ} (hd : d ∈ Ioo 0 R)
    (hw : ∀ j, ∃ S' d₀ : ℝ, S ≤ S' ∧ 0 < d₀ ∧ ∀ η > 0, ∀ᶠ n in atTop,
      let w (c x : ℂ) :=
        tubeSection he u T ν (fun t => ((z j n t).1, (√(r n))⁻¹ • (z j n t).2)) (c, x)
      (∀ c : ℂ, S' < c.re → HasRootsNear (w c) d (η / √(r n)) (Fin.append (0 : Fin k → ℂ) (a · c)) ∧
        HasRootsNear (w (-c)) d (η / √(r n)) (Fin.append (0 : Fin k → ℂ) (a' · c))) ∧
      ∀ c : ℂ, |c.re| < S' + 1 → HasRootsNear (w c) d₀ (η / √(r n)) (0 : Fin k → ℂ)) :
    ∃ K', 0 < K' ∧ ∀ {ε X : ℝ}, 0 < ε → ∃ M ρ : ℝ, 0 < ρ ∧ ∀ᶠ n in atTop, ∀ c x : ℂ,
      (M ≤ |c.re| ∧ ‖x‖ ≤ d / 8) ∨ ‖x‖ ≤ ρ →
        HasPhaseNear he u K' X ε √(r n) (z 0 n) (z 1 n) (T.flatBox ν (c, x)) := by
  have hr0 := hr.eventually_gt_atTop 0
  choose S' d₀ hS hd₀ hw using hw
  -- lengths
  have hl {C : ℝ} (hC : 0 < C) {n : ℕ} (hn0 : 0 < r n) {c x : ℂ} (hx : ‖x‖ < T.radius)
      (hδ : |‖tubeSection he u T ν (fun t => ((z 0 n t).1, (√(r n))⁻¹ • (z 0 n t).2)) (c, x)‖ -
        ‖tubeSection he u T ν (fun t => ((z 1 n t).1, (√(r n))⁻¹ • (z 1 n t).2)) (c, x)‖| ≤ C⁻¹) :
      C * |‖alphaPath he u (fun _ => ![1, 0, 0]) (z 0 n) (T.flatBox ν (c, x)).1
          (T.flatBox ν (c, x)).2‖ - ‖alphaPath he u (fun _ => ![1, 0, 0]) (z 1 n)
            (T.flatBox ν (c, x)).1 (T.flatBox ν (c, x)).2‖| ≤ √(r n) := by
    have h1 := Real.sqrt_pos.2 hn0
    rw [norm_alphaPath_flatBox hn hT _ h1 hx, norm_alphaPath_flatBox hn hT _ h1 hx, ← mul_sub,
      abs_mul, abs_of_pos h1, mul_left_comm]
    exact mul_le_of_le_one_right h1.le ((mul_le_mul_of_nonneg_left hδ hC.le).trans_eq
      (mul_inv_cancel₀ hC.ne'))
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min one_pos (lt_min (half_pos T.period_pos)
    (by linarith [hd.1] : 0 < d / 8)))
  simp only [lt_min_iff] at ht
  obtain ⟨K', hK', h1⟩ := exists_hasPhaseNear_flatBox (he := he) (u := u) hdir hn hν κ
    ⟨ht0, ht.1.le⟩ ht.2.1.le hR
  refine ⟨K', hK', fun {ε X} hε => ?_⟩
  obtain ⟨C, hC, h2⟩ := h1 (X := X) hε
  obtain ⟨M₁, h3⟩ := exists_abs_norm_sub_norm_le_end hdir hn hT hν hr hR h hd hs.isSheets
    (.inl rfl) (S' := S') (k := k) (fun j η hη => (hw j η hη).mono fun n hn c hc => by
      simpa using (hn.1 c hc).1) (inv_pos.2 hC)
  obtain ⟨M₂, h4⟩ := exists_abs_norm_sub_norm_le_end hdir hn hT hν hr hR h hd hs.isSheets_neg
    (.inr rfl) (S' := S') (k := k) (fun j η hη => (hw j η hη).mono fun n hn c hc => by
      simpa using (hn.1 c hc).2) (inv_pos.2 hC)
  have hfar : ∀ᶠ n in atTop, ∀ c x : ℂ, max M₁ M₂ + 1 ≤ |c.re| → ‖x‖ ≤ d / 8 →
      HasPhaseNear he u K' X ε √(r n) (z 0 n) (z 1 n) (T.flatBox ν (c, x)) := by
    filter_upwards [hr0, eventually_all.2 h, hr.eventually_ge_atTop C, h3, h4]
      with n a1 a2 a3 a4 a5 c x hc hx
    refine h2 (r n) a3 (fun j => z j n) a2 c x (by linarith [hd.2]) fun p hp => ?_
    have b1 := (mem_ball_zero_iff.1 hp).trans ht.1
    have b2 := abs_le.1 ((abs_re_le_norm p.1).trans (norm_fst_le p))
    have b3 : ‖x + p.2‖ ≤ d / 4 := by
      linarith [norm_add_le x p.2, norm_snd_le p, mem_ball_zero_iff.1 hp]
    refine hl hC a1 (by linarith [hd.1, hd.2]) ?_
    rcases le_abs.1 hc with h5 | h5
    · refine a4 _ _ ?_ b3
      rw [one_mul, add_re]
      linarith [le_max_left M₁ M₂]
    · refine a5 _ _ ?_ b3
      rw [neg_one_mul, neg_re, add_re]
      linarith [le_max_right M₁ M₂]
  obtain ⟨ρ, hρ, h5⟩ := exists_abs_norm_sub_norm_le_core hdir hn hT hν hr hR h hd fun j =>
    exists_hasRootsNear_core hs hr (hS j) hd.1 (hd₀ j) (hw j) (max M₁ M₂ + 2 + 1)
  obtain ⟨t', ht0', ht'⟩ := exists_between (lt_min ht0 (half_pos hρ))
  rw [lt_min_iff] at ht'
  obtain ⟨K₁, -, h6⟩ := exists_hasPhaseNear_flatBox (he := he) (u := u) hdir hn hν κ
    ⟨ht0', (ht'.1.trans ht.1).le⟩ (ht'.1.trans ht.2.1).le hR
  obtain ⟨C', hC', h6⟩ := h6 (X := X) hε
  refine ⟨max M₁ M₂ + 1, min (d / 8) (ρ / 2), lt_min (by linarith [hd.1]) (half_pos hρ), ?_⟩
  filter_upwards [hr0, eventually_all.2 h, hr.eventually_ge_atTop C, hr.eventually_ge_atTop C',
    hfar, h5 C'⁻¹ (inv_pos.2 hC')] with n a1 a2 a3 a4 a5 a6 c x hx
  rcases le_or_gt (max M₁ M₂ + 1) |c.re| with h7 | h7
  · exact a5 c x h7 (hx.elim And.right fun hx => (le_min_iff.1 hx).1)
  have hx' := le_min_iff.1 (hx.resolve_left fun hx => absurd hx.1 h7.not_ge)
  have h8 := h2 (r n) a3 (fun _ => z 0 n) (fun _ => a2 0) c x (by linarith [hd.2, hx'.1])
    fun p _ => by simp
  refine ⟨(h6 (r n) a4 (fun j => z j n) a2 c x (by linarith [hd.2, hx'.1]) fun p hp =>
    ?_).exists_phase, h8.exists_le_norm, h8.norm_le⟩
  have b1 := mem_ball_zero_iff.1 hp
  have b2 : ‖x + p.2‖ ≤ ρ := by linarith [norm_add_le x p.2, norm_snd_le p, hx'.2]
  have b3 : ‖x + p.2‖ < T.radius := by
    linarith [norm_add_le x p.2, norm_snd_le p, hx'.1, hd.1, hd.2]
  refine hl hC' a1 b3 (a6 _ _ ?_ b2)
  rw [add_re]
  linarith [abs_add_le c.re p.1.re, (abs_re_le_norm p.1).trans (norm_fst_le p), ht.1]

end VortexPosition

end SeibergWitten
