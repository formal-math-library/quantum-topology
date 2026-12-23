/-
The inputs of gluing at one end: bordering functions, solution operators and weights.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.SolutionCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The pieces at an end

A linearised equation on the cylinder whose bounded solutions of the homogeneous equation are the
multiples of one path, and which is solvable for every bounded datum, is uniquely solvable when it
is bordered by the pairing with that path over a short interval of times.  A piece stays uniquely
solvable when a small multiple of the identity, the slope of a weight, is subtracted.

* `FarTopology.InstantonClosed.exists_borderedPiece`: the bordering function and the operator.
* `FarTopology.InstantonClosed.exists_endWeights`: weights which vanish towards the neck.
* `FarTopology.InstantonClosed.exists_weightedPiece`,
  `FarTopology.InstantonClosed.exists_weightedSolutionPiece`: the weighted pieces.
-/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- The pairing of bounded paths with a vector over an interval of times is a bounded functional
that looks only at the interval and moves slowly with it. -/
theorem exists_intervalPairing (w : H) {a b : ℝ} (hab : a ≤ b) :
    ∃ Q : (ℝ →ᵇ H) →L[ℝ] ℝ, (∀ v, Q v = ∫ s in a..b, ⟪v s, w⟫) ∧
      (∀ v u : ℝ →ᵇ H, (∀ s, |s| ≤ max |a| |b| → v s = u s) → Q v = Q u) ∧
      ∀ h v, ‖Q (shiftPath h v) - Q v‖ ≤ 2 * ‖w‖ * |h| * ‖v‖ := by
  have hint : ∀ (v : ℝ →ᵇ H) (x y : ℝ), IntervalIntegrable (fun s => ⟪v s, w⟫) volume x y :=
    fun v x y => (v.continuous.inner continuous_const).intervalIntegrable x y
  have hbound : ∀ (v : ℝ →ᵇ H) (x y : ℝ), |∫ s in x..y, ⟪v s, w⟫| ≤ ‖v‖ * ‖w‖ * |y - x| :=
    fun v x y => by
      rw [← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm s) (norm_nonneg w))
  let L : (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∫ s in a..b, ⟪v s, w⟫
      map_add' := fun v u => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_left]
        exact intervalIntegral.integral_add (hint v a b) (hint u a b)
      map_smul' := fun c v => by
        simp [real_inner_smul_left] }
  have hL : ∀ v, ‖L v‖ ≤ ‖w‖ * |b - a| * ‖v‖ := fun v =>
    (hbound v a b).trans_eq (by ring)
  refine ⟨L.mkContinuous _ hL, fun v => rfl, fun v u h => ?_, fun h v => ?_⟩
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hab] at hs
    show ⟪v s, w⟫ = ⟪u s, w⟫
    rw [h s (abs_le_max_abs_abs hs.1 hs.2)]
  · show ‖(∫ s in a..b, ⟪v (s + h), w⟫) - ∫ s in a..b, ⟪v s, w⟫‖ ≤ _
    rw [intervalIntegral.integral_comp_add_right (fun s => ⟪v s, w⟫) h,
      intervalIntegral.integral_interval_sub_interval_comm' (hint v _ _) (hint v _ _) (hint v _ _)]
    refine (norm_sub_le _ _).trans
      ((add_le_add (hbound v b (b + h)) (hbound v a (a + h))).trans_eq ?_)
    rw [add_sub_cancel_left, add_sub_cancel_left]
    ring

variable [CompleteSpace H] {i A : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)}

/-- **The bordered piece.**  If every bounded datum has a bounded solution and the homogeneous
solutions are the multiples of `k`, some function which looks at a bounded interval of times, moves
slowly with it and is one on `k` makes the equation uniquely solvable by a bounded operator. -/
theorem exists_borderedPiece (honto : ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeak i A B f v)
    {k : ℝ →ᵇ H} (hk : IsWeak i A B 0 k) (hk0 : k ≠ 0)
    (hker : ∀ v : ℝ →ᵇ H, IsWeak i A B 0 v → ∃ c : ℝ, v = c • k) :
    ∃ (Q₁ : (ℝ →ᵇ H) →L[ℝ] ℝ) (r q : ℝ) (R₁ : (ℝ →ᵇ H) × ℝ →L[ℝ] (ℝ →ᵇ H)),
      0 ≤ q ∧ Q₁ k = 1 ∧ (∀ v w : ℝ →ᵇ H, (∀ s, |s| ≤ r → v s = w s) → Q₁ v = Q₁ w) ∧
      (∀ h v, ‖Q₁ (shiftPath h v) - Q₁ v‖ ≤ q * |h| * ‖v‖) ∧
      ∀ w (v : ℝ →ᵇ H),
        (IsWeakPath i (fun _ => A) B w.1 v ∧ Q₁ v = w.2) ↔ v = R₁ w := by
  obtain ⟨s₀, hs₀⟩ : ∃ s, k s ≠ 0 := by
    by_contra h
    exact hk0 (BoundedContinuousFunction.ext fun s => not_not.1 (not_exists.1 h s))
  set w := k s₀
  have hw : 0 < ⟪k s₀, w⟫ := real_inner_self_pos.2 hs₀
  have hc : Continuous fun s => ⟪k s, w⟫ := k.continuous.inner continuous_const
  obtain ⟨η, hη, hpos⟩ := Metric.eventually_nhds_iff.1
    ((hc.tendsto s₀).eventually (lt_mem_nhds hw))
  obtain ⟨Q, hQ, hQr, hQq⟩ := exists_intervalPairing w (show s₀ ≤ s₀ + η / 2 by linarith)
  set m := Q k
  have hm : 0 < m := by
    show 0 < Q k
    rw [hQ]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (hc.intervalIntegrable _ _)
      (fun s hs => hpos ?_) (by linarith)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  set Q₁ := m⁻¹ • Q with hQ₁def
  have hQ₁ : ∀ v, Q₁ v = m⁻¹ * Q v := fun v => rfl
  have hQ₁k : Q₁ k = 1 := by rw [hQ₁, inv_mul_cancel₀ hm.ne']
  let G : Submodule ℝ ((ℝ →ᵇ H) × (ℝ →ᵇ H)) :=
    { carrier := {v | IsWeak i A B v.2 v.1}
      zero_mem' := fun φ t => by simpa using hasDerivAt_const t (0 : ℝ)
      add_mem' := fun hu hv => hu.add hv
      smul_mem' := fun c _ hu => hu.smul c }
  have hG : IsClosed (G : Set ((ℝ →ᵇ H) × (ℝ →ᵇ H))) := isSeqClosed_iff_isClosed.1
    fun u v hu hv => IsWeak.of_tendsto hu ((continuous_snd.tendsto v).comp hv)
      ((continuous_fst.tendsto v).comp hv)
  have : CompleteSpace G := hG.completeSpace_coe
  let Γ : G →L[ℝ] (ℝ →ᵇ H) × ℝ :=
    (ContinuousLinearMap.snd ℝ _ _ ∘L G.subtypeL).prod
      (Q₁ ∘L ContinuousLinearMap.fst ℝ _ _ ∘L G.subtypeL)
  have hΓ : ∀ v, Γ v = ((v : (ℝ →ᵇ H) × (ℝ →ᵇ H)).2, Q₁ (v : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1) :=
    fun v => rfl
  have hinj : Γ.ker = ⊥ := LinearMap.ker_eq_bot'.2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hΓ v).symm.trans hv)
    simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
    have h0 : IsWeak i A B (0 : ℝ →ᵇ H) (v : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1 := h1 ▸ v.2
    obtain ⟨c, hc⟩ := hker _ (by simpa using h0)
    rw [hc, map_smul, hQ₁k, smul_eq_mul, mul_one] at h2
    exact Subtype.ext (Prod.ext (by rw [hc, h2, zero_smul]; rfl) h1)
  have hsurj : Γ.range = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨v, hv⟩ := honto y.1
    have h : IsWeak i A B y.1 ⇑(v + (y.2 - Q₁ v) • k) := by
      convert hv.add (hk.smul (y.2 - Q₁ v)) using 1
      · simp
      · exact funext fun t => by simp
    exact ⟨⟨(v + (y.2 - Q₁ v) • k, y.1), h⟩, Prod.ext rfl (by simp [hΓ, hQ₁k])⟩
  let Φ := ContinuousLinearEquiv.ofBijective Γ hinj hsurj
  refine ⟨Q₁, max |s₀| |s₀ + η / 2|, m⁻¹ * (2 * ‖w‖),
    ContinuousLinearMap.fst ℝ _ _ ∘L G.subtypeL ∘L Φ.symm.toContinuousLinearMap,
    by positivity, hQ₁k, fun v u h => by rw [hQ₁, hQ₁, hQr v u h], fun h v => ?_, fun y v => ?_⟩
  · rw [hQ₁, hQ₁, ← mul_sub, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hm.le)]
    exact (mul_le_mul_of_nonneg_left (hQq h v) (inv_nonneg.2 hm.le)).trans_eq (by ring)
  · have hy : Γ (Φ.symm y) = y := Φ.apply_symm_apply y
    constructor
    · rintro ⟨hv, hQv⟩
      have h : Φ ⟨(v, y.1), hv⟩ = y := Prod.ext rfl hQv
      show v = (Φ.symm y : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1
      rw [← h, Φ.symm_apply_apply]
    · rintro rfl
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((hΓ _).symm.trans hy)
      refine ⟨?_, h2⟩
      show IsWeak i A B y.1 (Φ.symm y : (ℝ →ᵇ H) × (ℝ →ᵇ H)).1
      rw [← h1]
      exact (Φ.symm y).2

/-- **The weights.**  For each slope `δ` there are two weights, mirror images of each other, with
slopes at most `δ` which move slowly; each vanishes on one side and grows linearly on the other. -/
theorem exists_endWeights {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ φ₀ d₀ φ₁ d₁ : ℝ → ℝ,
      (∀ s, HasDerivAt φ₀ (d₀ s) s ∧ 0 ≤ φ₀ s ∧ |d₀ s| ≤ δ) ∧
      (∀ s, HasDerivAt φ₁ (d₁ s) s ∧ 0 ≤ φ₁ s ∧ |d₁ s| ≤ δ) ∧
      (∀ s t, |d₀ s - d₀ t| ≤ δ * |s - t|) ∧ (∀ s t, |d₁ s - d₁ t| ≤ δ * |s - t|) ∧
      Continuous d₀ ∧ Continuous d₁ ∧
      (∀ s, 1 ≤ s → φ₀ s = 0 ∧ d₀ s = 0) ∧ (∀ s, s ≤ -1 → φ₁ s = 0 ∧ d₁ s = 0) ∧
      (∀ s, φ₀ s = φ₁ (-s)) ∧ ∀ s, 0 ≤ s → δ / 2 * s ≤ φ₁ s := by
  set g : ℝ → ℝ := fun y => max y 0 / (1 + max y 0) with hg
  have hpos : ∀ y : ℝ, 0 < 1 + max y 0 := fun y => by positivity
  have hgc : Continuous g :=
    (continuous_id.max continuous_const).div₀
      (continuous_const.add (continuous_id.max continuous_const)) fun y => (hpos y).ne'
  have hg01 : ∀ y, 0 ≤ g y ∧ g y ≤ 1 := fun y => ⟨by positivity, by
    rw [hg, div_le_one (hpos y)]; linarith⟩
  have hg0 : ∀ y, y ≤ 0 → g y = 0 := fun y hy => by simp [hg, max_eq_right hy]
  have hgl : ∀ x y, |g x - g y| ≤ |x - y| := fun x y => by
    have e : g x - g y = (max x 0 - max y 0) / ((1 + max x 0) * (1 + max y 0)) := by
      rw [hg, div_sub_div _ _ (hpos x).ne' (hpos y).ne']
      ring
    have h1 : (1 : ℝ) ≤ (1 + max x 0) * (1 + max y 0) := by
      nlinarith [le_max_right x 0, le_max_right y 0]
    rw [e, abs_div, abs_of_pos (show 0 < (1 + max x 0) * (1 + max y 0) by linarith)]
    exact (div_le_self (abs_nonneg _) h1).trans (abs_max_sub_max_le_abs x y 0)
  set F : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, g y with hF
  have hFd : ∀ x, HasDerivAt F (g x) x := fun x =>
    (hgc.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hFz : ∀ x, x ≤ 0 → F x = 0 := fun x hx => by
    show ∫ y in (0 : ℝ)..x, g y = 0
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun y hy => hg0 y ?_]
    · simp
    · rw [uIcc_of_ge hx] at hy
      exact hy.2
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    rcases le_total x 0 with h | h
    · exact (hFz x h).ge
    · exact intervalIntegral.integral_nonneg h fun y _ => (hg01 y).1
  have hFgrow : ∀ x, 1 ≤ x → (x - 1) / 2 ≤ F x := fun x hx => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hgc.intervalIntegrable (μ := volume) 0 1) (hgc.intervalIntegrable 1 x)
    have hlow := intervalIntegral.integral_mono_on hx
      ((continuous_const (y := (1 : ℝ) / 2)).intervalIntegrable (μ := volume) 1 x)
      (hgc.intervalIntegrable 1 x)
      fun y hy => by
        show (1 : ℝ) / 2 ≤ max y 0 / (1 + max y 0)
        rw [max_eq_left (zero_le_one.trans hy.1), div_le_div_iff₀ two_pos (by linarith [hy.1])]
        linarith [hy.1]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlow
    have h1 : 0 ≤ ∫ y in (0 : ℝ)..1, g y :=
      intervalIntegral.integral_nonneg zero_le_one fun y _ => (hg01 y).1
    show (x - 1) / 2 ≤ ∫ y in (0 : ℝ)..x, g y
    linarith
  refine ⟨fun s => δ * F (-s + 1), fun s => -(δ * g (-s + 1)), fun s => δ * F (s + 1),
    fun s => δ * g (s + 1), fun s => ⟨?_, mul_nonneg hδ (hF0 _), ?_⟩,
    fun s => ⟨?_, mul_nonneg hδ (hF0 _), ?_⟩, fun s t => ?_, fun s t => ?_,
    ((hgc.comp (continuous_neg.add continuous_const)).const_mul δ).neg,
    (hgc.comp (continuous_id.add continuous_const)).const_mul δ, fun s hs => ?_, fun s hs => ?_,
    fun s => rfl, fun s hs => ?_⟩
  · simpa using ((hFd (-s + 1)).comp s ((hasDerivAt_neg s).add_const 1)).const_mul δ
  · rw [abs_neg, abs_mul, abs_of_nonneg hδ, abs_of_nonneg (hg01 _).1]
    exact mul_le_of_le_one_right hδ (hg01 _).2
  · simpa using ((hFd (s + 1)).comp_add_const s 1).const_mul δ
  · rw [abs_mul, abs_of_nonneg hδ, abs_of_nonneg (hg01 _).1]
    exact mul_le_of_le_one_right hδ (hg01 _).2
  · rw [neg_sub_neg, ← mul_sub, abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left ((hgl _ _).trans_eq (by congr 1; ring)) hδ
  · rw [← mul_sub, abs_mul, abs_of_nonneg hδ]
    exact mul_le_mul_of_nonneg_left ((hgl _ _).trans_eq (by rw [add_sub_add_right_eq_sub])) hδ
  · simp [hFz (-s + 1) (by linarith), hg0 (-s + 1) (by linarith)]
  · simp [hFz (s + 1) (by linarith), hg0 (s + 1) (by linarith)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hFgrow (s + 1) (by linarith)) hδ)
    rw [add_sub_cancel_right]
    linarith

variable {A' : ℝ → S →ₗ[ℝ] H} {d : ℝ → ℝ} {δ : ℝ}

omit [CompleteSpace H] in
/-- A term of order zero less the slope of a weight, as a bounded path. -/
theorem exists_sub_slope (B : ℝ →ᵇ (H →L[ℝ] H)) (hd : Continuous d) (hdb : ∀ s, |d s| ≤ δ) :
    ∃ B' : ℝ →ᵇ (H →L[ℝ] H),
      (∀ s, B' s = B s - d s • ContinuousLinearMap.id ℝ H) ∧ ‖B' - B‖ ≤ δ := by
  have hb : ∀ s, ‖d s • ContinuousLinearMap.id ℝ H‖ ≤ δ := fun s => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hdb s)
  let X : ℝ →ᵇ (H →L[ℝ] H) := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => d s • ContinuousLinearMap.id ℝ H) (hd.smul continuous_const) δ hb
  refine ⟨B - X, fun s => rfl, ?_⟩
  have h : B - X - B = -X := by abel
  rw [h]
  refine (norm_neg X).le.trans ?_
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    ((abs_nonneg _).trans (hdb 0)) _

/-- **The weighted bordered piece**: a uniquely solvable bordered equation stays so when the slope
of a weight is subtracted, if it is small against the bound of the solution operator. -/
theorem exists_weightedPiece {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {Q : (ℝ →ᵇ H) →L[ℝ] Y} {R : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A' B w.1 v ∧ Q v = w.2) ↔ v = R w)
    (hd : Continuous d) (hdb : ∀ s, |d s| ≤ δ) (hsmall : δ * ‖R‖ ≤ 1 / 2) :
    ∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) × Y →L[ℝ] (ℝ →ᵇ H)),
      (∀ s, B' s = B s - d s • ContinuousLinearMap.id ℝ H) ∧
      ∀ w (v : ℝ →ᵇ H), (IsWeakPath i A' B' w.1 v ∧ Q v = w.2) ↔ v = R' w := by
  obtain ⟨B', hB', hnorm⟩ := exists_sub_slope B hd hdb
  obtain ⟨R', hR'⟩ := exists_borderedInverse_near hR
    ((mul_le_mul_of_nonneg_right hnorm (norm_nonneg R)).trans hsmall)
  exact ⟨B', R', hB', hR'⟩

/-- **The weighted regular piece**: the same without bordering. -/
theorem exists_weightedSolutionPiece {R : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
    (hR : ∀ f v : ℝ →ᵇ H, IsWeakPath i A' B f v ↔ v = R f)
    (hd : Continuous d) (hdb : ∀ s, |d s| ≤ δ) (hsmall : δ * ‖R‖ ≤ 1 / 2) :
    ∃ (B' : ℝ →ᵇ (H →L[ℝ] H)) (R' : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ s, B' s = B s - d s • ContinuousLinearMap.id ℝ H) ∧
      ∀ f v : ℝ →ᵇ H, IsWeakPath i A' B' f v ↔ v = R' f := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdb 0)
  obtain ⟨B', R', hB', hR'⟩ := exists_weightedPiece (Y := Fin 0 → ℝ) (Q := 0)
    (R := R ∘L ContinuousLinearMap.fst ℝ _ _)
    (fun w v => ⟨fun h => (hR w.1 v).1 h.1, fun h => ⟨(hR w.1 v).2 h, Subsingleton.elim _ _⟩⟩)
    hd hdb ((mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg R) (ContinuousLinearMap.norm_fst_le ℝ _ _))) hδ).trans
        hsmall)
  exact ⟨B', R' ∘L ContinuousLinearMap.inl ℝ _ _, hB', fun f v =>
    ⟨fun h => (hR' (f, 0) v).1 ⟨h, Subsingleton.elim _ _⟩, fun h => ((hR' (f, 0) v).2 h).1⟩⟩

end FarTopology.InstantonClosed

end
