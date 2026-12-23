/-
The linearised monopole equations along a line with further unknowns and equations.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.HalfLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.BorderedLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.MovedTrajectories
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.VelocityCondition
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderChange
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedRules
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionField
import Canon.Lemmas.SeibergWitten.VortexSurface.QuaternionLine
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinTubes

/-!
# Equations along a line with borders

Along a flow line of index one the linearised monopole equations are made complex linear at some
times, and they get further unknowns and equations, which are concentrated at the vortices. If they
can be solved up to small errors in terms of quaternions, they are invertible, with uniform bounds.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_isInvertible_vortexLine`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology UniformSpace WithLp
open SeibergWitten SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped BoundedContinuousFunction ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The vectors of the further unknowns, multiplied by `a`. -/
private def scaled {a : ℝ} (ha : a ≠ 0) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) : (E × (Fin p → ℝ)) ≃L[ℝ] E × (Fin p → ℝ) :=
  (ContinuousLinearEquiv.refl ℝ E).prodCongr (.smulLeft (Units.mk0 a ha))

private theorem norm_le_scaled {a : ℝ} (ha : a ≠ 0) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {p : ℕ} (x : E × (Fin p → ℝ)) : ‖x‖ ≤ max 1 |a|⁻¹ * ‖scaled ha E p x‖ := by
  have h1 : scaled ha E p x = (x.1, a • x.2) := rfl
  have h2 : 0 < |a| := abs_pos.2 ha
  rw [h1, Prod.norm_def, Prod.norm_def, norm_smul, Real.norm_eq_abs]
  refine max_le ?_ ?_
  · exact (le_max_left _ _).trans (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
  · refine Eq.trans_le ?_ (mul_le_mul (le_max_right _ _) (le_max_right _ _) (by positivity)
      (by positivity))
    rw [inv_mul_cancel_left₀ h2.ne']

/-- Equations are multiplied together with further unknowns. -/
private theorem isInvertible_borderedBy_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : E →L[ℝ] F} {p q : ℕ} {u : Fin p → F}
    {w : Fin q → E →L[ℝ] ℝ} {X : Matrix (Fin q) (Fin p) ℝ} {a C : ℝ} (ha : a ≠ 0)
    (h : (borderedBy T u w ((a ^ 2)⁻¹ • X)).IsInvertible)
    (hC : ∀ x, ‖x‖ ≤ C * ‖borderedBy T u w ((a ^ 2)⁻¹ • X) x‖) :
    (borderedBy T (fun i => a • u i) (fun j => a • w j) X).IsInvertible ∧
      ∀ x, ‖x‖ ≤ max 1 |a|⁻¹ * (|C| * max 1 |a|⁻¹) *
        ‖borderedBy T (fun i => a • u i) (fun j => a • w j) X x‖ := by
  have h1 : borderedBy T (fun i => a • u i) (fun j => a • w j) X =
      (scaled ha F q : _ →L[ℝ] _) ∘L borderedBy T u w ((a ^ 2)⁻¹ • X) ∘L
        (scaled ha E p : _ →L[ℝ] _) := by
    refine ContinuousLinearMap.ext fun x => Prod.ext ?_ (funext fun j => ?_)
    · change T x.1 + ∑ i, x.2 i • a • u i = T x.1 + ∑ i, (a • x.2) i • u i
      simp only [smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    · change a • w j x.1 + X.mulVec x.2 j = a • (w j x.1 + ((a ^ 2)⁻¹ • X).mulVec (a • x.2) j)
      rw [Matrix.mulVec_smul, Matrix.smul_mulVec]
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
  refine ⟨?_, fun x => ?_⟩
  · rw [h1]
    exact ContinuousLinearMap.isInvertible_equiv.comp
      (h.comp ContinuousLinearMap.isInvertible_equiv)
  · rw [h1, mul_assoc]
    refine (norm_le_scaled ha x).trans (mul_le_mul_of_nonneg_left ((hC _).trans ?_)
      (by positivity))
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self C) (norm_le_scaled ha _) (norm_nonneg _) (abs_nonneg _)

namespace SliceDatum

variable {D : SliceDatum}
  {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
    WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

/-- The deformed path has the limits of the path. -/
private theorem tendsto_deformedPath {B : ℝ →ᵇ D.ZeroTerm} {δ : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hc : HasCompactSupport θ) (hθ' : ∀ t, θ t ∈ Icc 0 1) {l : Filter ℝ} (hl : l ≤ cocompact ℝ)
    {β : D.ZeroTerm} (h : Tendsto B l (𝓝 β)) : Tendsto (deformedPath hG δ θ B) l (𝓝 β) := by
  refine h.congr' ?_
  have h2 := hasCompactSupport_iff_eventuallyEq.1 hc
  rw [coclosedCompact_eq_cocompact] at h2
  filter_upwards [hl h2] with t ht
  rw [deformedPath_apply hG hθ fun t => (abs_of_nonneg (hθ' t).1).trans_le (hθ' t).2, ht,
    Pi.zero_apply, zero_smul, add_zero]

/-- The deformed path is bounded. -/
private theorem norm_deformedPath_le (B : ℝ →ᵇ D.ZeroTerm) (δ : ℝ) {θ : ℝ → ℝ} (hθ : Continuous θ)
    (hθ' : ∀ t, θ t ∈ Icc 0 1) :
    ‖deformedPath hG δ θ B‖ ≤ 3 * ‖B‖ + ‖deformedTerm hG δ 0‖ := by
  have h0 (t : ℝ) : |θ t| ≤ 1 := (abs_of_nonneg (hθ' t).1).trans_le (hθ' t).2
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => ?_
  rw [deformedPath_apply hG hθ h0]
  have h1 := B.norm_coe_le_norm t
  have h2 : ‖deformedTerm hG δ (B t)‖ ≤ ‖B t‖ + ‖deformedTerm hG δ 0‖ := by
    have h3 := (lipschitzWith_deformedTerm hG δ).dist_le_mul (B t) 0
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, sub_zero] at h3
    linarith [norm_sub_norm_le (deformedTerm hG δ (B t)) (deformedTerm hG δ 0)]
  have h3 : ‖θ t • (deformedTerm hG δ (B t) - B t)‖ ≤ ‖deformedTerm hG δ (B t)‖ + ‖B t‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h0 t)).trans (norm_sub_le _ _)
  linarith [norm_add_le (B t) (θ t • (deformedTerm hG δ (B t) - B t))]

/-- Sums of quaternionic fields. -/
private theorem quaternionLp_sum {ι : Type*} (s : Finset ι) {V : ι → ℝ → D.Slice → SpinorPair}
    (hV : ∀ i, IsCompactPath (V i)) (c : ι → ℝ) :
    IsCompactPath (fun t y => ∑ i ∈ s, c i • V i t y) ∧
      D.quaternionLp (fun t y => ∑ i ∈ s, c i • V i t y) = ∑ i ∈ s, c i • D.quaternionLp (V i) := by
  classical
  have h1 (i : ι) : IsCompactPath fun t y => c i • V i t y :=
    (hV i).of_eq_zero ((hV i).1.const_smul (c i)) fun t y h => by rw [h, smul_zero]
  refine ⟨.sum s fun i _ => h1 i, ?_⟩
  induction s using Finset.induction with
  | empty =>
    have h0 : IsCompactPath (fun _ _ => 0 : ℝ → D.Slice → SpinorPair) := ⟨continuous_const, .zero⟩
    simpa using quaternionLp_smul (D := D) h0 0
  | insert i s hi h =>
    simp only [Finset.sum_insert hi]
    rw [quaternionLp_add (h1 i) (.sum s fun i _ => h1 i), h, quaternionLp_smul (hV i)]

/-- Differences of quaternionic fields. -/
private theorem quaternionLp_sub {V W : ℝ → D.Slice → SpinorPair} (hV : IsCompactPath V)
    (hW : IsCompactPath W) :
    D.quaternionLp (fun t y => V t y - W t y) = D.quaternionLp V - D.quaternionLp W := by
  have h := quaternionLp_add (hV.sub hW) hW
  simp only [sub_add_cancel] at h
  exact eq_sub_of_add_eq h.symm

/-- A sum with a field that is near a quaternionic one. -/
private theorem norm_add_sum_sub_le {ι : Type*} [Fintype ι]
    {P : Lp PairSpace 2 D.metric.cylinder.volume} {H F : ℝ → D.Slice → SpinorPair}
    {U : ι → ℝ → D.Slice → SpinorPair} (hH : IsCompactPath H) (hF : IsCompactPath F)
    (hU : ∀ i, IsCompactPath (U i)) {s : ι → ℝ} {a b : ℝ} (h : ‖P - D.quaternionLp H‖ ≤ a)
    (h' : pathMean D.frame (fun t y => H t y + ∑ i, s i • U i t y - F t y) ≤ b) :
    ‖P + ∑ i, s i • D.quaternionLp (U i) - D.quaternionLp F‖ ≤ a + b := by
  obtain ⟨hS, hS'⟩ := quaternionLp_sum Finset.univ hU s
  rw [← norm_quaternionLp ((hH.add hS).sub hF), quaternionLp_sub (hH.add hS) hF,
    quaternionLp_add hH hS, hS'] at h'
  refine (congrArg norm ?_).trans_le ((norm_add_le _ _).trans (add_le_add h h'))
  abel

private theorem error_le {η K m x : ℝ} (hη : 100 * K * η ≤ 1) (hm : 0 ≤ m) (hx : 0 ≤ x)
    (h : x ≤ 2 * K * m) : 2 * η * x + m / 8 ≤ 1 / 2 * m := by
  have h1 : 2 * η * x ≤ 1 / 25 * m := by
    rcases le_total η 0 with h0 | h0
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hx).trans (by positivity)
    · refine (mul_le_mul_of_nonneg_left h (by linarith)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hm
  linarith

section Approximate

variable {r K : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
  (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ₀ p.1 p.2)

include hφ₀

/-- The further unknowns and equations are bounded. -/
private theorem norm_quaternionLp_borderField_le (hφ₀' : ∀ t p, ‖φ₀ t p‖ ≤ K) (hK : 0 ≤ K)
    {h : ℝ → D.Slice → ℍ[ℝ]} (hh : IsTestField univ h) (hb : ∀ t y, ‖h t y‖ ≤ K) {a : ℝ}
    (ha : ∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K)) : ‖D.quaternionLp (borderField r φ₀ h)‖ ≤
      (K ^ 2 + |r|) / √r * K * √(2 * (K / 2) * (frameVolume D.frame).real univ) := by
  rw [norm_quaternionLp (isTestField_borderField r hφ₀ hh).isCompactPath]
  refine pathMean_le_of_forall_eq_zero D.isLocalFrameOn (a + K / 2) (by linarith) (by positivity)
    (fun t y => ?_) fun p hp => ?_
  · rw [borderField, WithLp.norm_toLp_fst, norm_smul, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg r)]
    refine mul_le_mul (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add_left ?_ _))
      (Real.sqrt_nonneg r)) (hb t y) (norm_nonneg _) (by positivity)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hφ₀' t y) 2
  · have h1 : h p.1 p.2 = 0 := by
      by_contra h0
      have h2 := ha _ _ h0
      exact hp ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, trivial⟩
    simp [borderField, h1]

variable {v : D.Slice → Fin 3 → ℝ} (hv : D.IsTurnStructure G v)
  {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) {B : ℝ →ᵇ D.ZeroTerm}
  (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz t)) {δ η : ℝ}
  {w : MonopoleFloer.Field D.Slice} (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
    (fieldDerivative (D.perturbation - fun _ => w) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)

include hv hB hq

/-- The equations are solved up to small errors. -/
private theorem exists_norm_borderedLine_sub_le (hη : 100 * K * η ≤ 1) (hK : 0 ≤ K) {θ : ℝ → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ∀ t, θ t ∈ Icc 0 1) {b : FunctionBorder D.Slice}
    (hb : ∀ h ∈ range b.unknown ∪ range b.equation, IsTestField univ h)
    {X : Matrix (Fin b.n) (Fin b.m) ℝ} (h : IsBorderedOnto D.isLocalFrameOn D.field v r
      (fun t p => imQ ((z t).1 p)) (fun t => (z t).2) φ₀ θ δ b X K)
    {F : ℝ → D.Slice → SpinorPair} (hF : IsTestField univ F) (y : Fin b.n → ℝ) :
    ∃ (J : D.spinc.pairs.jets) (s : Fin b.m → ℝ),
      ‖D.spinc.pairs.jetValue J‖ + ‖s‖ ≤ 2 * K * ‖(D.quaternionLp F, y)‖ ∧
      ‖D.borderedLine (deformedPath hG δ θ B)
        (fun i => D.quaternionLp (borderField r φ₀ (b.unknown i)))
        (fun j => D.quaternionLp (borderField r φ₀ (b.equation j))) X (J, s) -
          (D.quaternionLp F, y)‖ ≤ 1 / 2 * ‖(D.quaternionLp F, y)‖ := by
  obtain ⟨m, hm⟩ : ∃ m, m = ‖(D.quaternionLp F, y)‖ := ⟨_, rfl⟩
  rcases eq_or_ne (D.quaternionLp F, y) 0 with h0 | h0
  · refine ⟨0, 0, by simp [h0], ?_⟩
    rw [h0, ← Prod.zero_eq_mk, map_zero, sub_zero, norm_zero, mul_zero]
  have hm0 : 0 < m := (norm_pos_iff.2 h0).trans_eq hm.symm
  obtain ⟨W, s, hW, h1, h2, h3⟩ := h F y (m / 8) hF (by positivity)
  have h4 := exists_norm_line_deformedPath_sub_le hG hv hz hB hq hθ hθ' δ hW
  obtain ⟨J, hJ, h4⟩ := h4
  have hF1 : ‖D.quaternionLp F‖ ≤ m := (norm_fst_le (D.quaternionLp F, y)).trans_eq hm.symm
  have hy1 : ‖y‖ ≤ m := (norm_snd_le (D.quaternionLp F, y)).trans_eq hm.symm
  have h5 : ‖D.spinc.pairs.jetValue J‖ + ‖s‖ ≤ 2 * K * m := by
    rw [hJ, norm_quaternionLp hW.isCompactPath]
    rw [norm_quaternionLp hF.isCompactPath] at hF1
    refine h1.trans ?_
    rw [mul_comm 2 K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hK
  rw [← hm]
  refine ⟨J, s, h5, ?_⟩
  rw [borderedLine, borderedBy_apply, Prod.mk_sub_mk]
  obtain ⟨hv1, hv2⟩ := hv.contMDiff_and_dotProduct_self hG
  have hH : IsCompactPath (deformedHessian D.isLocalFrameOn D.field (fun _ => v) 1
      (fun t y => imQ ((z t).1 y)) (fun t => (z t).2) θ δ W) :=
    isCompactPath_deformedHessian D.contMDiff_field D.field_ne_zero hv1 hv2
      (imQCLM.contMDiff.comp hz.1) hz.2 hθ.continuous hW
  have hU (i : Fin b.m) : IsCompactPath (borderField r φ₀ (b.unknown i)) :=
    (isTestField_borderField r hφ₀ (hb _ (.inl ⟨i, rfl⟩))).isCompactPath
  refine max_le ?_ ?_
  · exact (norm_add_sum_sub_le hH hF.isCompactPath hU h4 h2).trans (error_le hη hm0.le
      (norm_nonneg _) ((le_add_of_nonneg_right (norm_nonneg s)).trans h5))
  · refine Eq.trans_le ?_ (h3.trans (by linarith))
    refine congrArg norm (congrArg (· - y) (funext fun j =>
      congrArg (fun c => c + X.mulVec s j) ?_))
    have h6 := inner_quaternionLp (D := D)
      (isTestField_borderField r hφ₀ (hb _ (.inr ⟨j, rfl⟩))).isCompactPath hW.isCompactPath
    rw [← hJ] at h6
    exact h6.trans (integral_congr_ae (.of_forall fun p => real_inner_comm _ _))

end Approximate

variable {v : D.Slice → Fin 3 → ℝ} (hv : D.IsTurnStructure G v) (hD : D.HasRegularLines)
  {x y : D.Monopole} {z : ℝ → MonopoleFloer.Field D.Slice}
  (hz : IsFlowLine D.isLocalFrameOn D.field D.perturbation x.1 y.1 z) (h1 : D.flow x.1 y.1 = 1)
  {B : ℝ →ᵇ D.ZeroTerm} (hB : ∀ t, B t = D.limitTerm (isSmoothField_slice hz.smooth t))
  {r a δ K : ℝ} {φ₀ : ℝ → D.Slice → ℍ[ℝ]}
  (hφ₀ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × D.Slice => φ₀ p.1 p.2)

include hv hD hz h1 hB hφ₀

/-- **The equations along a line with borders** are invertible, with uniform bounds. -/
theorem exists_isInvertible_vortexLine (hφ₀' : ∀ t p, ‖φ₀ t p‖ ≤ K) (ha : a ≠ 0) {η : ℝ}
    {w : MonopoleFloer.Field D.Slice} (hq : ∀ t h, IsSmoothField h → fieldNorm D.frame 0
      (fieldDerivative (D.perturbation - fun _ => w) ![h] (z t)) ≤ η * fieldNorm D.frame 0 h)
    (hη : 100 * K * η ≤ 1) : ∃ C, ∀ {θ : ℝ → ℝ} {b : FunctionBorder D.Slice}
      {X : Matrix (Fin b.n) (Fin b.m) ℝ}, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      (∀ t, θ t ∈ Icc 0 1) → b.m ≤ K → b.n = b.m + 1 → b.IsBounded D.frame univ K →
      IsBorderedOnto D.isLocalFrameOn D.field v r (fun t p => imQ ((z t).1 p)) (fun t => (z t).2)
        φ₀ θ δ b ((a ^ 2)⁻¹ • X) K →
      (D.vortexLine r a (deformedPath hG δ θ B) φ₀ b X).IsInvertible ∧
        ∀ J, ‖J‖ ≤ C * ‖D.vortexLine r a (deformedPath hG δ θ B) φ₀ b X J‖ := by
  rcases lt_or_ge K 0 with hK | hK
  · exact ⟨0, fun _ _ _ hm => absurd ((Nat.cast_nonneg _).trans hm) (not_le.2 hK)⟩
  have hN (x : D.Monopole) := hD.isNondegenerate x.2.toIsMonopole
  obtain ⟨t, ht⟩ : ∃ t, timeDeriv 1 z t ≠ 0 := by
    by_contra! h2
    have h0 := eq_of_timeDeriv_eq_zero hz.smooth h2
    have h2 (l : Filter ℝ) : TendsToField D.frame l z (z 0) :=
      ⟨fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε,
        fun v ε hε => .of_forall fun τ q => by simpa [h0 τ] using hε⟩
    rw [TendsToField.eq hz.tendsto_atBot (h2 _), TendsToField.eq hz.tendsto_atTop (h2 _),
      flow_self (isSmoothField_slice hz.smooth 0)] at h1
    exact zero_ne_one h1
  have h2 := exists_tendsto_limitTerm (hN x) (hN y) hz
  obtain ⟨B', hB', hx, hy⟩ := h2
  obtain rfl : B' = B := BoundedContinuousFunction.ext fun t => (hB' t).trans (hB t).symm
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = (K ^ 2 + |r|) / √r * K *
    √(2 * (K / 2) * (frameVolume D.frame).real univ) := ⟨_, rfl⟩
  obtain ⟨K', hK₁, hK₂, hK₃, hK₄⟩ : ∃ K', 3 * ‖B'‖ + ‖deformedTerm hG δ 0‖ ≤ K' ∧ K ≤ K' ∧
      C₁ ≤ K' ∧ 2 * K ≤ K' :=
    ⟨max (max _ _) (max _ _), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _)⟩
  have h2 := exists_isInvertible_borderedLine (S₀ := D.velocityOperator hz.smooth t)
    (operator_mem_lines (hN x) (hN y) hz) (isInvertible_velocityOperator hz hD x.2 y.2 h1 ht) K'
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 1 |a|⁻¹ * (|C| * max 1 |a|⁻¹), fun {θ b X} hθ hc hθ' hm hn hb h => ?_⟩
  have h2 := hC (b := deformedPath hG δ θ B')
    (u := fun i => D.quaternionLp (borderField r φ₀ (b.unknown i)))
    (w := fun j => D.quaternionLp (borderField r φ₀ (b.equation j))) (X := (a ^ 2)⁻¹ • X)
    (tendsto_deformedPath hG hθ.continuous hc hθ' atTop_le_cocompact hy)
    (tendsto_deformedPath hG hθ.continuous hc hθ' atBot_le_cocompact hx)
    ((norm_deformedPath_le hG B' δ hθ.continuous hθ').trans hK₁) (hm.trans hK₂)
    (fun i => by
      obtain ⟨h3, h4, c, h5⟩ := hb _ (.inl ⟨i, rfl⟩)
      exact (norm_quaternionLp_borderField_le hφ₀ hφ₀' hK h3 (fun t y => (h4 t y 0).1)
        h5).trans (hC₁.symm.trans_le hK₃)) (by omega) dense_quaternionLp (by
      rintro _ ⟨F, hF, rfl⟩ c
      have h3 := exists_norm_borderedLine_sub_le hG hφ₀ hv hz.smooth hB hq hη hK hθ hθ'
        (fun h hh => (hb h hh).1) h hF c
      obtain ⟨J, s, h4, h5⟩ := h3
      exact ⟨J, s, h4.trans (mul_le_mul_of_nonneg_right hK₄ (norm_nonneg _)), h5⟩)
  have h3 := isInvertible_borderedBy_smul ha h2.1 h2.2
  have h4 : D.vortexLine r a (deformedPath hG δ θ B') φ₀ b X =
      borderedBy (D.line (deformedPath hG δ θ B'))
      (fun i => a • D.quaternionLp (borderField r φ₀ (b.unknown i)))
      (fun j => a • (innerSL ℝ (D.quaternionLp (borderField r φ₀ (b.equation j))) ∘L
        D.spinc.pairs.jetValue)) X := by
    rw [vortexLine, borderedLine]
    simp only [map_smul, ContinuousLinearMap.smul_comp]
  rw [h4]
  exact h3

end SliceDatum

end FurtherProofs.MonopoleKnot
