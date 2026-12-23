import Canon.Lemmas.MonopoleFloer.Signs.ExponentialTurns
import Canon.Lemmas.MonopoleFloer.Signs.NearTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.EndPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.ExactLimits
import Canon.Lemmas.SeibergWitten.VortexSurface.ExchangedTurns
import Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitTerms
import Canon.Lemmas.SeibergWitten.VortexSurface.SmallPhases
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCouplings
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# Exact ends over one solution

Two ends of coupled equations whose static pairs are gauge equivalent solutions are carried to each
other by a turn which is close to a gauge transformation equal to one where a cutoff is supported.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.exists_isNearTurn`
-/

open Filter FloerAnalysis Manifold MeasureTheory MonopoleFloer Set UniformSpace
open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.VortexLine
open FurtherProofs.MonopoleKnot.SliceDatum
open FarTopology.InstantonClosed.Cylinder (completionCongr)
open scoped BoundedContinuousFunction ContDiff Quaternion RealInnerProductSpace
open private oppositePath_mul from Canon.Lemmas.SeibergWitten.VortexSurface.ExplicitPath
open private isTestField_turnBack from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEquations
open private eq_of_compLpL_eq from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds
open private turnValues_inv_comp from Canon.Lemmas.SeibergWitten.VortexSurface.GaugedEnds
open private denseRange_opposite from Canon.Lemmas.MonopoleFloer.Signs.OppositeTurns

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

/-- The spinor of a static solution in another gauge. -/
private theorem norm_spinorSMul_inv_mul_sub_le {n : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {a b w : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {ξ : ℝ}
    (h : b * w = Complex.exp (ξ * Complex.I) * a) {φ φ₀ ψ v v₀ : ℍ[ℝ]}
    (hφ : φ + v = spinorSMul n w ψ) (hψ : φ₀ + v₀ = ψ) :
    ‖spinorSMul n (a⁻¹ * b) φ - φ₀‖ ≤ 2 * |ξ| * ‖ψ‖ + ‖v₀‖ + ‖v‖ := by
  have h1 : spinorSMul n (a⁻¹ * b) (φ + v) = spinorSMul n (Complex.exp (Complex.I * ξ)) ψ := by
    have ha' : a ≠ 0 := norm_ne_zero_iff.1 (by simp [ha])
    rw [hφ, spinorSMul_spinorSMul hn]
    congr 1
    rw [mul_comm Complex.I, ← mul_left_inj' ha', ← h]
    field_simp
  have h2 : spinorSMul n (a⁻¹ * b) φ - φ₀ =
      (spinorSMul n (Complex.exp (Complex.I * ξ)) ψ - ψ) + v₀ - spinorSMul n (a⁻¹ * b) v := by
    rw [← h1, spinorSMul_add, ← hψ]
    abel
  rw [h2]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_spinorSMul hn (by simp [ha, hb])]
  gcongr
  exact (norm_add_le _ _).trans (by gcongr; exact norm_spinorSMul_exp_sub_le hn ξ ψ)

/-- The errors of spinors at late scales. -/
private theorem error_le {ρ δ a b c d : ℝ} (hρ : 1 ≤ ρ) (hδ : ρ ^ (-(1 / 8) : ℝ) ≤ δ / 10)
    (ha0 : 0 ≤ a) (ha : a ≤ ρ ^ (-1 / 4 : ℝ)) (hb : b ≤ ρ ^ (1 + 1 / 64 : ℝ))
    (hc : c ≤ ρ ^ (1 / 2 + 1 / 64 : ℝ)) (hd : d ≤ δ / 2 * ρ) :
    2 * a * (b + c) + c + d ≤ δ * ρ := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : ρ ^ (-1 / 4 : ℝ) * ρ ^ (1 + 1 / 64 : ℝ) ≤ ρ * ρ ^ (-(1 / 8) : ℝ) := by
    nth_rw 3 [← Real.rpow_one ρ]
    rw [← Real.rpow_add hρ0, ← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
  have h2 : ρ ^ (1 / 2 + 1 / 64 : ℝ) ≤ ρ * ρ ^ (-(1 / 8) : ℝ) := by
    nth_rw 2 [← Real.rpow_one ρ]
    rw [← Real.rpow_add hρ0]
    exact Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
  have h3 : ρ ^ (1 / 2 + 1 / 64 : ℝ) ≤ ρ ^ (1 + 1 / 64 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hρ (by norm_num)
  have h4 : a * (b + c) ≤ 2 * (ρ * ρ ^ (-(1 / 8) : ℝ)) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add hb (hc.trans h3)) ha0).trans ?_
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    linarith
  have h5 : ρ * ρ ^ (-(1 / 8) : ℝ) ≤ ρ * (δ / 10) := mul_le_mul_of_nonneg_left hδ hρ0.le
  linarith

section Curves

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {ρ : ℝ} {X : WideCurve Y g} {A φ A' φ' : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : PathOperator H} {s : CoupledEnd (IntervalFunctions g Z.α Z.β) H} {b : H →L[ℝ] H}

omit [CompleteSpace H] in
/-- Exact couplings do not depend on the pair. -/
private theorem isNearCoupling_congr {τ : ℂ → ℝ} {A φ A' φ' : ℝ → Y → ℍ[ℝ]}
    {N N' : SquarePaths (IntervalFunctions g Z.α Z.β) →L[ℝ] SquarePaths H}
    (h : X.IsNearCoupling he u Z f η τ 0 ρ A φ ι N N') :
    X.IsNearCoupling he u Z f η τ 0 ρ A' φ' ι N N' where
  norm_sub_le := h.norm_sub_le
  abs_inner_sub_le hx hb hbc hV hχ hχI hχ1 := by
    simpa only [zero_mul] using h.abs_inner_sub_le hx hb hbc hV hχ hχI hχ1
  norm_le := h.norm_le

/-- Static ends at other pairs. -/
private theorem isStaticEnd_congr (h : X.IsStaticEnd he u Z f η ρ A φ ι R s)
    (hb : IsPairOperator he u ι R (.const ℝ b) (fun _ => A') fun _ => φ') :
    X.IsStaticEnd he u Z f η ρ A' φ' ι R { s with β₂ := b } where
  isStatic := h.isStatic
  stripTerm_eq := h.stripTerm_eq
  isPairOperator := hb
  isNearCoupling := isNearCoupling_congr h.isNearCoupling

/-- The couplings at other pairs are the same. -/
private theorem coupling_eq [CompactSpace Y] {s' : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
    (h : X.IsStaticEnd he u Z f η ρ A φ ι R s) (h' : X.IsStaticEnd he u Z f η ρ A' φ' ι R s')
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) (hη : ∀ j, Continuous (η j)) (hR : DenseRange R) :
    s.β₁ = s'.β₁ ∧ s.n = s'.n ∧ s.n' = s'.n' := by
  have h1 := (isNearCoupling_congr h.isNearCoupling).unique h'.isNearCoupling hα hβ hη
    continuous_one (h'.isPairOperator.dense_testField hR)
  exact ⟨(h.stripTerm_eq 0).symm.trans (h'.stripTerm_eq 0), eq_of_compLpL_eq h1.1,
    eq_of_compLpL_eq h1.2⟩

end Curves

/-- Near couplings with other errors. -/
private theorem areNearCouplings_of_norm_sub_le {H₁ H₂ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    [CompleteSpace H₂] {ε δ : ℝ} {R : PathOperator H₁} {s : CoupledEnd H₁ H₂}
    {n n' m m' : H₁ →L[ℝ] H₂} (h : s.AreNearCouplings ε R m m') (hn : ‖n - m‖ ≤ δ)
    (hn' : ‖n' - m'‖ ≤ δ) : s.AreNearCouplings (ε + δ) R n n' := by
  have h1 {n m k : H₁ →L[ℝ] H₂} (hn : ‖n - m‖ ≤ δ) {f : SquarePaths H₁} {r : ℝ} (hr : 0 ≤ r)
      (hm : ‖(m - k).compLpL 2 volume f‖ ≤ ε * (‖f‖ + r)) :
      ‖(n - k).compLpL 2 volume f‖ ≤ (ε + δ) * (‖f‖ + r) := by
    have h2 : (n - k).compLpL 2 volume f =
        (n - m).compLpL 2 volume f + (m - k).compLpL 2 volume f := by
      rw [sub_compLpL, sub_compLpL, sub_compLpL, sub_add_sub_cancel]
    have h3 := ((n - m).compLpL 2 volume).le_of_opNorm_le
      ((ContinuousLinearMap.norm_compLpL_le (n - m)).trans hn) f
    rw [h2]
    refine (norm_add_le _ _).trans ?_
    nlinarith [norm_nonneg f, (norm_nonneg (n - m)).trans hn]
  exact ⟨fun f => h1 hn (norm_nonneg _) (h.norm_sub_le f),
    fun f => h1 hn' (norm_nonneg _) (h.norm_sub_le' f)⟩

section Datum

variable {D : SliceDatum} {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} (ho : AreOpposite e D.frame u D.field 0 0)
  {β b b' : D.ZeroTerm} (hβ : (D.line (.const ℝ β)).IsInvertible) {v w : D.Slice → Fin 3 → ℝ}
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hw : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w) {c : ℝ}
  (hc : 0 < c) (hvw : ∀ y, c ≤ 1 + w y ⬝ᵥ v y)
include ho hβ hv hw hc hvw

omit hβ in
/-- Products of variations whose one-forms are turned. -/
private theorem inner_turnBack (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {V W : ℝ → D.Slice → SpinorPair} (hV : IsTestField univ V) (hW : IsTestField univ W) :
    ⟪D.oppositePath 1 (turnBack (fun _ => v) w 1 V),
      D.oppositePath 1 (turnBack (fun _ => v) w 1 W)⟫ =
      ∫ p : ℝ × D.Slice, ⟪V p.1 p.2, W p.1 p.2⟫ ∂(volume.prod (frameVolume e)) :=
  IsTurned.inner_oppositePath (s := 0) ⟨⟨contMDiff_const, fun _ => norm_one⟩, contMDiff_const,
    hv.comp contMDiff_snd, hw, fun _ y => hc.trans_le (hvw y), fun h => absurd rfl h⟩ he ho hV hW

/-- The terms at gauge equivalent pairs. -/
private theorem carriesOpposite_of_isPairOperator {k : D.turns} {γ w₁ : D.Slice → ℂ}
    (hw₁ : w₁ ∈ gaugeGroup D.Slice) (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ))
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {r : unitInterval}
    (h : IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w r V))
      (oppositeOperator (D.green β)) (.const ℝ b) (fun _ y => imQ (x.1 y)) fun _ => x.2)
    (h' : IsPairOperator he u (fun V => D.oppositePath γ (turnBack (fun _ => v) w r V))
      (oppositeOperator (D.green β)) (.const ℝ b') (fun _ y => imQ ((gaugeField he u w₁ x).1 y))
      fun _ => (gaugeField he u w₁ x).2) : CarriesOpposite β k b b' := by
  have h1 : CarriesOpposite β k b (β - SliceDatum.turnTerm k (β - b)) :=
    carriesOpposite_iff.2 (sub_sub_cancel _ _).symm
  have h2 := h.carried ho hβ h1 hw₁ hk hv hw hc hvw hx
  exact h'.unique h2 (denseRange_opposite (denseRange_green hβ)) ▸ h1

/-- The couplings of an exact end after a gauge transformation `k`, at another pair. -/
private theorem exists_isStaticEnd_turned {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
    {η : Fin g → ℝ → ℝ} {ρ : ℝ} {X : WideCurve D.Slice g} {γ : D.Slice → ℂ}
    (hγ : γ ∈ gaugeGroup D.Slice) {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x)
    {s s' : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    (hs : IsExactEnd he u Z f η ρ γ x β v w s X)
    (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a))) {k : D.turns}
    (hs' : IsTurnedEnd (turnValues k) ((SliceDatum.turnTerm k β - β) ∘L turnValues k) s s')
    {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : ∃ b, X.IsStaticEnd he u Z f η ρ A φ
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 fun t y =>
        gaugePair (direction he u y) (k.1 y * γ y) (V t y))) (oppositeOperator (D.green β))
      { s'.toCoupledEnd with β₂ := b } := by
  obtain ⟨hu, hu0⟩ := SliceDatum.contMDiff_of_areOpposite ho
  have hk : (fun y => (k.1 y : ℂ) * γ y) ∈ gaugeGroup D.Slice :=
    mul_mem_gaugeGroup (coe_mem_gaugeGroup k) hγ
  have h1 (r : unitInterval) (V : ℝ → D.Slice → SpinorPair) :
      D.oppositePath (fun y => (k.1 y : ℂ) * γ y) (turnBack (fun _ => v) w r V) =
        D.oppositePath 1 (turnBack (fun _ => v) w r fun t y =>
          gaugePair (direction he u y) (k.1 y * γ y) (V t y)) := by
    refine Eq.trans ?_ (oppositePath_mul (he := he) ho 1 (fun y => (k.1 y : ℂ) * γ y)
      (turnBack (fun _ => v) w r V))
    exact congrArg (D.oppositePath · _) (funext fun y => (mul_one _).symm)
  have h2 (r : unitInterval) (V : ℝ → D.Slice → SpinorPair) (hV : IsTestField univ V) :
      D.oppositePath (fun y => (k.1 y : ℂ) * γ y) (turnBack (fun _ => v) w r V) =
        (turnValues k).compLpL 2 volume (D.oppositePath γ (turnBack (fun _ => v) w r V)) :=
    (turnValues_oppositePath k hγ (isTestField_turnBack hw hc (.const D.isLocalFrameOn hv)
      (fun _ => hvw) r hV).1).symm
  have hx1 := imQCLM.contMDiff.comp hx.1
  have h3 := hs.isStaticEnd.of_carriesOpposite hβ hu hu0 hx1 hx.2 (h2 1) hM hs'.β₁_eq
    (s' := s'.toCoupledEnd) (by
      have h3 := hs'.comp_terms 1
      rwa [s.terms.target, s'.terms.target] at h3) hs'.n_eq hs'.n'_eq
  have h4 := (hs.isPairOperator 0).of_carriesOpposite hβ hu hu0 hx1 hx.2 (h2 0) (hs'.comp_terms 0)
  have h5 (V : ℝ → D.Slice → SpinorPair) : turnBack (fun _ => v) w (0 : unitInterval) V = V :=
    funext₂ fun t y => by
      change formMul (star (turnPath (v y) (w y) 0)) (V t y) = V t y
      rw [turnPath_zero, star_one]
      exact pair_ext (mul_one _) rfl
  simp only [h5] at h4
  refine (h4.exists_turnBack ho hk hx1 hx.2 hA hφ hβ hv hw hc hvw 1).imp fun b hb => ?_
  simp only [h1] at h3 hb
  exact isStaticEnd_congr h3 hb

omit ho hv hw hc hvw hβ in
/-- Inverse gauge transformations carry the ends back. -/
private theorem isTurnedEnd_inv {H₁ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    {k : D.turns} {s s' : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
    (h : IsTurnedEnd (turnValues k⁻¹) ((SliceDatum.turnTerm k⁻¹ β - β) ∘L turnValues k⁻¹) s s') :
    IsTurnedEnd (turnValues k) ((SliceDatum.turnTerm k β - β) ∘L turnValues k) s' s where
  β₁_eq := h.β₁_eq.symm
  comp_terms z := by
    have h1 : CarriesOpposite β k⁻¹ (s.terms z) (s'.terms z) := h.comp_terms z
    have h2 := h1.inv
    rwa [inv_inv] at h2
  n_eq := by
    have h1 := turnValues_inv_comp k⁻¹
    rw [inv_inv] at h1
    rw [h.n_eq, ← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.id_comp]
  n'_eq := by
    have h1 := turnValues_inv_comp k⁻¹
    rw [inv_inv] at h1
    rw [h.n'_eq, ← ContinuousLinearMap.comp_assoc, h1, ContinuousLinearMap.id_comp]

/-- Ends at gauge equivalent pairs are carried to each other by small phases, up to a gauge
transformation. -/
private theorem exists_isTurnedEnd_of_phase {H₁ : Type} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] {k : D.turns} {γ w₁ κ₀ : D.Slice → ℂ} (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) {ξ : D.Slice → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    (hκ : ∀ y, γ y * w₁ y = Complex.exp (ξ y * Complex.I) * κ₀ y) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {s a : MovedEnd H₁ (Completion (SmoothSection D.pairs))}
    (hs : ∀ z : unitInterval, IsPairOperator he u
      (fun V => D.oppositePath γ (turnBack (fun _ => v) w z V)) (oppositeOperator (D.green β))
      (.const ℝ (s.terms z)) (fun _ y => imQ ((gaugeField he u w₁ x).1 y))
      fun _ => (gaugeField he u w₁ x).2)
    (ha : ∀ z : unitInterval, IsPairOperator he u
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w z V)) (oppositeOperator (D.green β))
      (.const ℝ (a.terms z)) (fun _ y => imQ (x.1 y)) fun _ => x.2) :
    ∃ (k₀ : D.turns) (z : unitInterval → D.turns)
      (s₂ : MovedEnd H₁ (Completion (SmoothSection D.pairs))), (∀ y, (k₀.1 y : ℂ) = κ₀ y) ∧
      k₀ * z 1 = k ∧ (∀ r y, ((z r).1 y : ℂ) = Complex.exp ((r * ξ y : ℝ) * Complex.I)) ∧
      z 0 = 1 ∧ Continuous (fun p : unitInterval × D.Slice => ((z p.1).1 p.2 : ℂ)) ∧
      (∀ t : D.Limit, Continuous fun r => SliceDatum.Limit.term (z r • t)) ∧
      IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂ s ∧
      ∀ r, CarriesOpposite β (z 1) (a.terms r) (s₂.terms r) := by
  refine (exists_turns_exp hξ).elim fun z h => ?_
  obtain ⟨hz0, hz, hzc, hzt⟩ := h
  have h1 : (k * (z 1)⁻¹) * z 1 = k := inv_mul_cancel_right k _
  have h2 : (k * (z 1)⁻¹)⁻¹ * k = z 1 := by
    have h2 : (k * (z 1)⁻¹)⁻¹ * k = (k * (z 1)⁻¹)⁻¹ * ((k * (z 1)⁻¹) * z 1) := by rw [h1]
    rw [h2, inv_mul_cancel_left]
  refine (SliceDatum.exists_isTurnedEnd (k * (z 1)⁻¹)⁻¹ β s).elim fun s₂ h => ?_
  refine ⟨k * (z 1)⁻¹, z, s₂, fun y => ?_, h1, hz, hz0, hzc, hzt, isTurnedEnd_inv h.1, fun r => ?_⟩
  · have h3 : ((k * (z 1)⁻¹).1 y : ℂ) * (z 1).1 y = k.1 y :=
      congrArg (fun k : D.turns => (k.1 y : ℂ)) h1
    rw [← hk, hκ, hz, mul_comm] at h3
    have h4 := Complex.exp_ne_zero (ξ y * Complex.I)
    simpa [h4] using h3
  · have h3 := carriesOpposite_of_isPairOperator ho hβ hv hw hc hvw hw₁ hk hx (ha r) (hs r)
    have h4 : CarriesOpposite β (k * (z 1)⁻¹)⁻¹ (s.terms r) (s₂.terms r) := h.1.comp_terms r
    exact h2 ▸ h3.comp h4

/-- Couplings which are nearly those of an exact end, after a gauge transformation. -/
private theorem areNearCouplings_turned {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
    {ρ δ ε : ℝ} {X : WideCurve D.Slice g} (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a)))
    {γ κ₀ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x)
    {s s₂ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)}
    {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {A φ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hs : IsExactEnd he u Z f η ρ γ x β v w s X) (hn : ‖n - s.n‖ ≤ δ) (hn' : ‖n' - s.n'‖ ≤ δ)
    {k₀ : D.turns} (hk₀ : ∀ y, (k₀.1 y : ℂ) = κ₀ y)
    (hs₂ : IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂
        { s with n := n, n' := n' })
    (hNC : ∀ s₁, X.IsStaticEnd he u Z f η ρ A φ (fun V => D.oppositePath 1
      (turnBack (fun _ => v) w 1 fun t y => gaugePair (direction he u y) ((κ₀ y)⁻¹ * γ y) (V t y)))
        (oppositeOperator (D.green β)) s₁ → a₀.AreNearCouplings ε Z.green s₁.n s₁.n') :
    a₀.AreNearCouplings (ε + δ) Z.green s₂.n s₂.n' := by
  refine (SliceDatum.exists_isTurnedEnd k₀⁻¹ β s).elim fun s₃ h => ?_
  refine (exists_isStaticEnd_turned ho hβ hv hw hc hvw hγ hx hs hM h.1 hA hφ).elim fun b hb => ?_
  have h1 (y : D.Slice) : ((k₀⁻¹).1 y : ℂ) = (κ₀ y)⁻¹ := by
    rw [← hk₀ y]
    exact Circle.coe_inv _
  simp only [h1] at hb
  have h2 := hNC _ hb
  have h3 {n₀ m₀ m₂ m₃ : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)}
      (hm₂ : n₀ = turnValues k₀ ∘L m₂) (hm₃ : m₃ = turnValues k₀⁻¹ ∘L m₀) (hm : ‖n₀ - m₀‖ ≤ δ) :
      ‖m₂ - m₃‖ ≤ δ := by
    have h4 : m₂ - m₃ = turnValues k₀⁻¹ ∘L (n₀ - m₀) := by
      rw [ContinuousLinearMap.comp_sub, ← hm₃, hm₂, ← ContinuousLinearMap.comp_assoc,
        turnValues_inv_comp, ContinuousLinearMap.id_comp]
    rw [h4]
    exact ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans hm) fun x =>
      ((completionCongr (D.turnSection k₀⁻¹)).norm_map ((n₀ - m₀) x)).trans_le
        ((n₀ - m₀).le_of_opNorm_le hm x)
  exact areNearCouplings_of_norm_sub_le (H₂ := Completion (SmoothSection D.pairs)) h2
    (h3 hs₂.n_eq h.1.n_eq hn) (h3 hs₂.n'_eq h.1.n'_eq hn')

/-- The terms which small phases carry along. -/
private theorem isPairOperator_of_phase {ξ : D.Slice → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    {z : D.turns} {r : ℝ} (hz : ∀ y, (z.1 y : ℂ) = Complex.exp ((r * ξ y : ℝ) * Complex.I))
    {x : MonopoleFloer.Field D.Slice} (hx : IsSmoothField x) {a b : D.ZeroTerm}
    (ha : IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
      (oppositeOperator (D.green β)) (.const ℝ a) (fun _ y => imQ (x.1 y)) fun _ => x.2)
    (h : CarriesOpposite β z a b) :
    IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
      (oppositeOperator (D.green β)) (.const ℝ b) (fun _ y => imQ ((gaugeField he u
        (fun y => Complex.exp ((r * ξ y : ℝ) * Complex.I)) x).1 y))
      fun _ => (gaugeField he u (fun y => Complex.exp ((r * ξ y : ℝ) * Complex.I)) x).2 :=
  IsPairOperator.carried ho hβ h (exp_mem_gaugeGroup hξ r) (γ := 1)
    (fun y => (one_mul _).trans (hz y).symm) hv hw hc hvw (r := 1) hx ha

/-- **Exact ends at gauge equivalent pairs**, at one scale. -/
private theorem exists_isNearTurn_of_phase {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ}
    {η : Fin g → ℝ → ℝ} {ρ δ ε ε' M : ℝ} {X X₀ : WideCurve D.Slice g} (hα : Z.α ≤ 0) (hβ' : 1 ≤ Z.β)
    (hη : ∀ j, Continuous (η j)) (hM : ∀ a, IsStripTest Z.α Z.β a →
      IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a))) {k : D.turns}
    {γ w₁ κ₀ : D.Slice → ℂ} (hγ : γ ∈ gaugeGroup D.Slice) (hw₁ : w₁ ∈ gaugeGroup D.Slice)
    (hk : ∀ y, γ y * w₁ y = (k.1 y : ℂ)) {ξ : D.Slice → ℝ} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ)
    (hκ : ∀ y, γ y * w₁ y = Complex.exp (ξ y * Complex.I) * κ₀ y) {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x)
    {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)}
    {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
    {A φ A₀ φ₀ : D.Slice → ℍ[ℝ]} (hA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A)
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hs : IsExactEnd he u Z f η ρ γ (gaugeField he u w₁ x) β v w s X) (hn : ‖n - s.n‖ ≤ δ)
    (hn' : ‖n' - s.n'‖ ≤ δ) (ha : IsExactEnd he u Z f η ρ 1 x β v w a X₀)
    (ha₀ : X₀.IsStaticEnd he u Z f η ρ A₀ φ₀
      (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β)) a₀)
    (hsa : s.β₁ = a.β₁)
    (hGV : ∀ z ∈ Icc (0 : ℝ) 1, ∀ b,
      let x₁ := gaugeField he u (fun y => Complex.exp ((z * ξ y : ℝ) * Complex.I)) x
      IsPairOperator he u (fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
        (oppositeOperator (D.green β)) (.const ℝ b) (fun _ y => imQ (x₁.1 y)) (fun _ => x₁.2) →
      IsSmallTermWith ε M (oppositeOperator (D.green β)) (a₀.β₂.compLpL 2 volume)
        ((b - a₀.β₂).compLpL 2 volume))
    (hNC : ∀ s₁, X.IsStaticEnd he u Z f η ρ A φ (fun V => D.oppositePath 1
      (turnBack (fun _ => v) w 1 fun t y => gaugePair (direction he u y) ((κ₀ y)⁻¹ * γ y) (V t y)))
        (oppositeOperator (D.green β)) s₁ → a₀.AreNearCouplings ε' Z.green s₁.n s₁.n')
    (hε : ε' + δ = ε) :
    ∃ (k₀ : D.turns) (z : unitInterval → D.turns)
      (s₂ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))),
      (∀ y, (k₀.1 y : ℂ) = κ₀ y) ∧ k₀ * z 1 = k ∧
      (∀ r y, ((z r).1 y : ℂ) = Complex.exp ((r * ξ y : ℝ) * Complex.I)) ∧
      IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂
        { s with n := n, n' := n' } ∧
      ∀ t, IsNearTurn ε M Z.green β t z a s₂ a₀ := by
  refine (exists_isTurnedEnd_of_phase ho hβ hv hw hc hvw (s := { s with n := n, n' := n' }) hw₁ hk
    hξ hκ hx hs.isPairOperator ha.isPairOperator).elim fun k₀ h => h.elim fun z h => h.elim
      fun s₂ h => ?_
  obtain ⟨hk₀, hk₁, hz, hz0, hzc, hzt, hs₂, hzs⟩ := h
  have hu := SliceDatum.contMDiff_of_areOpposite ho
  have hu' := contMDiff_direction he u hu.1 hu.2
  have h1 := coupling_eq (H := Completion (SmoothSection D.pairs)) ha₀ ha.isStaticEnd hα hβ' hη
    (denseRange_opposite (denseRange_green hβ))
  refine ⟨k₀, z, s₂, hk₀, hk₁, hz, hs₂, fun t => ⟨hz0, hzc, hzt t, hs₂.β₁_eq.symm.trans hsa, hzs,
    h1.1, h1.2.1, h1.2.2, ?_, ?_⟩⟩
  · intro r b h
    exact hGV r r.2 b (isPairOperator_of_phase ho hβ hv hw hc hvw hξ (hz r) hx
      ha.isStaticEnd.isPairOperator h)
  · exact hε ▸ areNearCouplings_turned ho hβ hv hw hc hvw hM hγ
      (isSmoothField_gaugeField hu' hw₁ hx) hA hφ hs hn hn' hk₀ hs₂ hNC

end Datum

section Scale

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {g : ℕ} {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} (hu : ContMDiff (𝓡 3) ((𝓡 3).prod
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y)))
  (hu0 : ∀ x, u x ≠ 0) {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}

include hu hu0

/-- **Phases between exact solutions**, for all spaces of paths. -/
private theorem exists_phase_near {X X₀ : WideCurve Y g} (hX : X.HasSameEnd he u Z X₀)
    (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η) (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β)
    {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]} {x₀ : ℝ → MonopoleFloer.Field Y}
    (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hX₀ : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    {c : Y → ℝ} {N : Set Y} (hN : IsOpen N) (hc : tsupport c ⊆ N) :
    ∃ Λ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, δ ≤ ε / 2 ∧ ∀ᶠ ρ in atTop,
      IsSmoothField (x₀ ρ) ∧
      (∀ a, IsStripTest Z.α Z.β a →
        IsTestField univ (X.mode he u (1 / 2) f ρ (cutStrip η 1 a))) ∧
      ∀ {γ w₁ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair},
      γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → w₁ ∈ gaugeGroup Y →
      IsNearbyMean e (1 / 64) δ ρ A φ V (gaugeField he u w₁ (x₀ ρ)) →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      ∃ (κ : Y → ℂ) (ξ : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
        (∀ y, γ y * w₁ y = Complex.exp (ξ y * Complex.I) * κ y) ∧ (∀ y, c y ≠ 0 → κ y = 1) ∧
        ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
          {ι : (ℝ → Y → SpinorPair) → SquarePaths H} {R : PathOperator H}
          {s₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) H},
          (∀ V V', IsTestField univ V → IsTestField univ V' →
            ⟪ι V, ι V'⟫ = ∫ p : ℝ × Y, ⟪V p.1 p.2, V' p.1 p.2⟫ ∂(volume.prod (frameVolume e))) →
          X₀.IsStaticEnd he u Z f η ρ (A₀ ρ) (φ₀ ρ) ι R s₀ →
          (∀ z ∈ Icc (0 : ℝ) 1, ∀ b,
            let x₁ := gaugeField he u (fun y => Complex.exp ((z * ξ y : ℝ) * Complex.I)) (x₀ ρ)
            IsPairOperator he u ι R (.const ℝ b) (fun _ y => imQ (x₁.1 y)) (fun _ => x₁.2) →
            IsSmallTermWith ε (Λ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / ε) R (s₀.β₂.compLpL 2 volume)
              ((b - s₀.β₂).compLpL 2 volume)) ∧
          ∀ s₁, X.IsStaticEnd he u Z f η ρ A φ
            (fun V => ι fun t y => gaugePair (direction he u y) ((κ y)⁻¹ * γ y) (V t y)) R s₁ →
              s₀.AreNearCouplings (ε / 2) Z.green s₁.n s₁.n' := by
  obtain ⟨C, hW⟩ := h₀.exists_phase_of_isNearbyMean hu hu0 hN hc
  obtain ⟨Λ, hΛ, hGV⟩ := exists_isSmallTermWith_phase.{0, 0} (he := he) hu hu0 C
  obtain ⟨K₀, τ₀, τ, -, hτ₀, hτ, h₀⟩ := h₀
  refine ⟨Λ, hΛ, fun ε hε => ?_⟩
  obtain ⟨ρ₁, hGV⟩ := hGV ε hε
  obtain ⟨δ, hδ, hNC⟩ := hX.exists_areNearCouplings hf hη hα hβ (half_pos hε.1)
  refine ⟨min (δ / 2) (ε / 2), lt_min (half_pos hδ) (half_pos hε.1), min_le_right _ _, ?_⟩
  have hδ' : ∀ᶠ ρ : ℝ in atTop, ρ ^ (-(1 / 8) : ℝ) ≤ δ / 10 :=
    (tendsto_rpow_neg_atTop (by norm_num)).eventually_le_const (by positivity)
  filter_upwards [h₀, hW, hNC, hX₀ δ hδ, hδ', eventually_ge_atTop ρ₁, eventually_ge_atTop 1]
    with ρ ⟨v₀, m₀, V₀, hS, hV₀s, hV₀⟩ hW hNC hX₀ hδ' hρ₁ hρ
  replace hτ : τ ≤ 1 / 64 := hτ.trans (by norm_num)
  have hp : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
    contMDiff_const.prodMk contMDiff_id
  have hA₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A₀ ρ) := hS.contMDiff_form.comp hp
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ₀ ρ) := hS.contMDiff_spinor.comp hp
  have hV₁ := hV₀s.mono hτ hρ
  have hV₂ : IsNearbyEnd e (1 / 64) ρ (A₀ ρ) (φ₀ ρ) V₀ (x₀ ρ) :=
    { hV₀ with
      norm_le := fun y => (hV₀.norm_le y).trans
        (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))
      windowMean_le := hV₀.windowMean_le.trans
        (Real.rpow_le_rpow_of_exponent_le hρ (by linarith)) }
  have hS' := hX.isWide.isCurveSetting
  refine ⟨hV₀.isSmoothField hA₀ hφ₀, fun a ha => hX.isWide.isTestField_mode_cutStrip Z.r_pos hf
    one_half_pos hη contDiff_const (by simp [hX.eq_empty]) hρ ha, ?_⟩
  intro γ w₁ A φ V hγ hγc hw₁ hV hXA hN'
  obtain ⟨κ, ξ, hκ, hξ, hκξ, hκc, hξρ, hWz⟩ := hW hw₁ hγ hγc hN' hV hV₂ (hV₁ 0).1
  refine ⟨κ, ξ, hξ, hκξ, hκc, ?_⟩
  intro H _ _ _ ι R s₀ hι hs₀
  refine ⟨?_, fun s₁ hs₁ => ?_⟩
  · intro z hz b x₁ hb
    obtain ⟨W, hW, hWC, hW1, hW2⟩ := hWz z hz
    refine hGV hρ₁ (hS.contMDiff_unit.comp hp).continuous (hS.dotProduct_unit 0) hA₀ hφ₀
      (hS.isUniformlyOnto.mono (hτ₀.trans hτ) hρ) hV₂ hV₁ hV.contMDiff.continuous hV.windowFour_le
      (contMDiff_const.mul hξ) (fun y => ?_) hW hWC hW1 hW2 hι hs₀.isPairOperator hb
    exact (abs_mul z (ξ y)).trans_le ((mul_le_of_le_one_left (abs_nonneg _)
      (abs_le.2 ⟨by linarith [hz.1], hz.2⟩)).trans (hξρ y))
  · refine hNC (k := fun y => (κ y)⁻¹ * γ y) (mul_mem_gaugeGroup (inv_mem_gaugeGroup hκ) hγ) hι
      ⟨hXA.1, hXA.2, fun p hp => ?_⟩ hX₀ (fun y => ?_) hs₁ hs₀
    · have h1 : min (δ / 2) (ε / 2) ≤ δ := (min_le_left _ _).trans (half_le_self hδ.le)
      exact ⟨(hXA.3 p hp).1.trans h1, (hXA.3 p hp).2.trans h1⟩
    · have hn := direction_sq_add_sq_add_sq he u (hS'.field_ne_zero y)
      refine (norm_spinorSMul_inv_mul_sub_le hn (hκ.2 y) (hγ.2 y) (hκξ y) (hV.spinor_eq y)
        (hV₀.spinor_eq y)).trans ?_
      have h1 : ‖(x₀ ρ).2 y‖ ≤ ‖φ₀ ρ y‖ + ‖(V₀ y).snd‖ := by
        rw [← hV₀.spinor_eq y]
        exact norm_add_le _ _
      refine le_trans ?_ (error_le hρ hδ' (abs_nonneg (ξ y)) (hξρ y) ((hS.norm_le 0 y).2.1.trans
        (Real.rpow_le_rpow_of_exponent_le hρ (by linarith))) ((WithLp.norm_snd_le _ (V₀ y)).trans
          (hV₂.norm_le y)) ((hV.norm_snd_le y).trans (by gcongr; exact min_le_left _ _)))
      gcongr

/-- **Two exact ends over one solution.** The end `s` over the curve `X` is in the gauge `γ`, and
its static pair is that of the end `a` over `X₀`, after the gauge transformation `w₁`. Both gauge
transformations together are `k₀ * z 1`, where `k₀` is one where `c` is not zero and `z` is a path
of exponentials from one. Then `z` carries `a` to an end `s₂` which `k₀` carries to `s`, and on the
whole path the terms are close to those of the end `a₀` at the pair `(A₀ ρ, φ₀ ρ)`. The couplings
of `s` may be changed a little first. -/
theorem WideCurve.HasSameEnd.exists_isNearTurn {X X₀ : WideCurve Y g}
    (hX : X.HasSameEnd he u Z X₀) (hf : IsProfile (1 / 2) f) (hη : IsEdgeCutoff Z.p₁ Z.q η)
    (hα : Z.α ≤ 0) (hβ : 1 ≤ Z.β) {w₀ : Y → Fin 3 → ℝ} {A₀ φ₀ : ℝ → Y → ℍ[ℝ]}
    {x₀ : ℝ → MonopoleFloer.Field Y} (h₀ : IsNearExplicit he u w₀ A₀ φ₀ x₀)
    (hX₀ : ∀ δ > 0, ∀ᶠ ρ in atTop, X₀.IsNear he u (1 / 2) f δ ρ (fun _ => A₀ ρ) fun _ => φ₀ ρ)
    {c : Y → ℝ} {N : Set Y} (hN : IsOpen N) (hc : tsupport c ⊆ N) :
    ∃ Λ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, ∀ᶠ ρ in atTop, ∀ {V : Type}
      [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (v₁ : V), let D := P.datum v₁
      AreOpposite e D.frame u D.field 0 0 →
      ∀ {β : D.ZeroTerm} {k : D.turns} {γ w₁ : Y → ℂ} {A φ : Y → ℍ[ℝ]} {V : Y → SpinorPair}
        {v w : Y → Fin 3 → ℝ} {c₁ : ℝ}
        {s a : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))}
        {n n' : IntervalFunctions g Z.α Z.β →L[ℝ] Completion (SmoothSection D.pairs)}
        {a₀ : CoupledEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))},
      (D.line (.const ℝ β)).IsInvertible →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v → ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ w →
      0 < c₁ → (∀ y, c₁ ≤ 1 + w y ⬝ᵥ v y) →
      -- the end `s`
      γ ∈ gaugeGroup Y → (∀ y, c y ≠ 0 → γ y = 1) → w₁ ∈ gaugeGroup Y →
      (∀ y, γ y * w₁ y = (k.1 y : ℂ)) →
      IsExactEnd he u Z f η ρ γ (gaugeField (Y := Y) he u w₁ (x₀ ρ)) β v w s X →
      ‖n - s.n‖ ≤ δ → ‖n' - s.n'‖ ≤ δ →
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ A → ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
      IsNearbyMean e (1 / 64) δ ρ A φ V (gaugeField he u w₁ (x₀ ρ)) →
      X.IsNear he u (1 / 2) f δ ρ (fun _ => A) (fun _ => φ) →
      (∀ y ∈ N, A y = A₀ ρ y ∧ φ y = φ₀ ρ y) →
      -- the ends `a` and `a₀`
      IsExactEnd he u Z f η ρ 1 (x₀ ρ) β v w a X₀ →
      X₀.IsStaticEnd he u Z f η ρ (A₀ ρ) (φ₀ ρ) (fun V => D.oppositePath 1
        (turnBack (fun _ => v) w 1 V)) (oppositeOperator (D.green β)) a₀ →
      ∃ (k₀ : D.turns) (z : unitInterval → D.turns) (ξ : Y → ℝ)
        (s₂ : MovedEnd (IntervalFunctions g Z.α Z.β) (Completion (SmoothSection D.pairs))),
        (∀ y, c y ≠ 0 → k₀.1 y = 1) ∧ k₀ * z 1 = k ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ξ ∧
        (∀ r y, ((z r).1 y : ℂ) = Complex.exp ((r * ξ y : ℝ) * Complex.I)) ∧
        IsTurnedEnd (turnValues k₀) ((SliceDatum.turnTerm k₀ β - β) ∘L turnValues k₀) s₂
          { s with n := n, n' := n' } ∧
        ∀ t, IsNearTurn ε (Λ * (ρ ^ (1 / 64 : ℝ)) ^ 3 / ε) Z.green β t z a s₂ a₀ := by
  borelize Y
  refine (exists_phase_near hu hu0 hX hf hη hα hβ h₀ hX₀ hN hc).elim fun Λ h => ?_
  refine ⟨Λ, h.1, fun ε hε => (h.2 ε hε).elim fun δ h => ?_⟩
  have hδ := h.2.1
  refine ⟨δ, h.1, h.2.2.mono fun ρ h => ?_⟩
  intro V _ _ P v₁ D ho β k γ w₁ A φ V v w c₁ s a n n' a₀ hβ' hv hw hc₁ hvw hγ hγc hw₁ hk hs hn hn'
    hA hφ hAV hXA hN' ha ha₀
  obtain ⟨hx, hM, h⟩ := h
  refine (h hγ hγc hw₁ hAV hXA hN').elim fun κ h => h.elim fun ξ h => ?_
  obtain ⟨hξ, hκ, hκc, h⟩ := h
  have h1 := h (ι := fun V => D.oppositePath 1 (turnBack (fun _ => v) w 1 V))
    (fun _ _ => inner_turnBack (D := D) ho hv hw hc₁ hvw he) ha₀
  have h2 := exists_isNearTurn_of_phase (D := D) (A₀ := A₀ ρ) (φ₀ := φ₀ ρ) (ε' := ε / 2)
    (κ₀ := κ) (γ := γ) (A := A) (φ := φ) (ξ := ξ) (δ := ε / 2) (ε := ε) (a₀ := a₀) ho hβ' hv hw hc₁
    hvw hα hβ (fun j => (hη.contDiff j).continuous) hM hγ hw₁ hk hξ hκ
    hx hA hφ hs (hn.trans hδ) (hn'.trans hδ) ha ha₀ ((hs.isStaticEnd.stripTerm_eq 0).symm.trans
      (hX.stripTerm_eq.trans (ha.isStaticEnd.stripTerm_eq 0))) h1.1 h1.2 (add_halves ε)
  refine h2.elim fun k₀ h => h.elim fun z h => h.elim fun s₂ h => ?_
  obtain ⟨hk₀, hk₁, hz, hs₂, h⟩ := h
  exact ⟨k₀, z, ξ, s₂, fun y hy => Circle.ext ((hk₀ y).trans (hκc y hy)), hk₁, hξ, hz, hs₂, h⟩

end Scale

end SeibergWitten.VortexSurface
