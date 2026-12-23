/-
The spectral flow against the Chern-Simons functional for spinors which are small near curves.
-/
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.Flow
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.VaryingMass
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ZerosMass

/-!
# The flow against the functional near the zeros of a field

Consider solutions of the Seiberg–Witten equations for a large perturbation along a field with zeros
along curves. Their spinors are small near the curves. The spectral flow from the extended Hessian
at zero to that at such a pair is the Chern-Simons functional of its one-form, up to an error which
is of lower order in the size `r` of the perturbation.

The spinor has a direction off the curves, which we turn to a constant; then the extended Hessian is
close to a mass which varies with the length of the field.

## Main result

* `SeibergWitten.FlowAsymptotics.exists_abs_boundedFlow_sub_le_of_zeros`
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory MonopoleFloer
open FarTopology.InstantonClosed FurtherProofs.MonopoleKnot SpectralFlow
  SpectralFlow.CompactResolvent
open SeibergWitten.VortexLine (massTerm inner_massTerm)

noncomputable section

namespace SeibergWitten.FlowAsymptotics

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : InstantonFloer.Closed.OrientedFrame o)

/-- The flow from a bounded term to a transform of a zero part with a varying mass. -/
private theorem exists_abs_boundedFlow_add_gaugeFlow_le (K : ℝ) :
    ∃ C : ℝ, ∀ {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
      (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ),
      IsComparable e.isFrame he' K → ∀ m ≥ C, ∀ r ≥ m, ∀ μ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ →
        (∀ y, m ≤ μ y ∧ μ y ≤ r) → (∀ k y, |frameDeriv e' k μ y| ≤ μ y ^ 2 / 6) →
        ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → (∀ y, 0 ≤ f y) →
        (∀ k y, |frameDeriv e' k f y| ≤ K * r) → ∀ g : M → ℝ, Continuous g → (∀ y, 0 ≤ g y) →
        ∀ Z₀ ∈ symmOps (Lp SpinorPair 2 (frameVolume e')),
        (∀ v, ∀ᵐ y ∂frameVolume e', ‖(Z₀ v : M → SpinorPair) y‖ ≤ K * ‖v y‖) →
        ∀ Z ∈ symmOps (Lp SpinorPair 2 (frameVolume e')), ∀ {G G' : M → SpinorPair →L[ℝ] SpinorPair}
          (hG : IsGaugeField (I := 𝓡 3) sliceSymbol G G'),
          (∀ v, ∀ᵐ y ∂frameVolume e',
            ‖((gaugeTerm he' isFrameChange_one hG + conjOp (gaugeIsometry he' hG) Z) v :
              M → SpinorPair) y - μ y • massTerm 1 (v y)‖ ≤ K * r * ‖v y‖ ∧ (f y < 1 →
                ‖((gaugeTerm he' isFrameChange_one hG + conjOp (gaugeIsometry he' hG) Z) v :
                  M → SpinorPair) y - μ y • massTerm 1 (v y)‖ ^ 2 ≤
                    μ y ^ 2 * g y * ‖v y‖ ^ 2)) →
          ∀ T ∈ symmOps (Lp SpinorPair 2 (frameVolume e')), ‖T - Z‖ ≤ K →
            |(boundedFlow (SeibergWitten.jetValue he' SpinorPair)
              (diracL he' sliceSymbol _ isFrameChange_one) Z₀ T : ℝ) +
                gaugeFlow he' isFrameChange_one hG| ≤
              C * (1 + (Real.log (r / m) + 1) * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e')) := by
  obtain ⟨C, hC⟩ := exists_abs_boundedFlow_le_mul_log isCliffordSystem_sliceSymbol
    (inner_massTerm 1) massTerm_sliceSymbol norm_massTerm_one e.isFrame K
  refine ⟨C, fun {e'} he' hh m hm r hr μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 Z₀ hZ₀ hZ₀1 Z hZ {G G'} hG
    h T hT hTZ => ?_⟩
  have hcr := compactResolvent_diracL isCliffordSystem_sliceSymbol he'
    (isFrameChange_one (I := 𝓡 3) (M := M))
  have hs := (intertwines_fieldIsometry isCliffordSystem_sliceSymbol he' isFrameChange_one
    hG).mem_symmOps hcr hcr
  rw [← Int.cast_add, boundedFlow_add_gaugeFlow isCliffordSystem_sliceSymbol hZ₀ hT hG]
  exact hC he' hh m hm r hr μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 Z₀ hZ₀ hZ₀1 _
    (add_mem_symmOps hs (conjOp_mem_symmOps _ hZ)) h _ (add_mem_symmOps hs
      (conjOp_mem_symmOps _ hT)) (norm_add_conjOp_sub_le _ _ hTZ)

/-- The square of the difference from a mass in terms of its density. -/
private theorem sq_mul_le_of_one_add_le {C a b p g w : ℝ} {T : Fin 3 → ℝ} (ha : 0 ≤ a)
    (hab : a ≤ (C + ∑ k, T k + b) * w) (h : 1 + ∑ k, T k ^ 2 + b ^ 2 ≤ p * g) :
    a ^ 2 ≤ p * (5 * (C ^ 2 + 1) * g) * w ^ 2 := by
  refine (pow_le_pow_left₀ ha hab 2).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ((sq_add_sum_add_le C b T).trans ?_) (sq_nonneg w)
  have h1 := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ C ^ 2 + 1)
  have h2 : 0 ≤ C ^ 2 * (∑ k, T k ^ 2 + b ^ 2) := by positivity
  linarith

/-- The difference from a varying mass is at most the largest mass. -/
private theorem add_sum_le {C K L r μ : ℝ} {φ n h : ℍ[ℝ]} (hn : ‖n‖ = 1) (hh : ‖h‖ = 1)
    (hr : 1 ≤ r) (hC : 0 ≤ C) (hL : C + 4 * |K| + 1 ≤ L) (hφ : ‖φ‖ ≤ K * r) (hμ0 : 0 ≤ μ)
    (hμ : μ ≤ r) {T : Fin 3 → ℝ} (hT : ∀ k, T k ≤ K * r) :
    C + ∑ k, T k + ‖φ * n - μ • h‖ ≤ L * r := by
  have h2 : ‖φ * n - μ • h‖ ≤ K * r + r := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn, mul_one, norm_smul, hh, mul_one, Real.norm_of_nonneg hμ0]
    linarith
  have h3 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hT k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat] at h3
  have h4 := mul_le_mul_of_nonneg_right hL (by linarith : 0 ≤ r)
  have h5 := mul_le_mul_of_nonneg_left hr hC
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self K) (by linarith : 0 ≤ r)
  linarith

/-- The flow from the pair zero to a pair with a varying mass is the degree of the vacuum. -/
theorem exists_abs_boundedFlow_add_gaugeDegree_le_mul_log {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ m ≥ C, ∀ r ≥ m, ∀ x (hx : IsSmoothField x), (∀ y, ‖x.2 y‖ ≤ K * r) →
        ∀ h ∈ InstantonFloer.Closed.gaugeGroup M, (∀ k y, ‖twistedDeriv e'.toFun
          (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k h y‖ ≤ K * r) →
        ∀ μ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ μ → (∀ y, m ≤ μ y ∧ μ y ≤ r) →
          (∀ k y, |frameDeriv e'.toFun k μ y| ≤ μ y ^ 2 / 6) →
        ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → (∀ y, 0 ≤ f y) →
          (∀ k y, |frameDeriv e'.toFun k f y| ≤ K * r) →
        ∀ g : M → ℝ, Continuous g → (∀ y, 0 ≤ g y) →
          (∀ y, f y < 1 → 1 + ∑ k, ‖twistedDeriv e'.toFun (fun y => imQ (n y))
            (fun k y => x.1 y k / 2) k h y‖ ^ 2 + ‖x.2 y * imQ (n y) - μ y • h y‖ ^ 2 ≤
              μ y ^ 2 * g y) →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |(boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T : ℝ) +
            InstantonFloer.Closed.gaugeDegree e' h| ≤
              C * (1 + (Real.log (r / m) + 1) *
                (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e'.toFun)) := by
  obtain ⟨L₁, hKL₁, hd⟩ := exists_norm_frameDeriv_le_of_isComparable e (imQCLM.contMDiff.comp hn) K
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_ae_norm_turned_sub_le (Y := M) L₁
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_ae_norm_zeroPart_le (Y := M) L₁
  obtain ⟨L, hL, hKL, hC₂L, hC₁L⟩ : ∃ L, 0 ≤ L ∧ K ≤ L ∧ C₂ ≤ L ∧ C₁ + 4 * |K| + 1 ≤ L :=
    ⟨C₁ + 4 * |K| + 1 + C₂, by positivity, by linarith [le_abs_self K, abs_nonneg K],
      by linarith [abs_nonneg K], by linarith⟩
  obtain ⟨C₃, hC₃⟩ := exists_abs_boundedFlow_add_gaugeFlow_le e L
  refine ⟨|C₃| * (5 * (C₁ ^ 2 + 1)) + |C₃| + 1, ?_⟩
  intro e' he u hu1 hu0 hu h0 m hm r hr x hx hxr h hh hhd μ hμ hμ1 hμ2 f hf hf0 hf1 g hg hg0 hfg Z₀
    Z hZ₀ hZ T hT hTZ
  subst hu
  have hP : 0 ≤ |C₃| * (5 * (C₁ ^ 2 + 1)) := by positivity
  have hm1 : 1 ≤ m := by linarith [abs_nonneg C₃]
  have hr1 : 1 ≤ r := hm1.trans hr
  obtain ⟨G, G', hG, hGh, hflow⟩ := exists_isGaugeField_sliceSymbol e' hh
  have hs := isGradientOf_chernSimonsDirac e'.isFrame u hu1 hu0
  have hK1 (y : M) (i j k : Fin 3) := (he.structureFunction_le y i j k).trans hKL₁
  have h1 := hC₁ e'.isFrame hu0 hK1 (hd he) hn hx hZ h hh hG (fun y v => hGh y v.fst v.snd) μ
  have h2 := hC₂ e'.isFrame hu0 hK1 (hd he) hn h0 hZ₀
  have key := hC₃ e'.isFrame (he.mono hKL) m (by linarith [le_abs_self C₃]) r hr μ hμ hμ1 hμ2 f hf
    hf0 (fun k y => (hf1 k y).trans (mul_le_mul_of_nonneg_right hKL (by linarith)))
    (fun y => 5 * (C₁ ^ 2 + 1) * g y) (continuous_const.mul hg)
    (fun y => mul_nonneg (by positivity) (hg0 y)) Z₀
    (hZ₀.mem_symmOps isCliffordSystem_sliceSymbol
      (isSymmetric_sliceOperator hn isSmoothMap_zero h0 hs))
    (fun v => (h2 v).mono fun y h => h.trans (mul_le_mul_of_nonneg_right hC₂L (norm_nonneg _))) Z
    (hZ.mem_symmOps isCliffordSystem_sliceSymbol
      (isSymmetric_sliceOperator hn isSmoothMap_zero hx hs)) hG
    (fun v => (h1 v).mono fun y h => ⟨h.trans (mul_le_mul_of_nonneg_right
      (add_sum_le (norm_imQ_direction e'.isFrame (hu0 y)) (hh.2 y) hr1 hC₁0 hC₁L (hxr y)
        (by linarith [hμ1 y]) (hμ1 y).2 (hhd · y)) (norm_nonneg _)),
        fun hfy => sq_mul_le_of_one_add_le (norm_nonneg _) h (hfg y hfy)⟩) T hT (hTZ.trans hKL)
  have h5 : ∫ y, (f y + 5 * (C₁ ^ 2 + 1) * g y) ∂frameVolume e'.toFun ≤
      5 * (C₁ ^ 2 + 1) * ∫ y, (f y + g y) ∂frameVolume e'.toFun := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_frameVolume e'.isFrame
      (hf.continuous.add (continuous_const.mul hg))) (integrable_frameVolume e'.isFrame
        (continuous_const.mul (hf.continuous.add hg))) fun y => ?_
    linarith [mul_nonneg (by positivity : 0 ≤ 5 * C₁ ^ 2 + 4) (hf0 y)]
  have h6 : 0 ≤ ∫ y, (f y + 5 * (C₁ ^ 2 + 1) * g y) ∂frameVolume e'.toFun :=
    integral_nonneg fun y => add_nonneg (hf0 y) (mul_nonneg (by positivity) (hg0 y))
  have h7 : 0 ≤ Real.log (r / m) + 1 :=
    add_nonneg (Real.log_nonneg ((one_le_div (by linarith)).2 hr)) zero_le_one
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5
    (pow_nonneg (by linarith) 3 : 0 ≤ r ^ 3)) h7
  have h9 : 0 ≤ (Real.log (r / m) + 1) * (r ^ 3 * ∫ y, (f y + g y) ∂frameVolume e'.toFun) :=
    mul_nonneg h7 (mul_nonneg (pow_nonneg (by linarith) 3)
      (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y)))
  rw [hflow] at key
  refine key.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity)).trans ?_)
  have h10 := mul_le_mul_of_nonneg_left h8 (abs_nonneg C₃)
  have h11 := mul_nonneg (by positivity : 0 ≤ |C₃| + 1) h9
  linarith

/-- The mass is a power of the scale. -/
private theorem log_add_one_le {C t : ℝ} (hC : 1 ≤ C) (ht : 1 ≤ t) :
    Real.log (C * t ^ 6 / t ^ 4) + 1 ≤ (4 * C + 1) * √t := by
  have ht0 : 0 < t := by linarith
  have h1 : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have h2 : C * t ^ 6 / t ^ 4 ≤ (C * √t) ^ 4 := by
    have h3 : √t ^ 4 = t ^ 2 := by rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt ht0.le]
    have h4 : C * t ^ 6 / t ^ 4 = C * t ^ 2 := by field_simp
    rw [h4, mul_pow, h3]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by norm_num)) (by positivity)
  have h3 := Real.log_le_log (by positivity) h2
  have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < C * √t)
  rw [Real.log_pow] at h3
  push_cast at h3
  linarith

/-- The errors together. -/
private theorem abs_mul_sub_le {p F D c C₁ C₂ C₃ t P Q W : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C₁)
    (ht : 1 ≤ t) (hW : 0 ≤ W) (hP0 : 0 ≤ P) (hQ0 : 0 ≤ Q)
    (h₁ : |F + D| ≤ C₂ * (1 + (Real.log (C₁ * t ^ 6 / t ^ 4) + 1) * ((C₁ * t ^ 6) ^ 3 * P)))
    (h₂ : |p * D + c| ≤ C₃ * (C₁ * t ^ 6 * (1 + Q))) (hP : P ≤ C₁ / t ^ 7 * (1 + W))
    (hQ : Q ≤ W + C₁ * t ^ 5 * (1 + W)) :
    |p * F - c| ≤ (p * (|C₂| * (1 + (4 * C₁ + 1) * C₁ ^ 4)) + 2 * C₁ ^ 2 * |C₃|) *
      (t ^ 11 * √t * (1 + W)) := by
  have ht0 : 0 < t := by linarith
  have hs : 1 ≤ √t := Real.one_le_sqrt.2 ht
  have ht11 : 1 ≤ t ^ 11 := one_le_pow₀ ht
  have h0 : 1 ≤ t ^ 11 * √t * (1 + W) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le ht11 hs) (by linarith)
  have hl : 0 ≤ Real.log (C₁ * t ^ 6 / t ^ 4) + 1 := by
    refine add_nonneg (Real.log_nonneg ((one_le_div (by positivity)).2 ?_)) zero_le_one
    exact (pow_le_pow_right₀ ht (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hC)
  have h3 : |F + D| ≤ |C₂| * (1 + (4 * C₁ + 1) * C₁ ^ 4) * (t ^ 11 * √t * (1 + W)) := by
    have h4 : (C₁ * t ^ 6) ^ 3 * P ≤ C₁ ^ 4 * t ^ 11 * (1 + W) := by
      refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans_eq ?_
      field_simp
    have h5 := mul_le_mul (log_add_one_le hC ht) h4 (by positivity) (by positivity)
    refine h₁.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity)).trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg C₂)
    linarith
  have h4 : |p * D + c| ≤ 2 * C₁ ^ 2 * |C₃| * (t ^ 11 * √t * (1 + W)) := by
    refine h₂.trans ((mul_le_mul_of_nonneg_right (le_abs_self C₃) (by positivity)).trans ?_)
    have h5 : C₁ * t ^ 6 * (1 + Q) ≤ 2 * C₁ ^ 2 * (t ^ 11 * √t * (1 + W)) := by
      have h6 : 1 ≤ C₁ * t ^ 5 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ ht)
      have h7 : 1 + Q ≤ 2 * (C₁ * t ^ 5) * (1 + W) := by nlinarith
      refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans ?_
      have h8 : 0 ≤ 2 * C₁ ^ 2 * t ^ 11 * (1 + W) := by positivity
      have h9 := mul_le_mul_of_nonneg_left hs h8
      linarith
    linarith [mul_le_mul_of_nonneg_left h5 (abs_nonneg C₃)]
  rw [show p * F - c = p * (F + D) - (p * D + c) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hp]
  linarith [mul_le_mul_of_nonneg_left h3 hp]

omit [T2Space M] in
/-- The integral of the deviation bounds the integrals of its parts. -/
private theorem integral_add_sum_le {e' : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {A : M → ℝ}
    {S D T : Fin 3 → M → ℝ} (hA : Continuous A) (hS : ∀ k, Continuous (S k))
    (hD : ∀ k, Continuous (D k)) (hT : ∀ k, Continuous (T k)) (hA0 : ∀ y, 0 ≤ A y)
    (hS0 : ∀ k y, 0 ≤ S k y) (hD0 : ∀ k y, 0 ≤ D k y) :
    ∫ y, (A y + ∑ k, D k y) ∂frameVolume e' ≤ ∫ y, (A y + ∑ k, (S k y + D k y)) ∂frameVolume e' ∧
      ∫ y, ∑ k, (S k y + T k y) ∂frameVolume e' ≤
        ∫ y, (A y + ∑ k, (S k y + D k y)) ∂frameVolume e' + ∫ y, ∑ k, T k y ∂frameVolume e' := by
  have h1 := integrable_frameVolume he'
    (hA.add (continuous_finsetSum Finset.univ fun k _ => (hS k).add (hD k)))
  have h2 := integrable_frameVolume he' (continuous_finsetSum Finset.univ fun k _ => hT k)
  refine ⟨integral_mono (integrable_frameVolume he' (hA.add (continuous_finsetSum Finset.univ
    fun k _ => hD k))) h1 fun y => add_le_add_right (Finset.sum_le_sum fun k _ =>
      le_add_of_nonneg_left (hS0 k y)) _, ?_⟩
  refine (integral_mono (integrable_frameVolume he' (continuous_finsetSum Finset.univ fun k _ =>
    (hS k).add (hT k))) (h1.add h2) fun y => ?_).trans_eq (integral_add h1 h2)
  have h3 := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hD0 k y
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  linarith [hA0 y]

/-- The flow against the functional at the scale `t`. -/
private theorem exists_abs_boundedFlow_sub_le_of_isSmallNearZeros {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) {K : ℝ} (hK : 0 ≤ K) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ t ≥ C, ∀ s x (hx : IsSmoothField x), IsSmallNearZeros e'.isFrame (fun y => imQ (n y)) K t s
          (fun k y => x.1 y k / 2) x.2 →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T -
            chernSimonsDirac e'.isFrame u (x.1, 0)| ≤
            C * (t ^ 11 * √t * (1 + ∫ y, (|t ^ 12 * √(s y) - ‖x.2 y‖ ^ 2| +
              ∑ k, (|frameCurl e'.isFrame (fun k y => x.1 y k) k y| +
                ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 /
                  (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ)))) ∂frameVolume e'.toFun)) := by
  by_cases hn1 : ∀ y, imQ (n y) * imQ (n y) = -1
  swap
  · refine ⟨0, fun e' _ u _ hu0 hu => absurd (fun y => ?_) hn1⟩
    rw [← hu]
    exact imQ_mul_self_of_dotProduct_self (by
      simpa only [dotProduct, Fin.sum_univ_three, ← sq] using
        direction_sq_add_sq_add_sq e'.isFrame u (hu0 y))
  obtain ⟨C₁, hC₁1, hC₁⟩ := exists_mass_of_isSmallNearZeros e.isFrame (imQCLM.contMDiff.comp hn) hn1
    hK
  obtain ⟨C₂, hC₂⟩ := exists_abs_boundedFlow_add_gaugeDegree_le_mul_log e hn (2 * K + 1)
  obtain ⟨C₃, hC₃⟩ := exists_abs_gaugeDegree_add_le_of_isComparable e hn (2 * K + 1)
  refine ⟨2 * Real.pi ^ 2 * (|C₂| * (1 + (4 * C₁ + 1) * C₁ ^ 4)) + 2 * C₁ ^ 2 * |C₃| + |C₂| + 1, ?_⟩
  intro e' he u hu1 hu0 hu h0 t ht s x hx hs Z₀ Z hZ₀ hZ T hT hTZ
  have hC₁0 : 0 < C₁ := by linarith
  have ht1 : 1 ≤ t := le_trans (le_add_of_nonneg_left (by positivity)) ht
  have ht0 : 0 < t := by linarith
  have ht2 : C₂ ≤ t ^ 4 := by
    have h1 : 0 ≤ 2 * Real.pi ^ 2 * (|C₂| * (1 + (4 * C₁ + 1) * C₁ ^ 4)) + 2 * C₁ ^ 2 * |C₃| := by
      positivity
    exact (le_abs_self C₂).trans (le_trans (by linarith) (le_self_pow₀ ht1 (by norm_num)))
  obtain ⟨h, hh, hhd, μ, f, g, hμ, hμ1, hμ2, hf, hf0, hf1, hg, hg0, hfg, hI₁, hI₂⟩ :=
    hC₁ e'.isFrame he ht1 hs
  have hr : t ^ 4 ≤ C₁ * t ^ 6 :=
    (pow_le_pow_right₀ ht1 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hC₁1)
  have hr' : C₁ * t ^ 6 ≤ (2 * K + 1) * (C₁ * t ^ 6) :=
    le_mul_of_one_le_left (by positivity) (by linarith)
  have hx2 (y : M) : ‖x.2 y‖ ≤ (2 * K + 1) * (C₁ * t ^ 6) := by
    have h1 : √(s y) ≤ K + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [(hs.sq_mem y).2]⟩
    have h2 : t ^ 8 ≤ t ^ 12 := pow_le_pow_right₀ ht1 (by norm_num)
    have h3 : ‖x.2 y‖ ≤ (K + 1) * t ^ 6 := by
      refine le_of_sq_le_sq ((hs.norm_sq_le y).trans ?_) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t ^ 12)
      have h5 := mul_le_mul_of_nonneg_left (add_le_add h4 h2) hK
      have h6 : 0 ≤ t ^ 12 := by positivity
      linarith
    have h4 := le_mul_of_one_le_left (by positivity : 0 ≤ (2 * K + 1) * t ^ 6) hC₁1
    have h5 : 0 ≤ K * t ^ 6 := by positivity
    linarith
  have hcurl (k : Fin 3) (y : M) : |frameCurl e'.isFrame (fun k y => x.1 y k) k y| ≤
      (2 * K + 1) * (C₁ * t ^ 6) ^ 2 := by
    have h1 := hs.abs_frameCurl_le k y
    rw [frameCurl_div_two e'.isFrame hx.1, abs_div, abs_two, div_le_iff₀ two_pos] at h1
    have h2 : t ^ 12 ≤ (C₁ * t ^ 6) ^ 2 := by
      rw [mul_pow, ← pow_mul]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hC₁1)
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 2 * K + 1)
    have h4 : 0 ≤ t ^ 12 := by positivity
    linarith
  have h1 := hC₂ e' (he.mono (by linarith)) u hu1 hu0 hu h0 (t ^ 4) ht2 (C₁ * t ^ 6) hr x hx hx2 h
    hh (fun k y => (hhd k y).trans hr') μ hμ hμ1 hμ2 f hf hf0 (fun k y => (hf1 k y).trans hr') g hg
    hg0 hfg Z₀ Z hZ₀ hZ T hT (hTZ.trans (by linarith))
  have h2 := hC₃ e' (he.mono (by linarith)) u hu0 hu (C₁ * t ^ 6)
    (one_le_mul_of_one_le_of_one_le hC₁1 (one_le_pow₀ ht1)) x.1 hx.1 hcurl h hh
      fun k y => (hhd k y).trans hr'
  have hp (y : M) : 0 < s y + 1 / t ^ 8 :=
    add_pos_of_nonneg_of_pos (hs.sq_mem y).1 (by positivity)
  have hd {σ : M → ℍ[ℝ]} (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) (k : Fin 3) :
      Continuous fun y => ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k
        σ y‖ ^ 2 :=
    (continuous_twistedDeriv e'.isFrame (imQCLM.continuous.comp hn.continuous) hσ
      (a := fun k y => x.1 y k / 2) (hs.contMDiff_form k).continuous).norm.pow 2
  have hD (k : Fin 3) : Continuous fun y => ‖twistedDeriv e'.toFun (fun y => imQ (n y))
      (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 / (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ)) :=
    (hd hx.2 k).div (continuous_const.mul
      ((hs.contMDiff_sq.continuous.add continuous_const).rpow_const fun y => .inl (hp y).ne'))
        fun y => (mul_pos (pow_pos ht0 12) (Real.rpow_pos_of_pos (hp y) _)).ne'
  obtain ⟨h3, h4⟩ := integral_add_sum_le e'.isFrame
    ((continuous_const.mul hs.contMDiff_sq.continuous.sqrt).sub (hx.2.continuous.norm.pow 2)).abs
    (fun k => (continuous_pi_iff.1 (FrameHodge.contMDiff_frameCurl_pi e'.isFrame
      hx.1).continuous k).abs) hD (hd hh.1) (fun y => abs_nonneg _)
    (fun k y => abs_nonneg _) (fun k y => by have := hp y; positivity)
  simp only [← Finset.sum_div] at h3
  have h5 : 0 ≤ ∫ y, (|t ^ 12 * √(s y) - ‖x.2 y‖ ^ 2| +
      ∑ k, (|frameCurl e'.isFrame (fun k y => x.1 y k) k y| +
        ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 /
          (t ^ 12 * (s y + 1 / t ^ 8) ^ (3 / 8 : ℝ)))) ∂frameVolume e'.toFun :=
    integral_nonneg fun y => by
      have := hp y
      positivity
  refine (abs_mul_sub_le (by positivity) hC₁1 ht1 h5
    (integral_nonneg fun y => add_nonneg (hf0 y) (hg0 y)) (integral_nonneg fun y => by positivity)
      h1 h2 (hI₁.trans (mul_le_mul_of_nonneg_left (add_le_add_right h3 1) (by positivity)))
        (h4.trans (add_le_add_right (hI₂.trans (mul_le_mul_of_nonneg_left (add_le_add_right h3 1)
          (by positivity))) _))).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith [abs_nonneg C₂]

/-- Powers of the twelfth power. -/
private theorem rpow_pow_twelve {t : ℝ} (ht : 0 < t) (p q : ℝ) (h : 12 * p = q) :
    (t ^ 12) ^ p = t ^ q := by
  rw [← Real.rpow_natCast t 12, ← Real.rpow_mul ht.le, ← h]
  norm_num

/-- **The flow against the functional** for pairs whose spinors are small near curves. -/
theorem exists_abs_boundedFlow_sub_le_of_zeros {n : M → Fin 3 → ℝ}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (K : ℝ) :
    ∃ C : ℝ, ∀ e' : InstantonFloer.Closed.OrientedFrame o, IsComparable e.isFrame e'.isFrame K →
      ∀ u : (x : M) → TangentSpace (𝓡 3) x,
        ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
          (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) → (∀ x, u x ≠ 0) →
        ∀ hu : direction e'.isFrame u = n, ∀ h0 : IsSmoothField (0 : MonopoleFloer.Field M),
      ∀ s : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ s → (∀ y, 0 ≤ s y ∧ s y ≤ K) →
        (∀ k y, |frameDeriv e'.toFun k s y| ≤ K * √(s y)) →
        (∀ ε > 0, (frameVolume e'.toFun).real {y | √(s y) ≤ ε} ≤ K * ε ^ 2) →
      ∀ r ≥ C, ∀ q (ht : IsTame e'.isFrame u q) x (hx : IsSmoothField x),
        (∀ k y, |frameCurl e'.isFrame (fun k y => x.1 y k) k y| ≤ K * r) →
        (∀ y, ‖x.2 y‖ ^ 2 ≤ K * (r * √(s y) + r ^ (2 / 3 : ℝ))) →
        (∀ k y, ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 ≤
          K * (r ^ 2 * s y + r ^ (4 / 3 : ℝ))) →
        (∀ v, ‖perturbationOperator (he := e'.isFrame) ht.smooth hx v‖ ≤ K * ‖v‖) →
        ∀ Z₀ Z, IsZeroPart sliceSymbol Z₀
            (sliceOperator (he := e'.isFrame) (hu ▸ hn) isSmoothMap_zero h0) →
          IsZeroPart sliceSymbol Z (sliceOperator (he := e'.isFrame) (hu ▸ hn) ht.smooth hx) →
          ∀ T ∈ symmOps _, ‖T - Z‖ ≤ K →
          |2 * Real.pi ^ 2 * boundedFlow (SeibergWitten.jetValue e'.isFrame SpinorPair)
              (diracL e'.isFrame sliceSymbol _ isFrameChange_one) Z₀ T -
            chernSimonsDirac e'.isFrame u (x.1, 0)| ≤
            C * (r ^ (23 / 24 : ℝ) * (1 + ∫ y, (|r * √(s y) - ‖x.2 y‖ ^ 2| +
              ∑ k, (|frameCurl e'.isFrame (fun k y => x.1 y k) k y| +
                ‖twistedDeriv e'.toFun (fun y => imQ (n y)) (fun k y => x.1 y k / 2) k x.2 y‖ ^ 2 /
                  (r * (s y + r ^ (-(2 / 3) : ℝ)) ^ (3 / 8 : ℝ)))) ∂frameVolume e'.toFun)) := by
  obtain ⟨C, hC⟩ := exists_abs_boundedFlow_sub_le_of_isSmallNearZeros e hn
    (by positivity : 0 ≤ 2 * |K|)
  refine ⟨(|C| + 1) ^ 12, ?_⟩
  intro e' he u hu1 hu0 hu h0 s hs hs1 hs2 hs3 r hr q ht x hx hxc hxr hxd hP Z₀ Z hZ₀ hZ T hT hTZ
  have hC1 : 1 ≤ |C| + 1 := le_add_of_nonneg_left (abs_nonneg C)
  obtain ⟨t, htC, rfl⟩ : ∃ t ≥ |C| + 1, t ^ 12 = r := by
    have hr0 : 0 ≤ r := le_trans (by positivity) hr
    have h1 : (r ^ (1 / 12 : ℝ)) ^ 12 = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0]
      norm_num
    exact ⟨_, le_of_pow_le_pow_left₀ (n := 12) (by norm_num) (by positivity)
      (LE.le.trans_eq hr h1.symm), h1⟩
  have ht0 : 0 < t := by linarith
  have h1 : (t ^ 12) ^ (2 / 3 : ℝ) = t ^ 8 := by
    rw [rpow_pow_twelve ht0 _ 8 (by norm_num)]
    norm_cast
  have h2 : (t ^ 12) ^ (4 / 3 : ℝ) = t ^ 16 := by
    rw [rpow_pow_twelve ht0 _ 16 (by norm_num)]
    norm_cast
  have h3 : (t ^ 12) ^ (-(2 / 3) : ℝ) = 1 / t ^ 8 := by
    rw [Real.rpow_neg (by positivity), h1, one_div]
  have h4 : (t ^ 12) ^ (23 / 24 : ℝ) = t ^ 11 * √t := by
    rw [rpow_pow_twelve ht0 _ (11 + 1 / 2) (by norm_num), Real.rpow_add ht0, Real.sqrt_eq_rpow]
    norm_cast
  rw [h1] at hxr
  rw [h2] at hxd
  rw [h3, h4]
  subst hu
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hTZ
  have hK : K ≤ 2 * |K| := by linarith [le_abs_self K, abs_nonneg K]
  have hp (y : M) : 0 < s y + 1 / t ^ 8 := add_pos_of_nonneg_of_pos (hs1 y).1 (by positivity)
  obtain ⟨Z', hZ'⟩ := exists_isZeroPart (P := 0) (C := 0)
    (contMDiff_sliceTerm (he := e'.isFrame) hu1 hu0 hx).continuous (coe_sliceOperator_zero hn hx)
      fun v => by simp
  rw [add_zero] at hZ'
  have h5 := hZ.norm_sub_le hZ' hK0 fun v => by
    rw [sliceOperator_eq_add hn ht.smooth hx, LinearMap.add_apply, add_sub_cancel_left]
    exact hP v
  refine (hC e' (he.mono hK) u hu1 hu0 rfl h0 t (by linarith [le_abs_self C]) s x hx
    { contMDiff_sq := hs
      sq_mem := fun y => ⟨(hs1 y).1, (hs1 y).2.trans hK⟩
      abs_frameDeriv_le := fun k y => (hs2 k y).trans (by gcongr)
      volume_le := fun hε => (hs3 _ hε).trans (by gcongr)
      contMDiff_form := fun k => (contMDiff_pi_space.1 hx.1 k).div_const 2
      abs_frameCurl_le := fun k y => by
        rw [frameCurl_div_two e'.isFrame hx.1, abs_div, abs_two]
        exact (half_le_self (abs_nonneg _)).trans ((hxc k y).trans (by gcongr))
      contMDiff_spinor := hx.2
      norm_sq_le := fun y => (hxr y).trans (by gcongr)
      norm_twistedDeriv_sq_le := fun k y => (hxd k y).trans (by
        rw [← pow_mul]
        have := (hs1 y).1
        gcongr) } Z₀ Z' hZ₀ hZ' T hT ?_).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · have h6 := norm_add_le (T - Z) (Z - Z')
    rw [sub_add_sub_cancel] at h6
    rw [abs_of_nonneg hK0]
    linarith
  · exact (le_abs_self C).trans (le_trans (by linarith) (le_self_pow₀ hC1 (by norm_num)))
  · refine mul_nonneg (by positivity) (add_nonneg zero_le_one (integral_nonneg fun y => ?_))
    have := hp y
    positivity

end SeibergWitten.FlowAsymptotics
