/-
The linearised equations near a line of zeros with the distance from the line as a weight.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseSymbol
import Canon.Lemmas.SeibergWitten.ZeroLine.StaticEstimate

/-!
# The distance from a line of zeros as a weight

The linearised equations near a line of zeros do not bound all pairs as the size of the perturbation
suggests: those that move the zeros of the solutions are nearly in the kernel.  These pairs change
the sign under the half turn about the line.  Multiplied with a coordinate across the line they do
not change, so with the distance from the line as a weight the bound holds.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_norm_sq_mul_le`: the estimate.
-/

open Complex Filter MeasureTheory SeibergWitten.VortexLine Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {p : ℂ × ℂ}
  {V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))}

/-- The derivative of a pair along the second plane and those of its components. -/
private theorem norm_fderiv_inr_sq_le (hV : DifferentiableAt ℝ V p) :
    ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 ≤ ‖fderiv ℝ (fun z => (V (p.1, z)).fst) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun z => (V (p.1, z)).snd) p.2‖ ^ 2 ∧
      ‖fderiv ℝ (fun z => (V (p.1, z)).fst) p.2‖ ^ 2 +
        ‖fderiv ℝ (fun z => (V (p.1, z)).snd) p.2‖ ^ 2 ≤
          2 * ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 := by
  have h1 : HasFDerivAt (fun z => V (p.1, z)) _ p.2 :=
    HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hV.hasFDerivAt (hasFDerivAt_prodMk_right p.1 p.2)
  have h2 : HasFDerivAt (fun z => (V (p.1, z)).fst) _ p.2 :=
    (WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp p.2 h1
  have h3 : HasFDerivAt (fun z => (V (p.1, z)).snd) _ p.2 :=
    (WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).hasFDerivAt.comp p.2 h1
  rw [h2.fderiv, h3.fderiv]
  refine ⟨(Real.le_sqrt (norm_nonneg _) (by positivity)).1 (ContinuousLinearMap.opNorm_le_bound _
    (Real.sqrt_nonneg _) fun v => ?_), ?_⟩
  · rw [← Real.sqrt_sq (norm_nonneg (ContinuousLinearMap.comp _ _ v)),
      WithLp.prod_norm_sq_eq_of_L2, ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity),
      add_mul, ← mul_pow, ← mul_pow]
    gcongr
    · exact ((WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).comp
        ((fderiv ℝ V p).comp (.inr ℝ ℂ ℂ))).le_opNorm v
    · exact ((WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))).comp
        ((fderiv ℝ V p).comp (.inr ℝ ℂ ℂ))).le_opNorm v
  · rw [two_mul]
    gcongr <;> refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    · exact (WithLp.norm_fst_le _ _).trans (ContinuousLinearMap.le_opNorm _ v)
    · exact (WithLp.norm_snd_le _ _).trans (ContinuousLinearMap.le_opNorm _ v)

/-- The estimate for an odd and an even component. -/
private theorem exists_integral_odd_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → (ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) →
      ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → (∀ b z, x b (-z) = -x b z) →
        (∀ b z, y b (-z) = y b z) →
          ∫ b, ∫ z, (‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2 +
            fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2)) ≤
              C * ∫ b, ∫ z, ‖baseHessian κ m g x y b z‖ ^ 2 := by
  obtain ⟨C, hC, h1⟩ := exists_integral_weight_le hκ
  obtain ⟨ε, hε, h2⟩ := exists_integral_hessian_le hκ
  refine ⟨ε, C * 2, hε, by positivity,
    fun {m c g} hm hc hcm hg hgs x y hx hy hxc hyc hxo hye => ?_⟩
  have h3 := h2 hm hc hcm hg x y hx hy hxc hyc
  have h4 (b z : ℂ) : ‖baseHessian κ m g x y b z‖ ^ 2 = _ := WithLp.prod_norm_sq_eq_of_L2 _
  have hN := integrable_norm_sq (μ := volume) (contDiff_hessian_family (κ := κ) (m := m) hgs hx
    hy).continuous (hasCompactSupport_hessian_family g hxc hyc)
  simp only [h4]
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hC.le)
  rw [show ∫ p : ℂ × ℂ, ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 = _ from integral_prod _ hN,
    ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun b => integral_nonneg fun z => ?_)
    (hN.integral_prod_left.const_mul C) (.of_forall fun b => ?_)
  · exact add_nonneg (by positivity) (mul_nonneg (by unfold fieldSize; positivity) (by positivity))
  · exact h1 hm (hg b) (x b) (y b) (contDiff_slice hx b) (contDiff_slice hy b)
      (hasCompactSupport_slice hxc b) (hasCompactSupport_slice hyc b) (hxo b) (hye b)

section Integrable

variable {F : Type*} [NormedAddCommGroup F] {u : ℂ × ℂ → F}

/-- The square of a function with compact support is integrable, with a weight. -/
private theorem integrable_mul (hu : Continuous u) (huc : HasCompactSupport u) {w : ℂ × ℂ → ℝ}
    (hw : Continuous w) : Integrable fun p => w p * ‖u p‖ ^ 2 :=
  (hw.mul (hu.norm.pow 2)).integrable_of_hasCompactSupport
    (huc.mono fun p hp hp' => hp (by simp [show u p = 0 from hp']))

variable [NormedSpace ℝ F] (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u)
include hu huc

/-- The terms of the estimate are integrable. -/
private theorem integrable_parts (hc : Continuous c) {w : ℂ × ℂ → ℝ} (hw : Continuous w) :
    (Integrable fun p => w p * (fieldSize (c p.1) m p.2 * ‖u p‖ ^ 2)) ∧
      Integrable fun p => w p * ‖(fderiv ℝ u p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 := by
  refine ⟨?_, integrable_mul ((hu.continuous_fderiv (by simp)).clm_comp continuous_const)
    ((huc.fderiv ℝ).comp_left (g := fun L : ℂ × ℂ →L[ℝ] F => L.comp (.inr ℝ ℂ ℂ)) (by simp)) hw⟩
  simp only [← mul_assoc]
  exact integrable_mul hu.continuous huc
    (hw.mul (continuous_fieldSize.comp ((hc.comp continuous_fst).prodMk continuous_snd)))

end Integrable

/-- The derivative along the second plane. -/
private theorem fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : ℂ × ℂ → F}
    (hu : DifferentiableAt ℝ u p) :
    fderiv ℝ (fun z => u (p.1, z)) p.2 = (fderiv ℝ u p).comp (.inr ℝ ℂ ℂ) :=
  (HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 hu.hasFDerivAt
    (hasFDerivAt_prodMk_right p.1 p.2)).fderiv

/-- The estimate for pairs which do not change under the half turn. -/
private theorem exists_integral_equivariant_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → (ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) →
      ∀ V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
        ContDiff ℝ ∞ V → HasCompactSupport V → (∀ b z, V (b, -z) = halfTurn (V (b, z))) →
          ∫ p, (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2 + ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ≤
            C * ∫ p, ‖pairHessian κ m g V p‖ ^ 2 := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_odd_le hκ
  refine ⟨ε, C, hε, hC, fun {m c g} hm hc hcm hg hgs V hV hVc hVt => ?_⟩
  obtain ⟨hx, hy⟩ := contDiff_parts hV
  have hxc : HasCompactSupport fun p : ℂ × ℂ => (V (p.1, p.2)).fst :=
    hVc.comp_left (g := WithLp.fstL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))
      (map_zero _)
  have hyc : HasCompactSupport fun p : ℂ × ℂ => (V (p.1, p.2)).snd :=
    hVc.comp_left (g := WithLp.sndL 2 ℝ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2)))
      (map_zero _)
  have h1 := h hm hc hcm hg hgs (fun b z => (V (b, z)).fst) (fun b z => (V (b, z)).snd) hx hy hxc
    hyc (fun b z => congrArg (·.fst) (hVt b z)) fun b z => congrArg (·.snd) (hVt b z)
  have h2 : ∫ p, ‖pairHessian κ m g V p‖ ^ 2 = _ := integral_prod _ (integrable_norm_sq
    (contDiff_pairHessian hgs hV).continuous (hasCompactSupport_pairHessian g hVc))
  rw [h2]
  refine le_trans ?_ h1
  have h3 : Integrable fun p : ℂ × ℂ => ‖fderiv ℝ (fun z => (V (p.1, z)).fst) p.2‖ ^ 2 +
      ‖fderiv ℝ (fun z => (V (p.1, z)).snd) p.2‖ ^ 2 +
        fieldSize (c p.1) m p.2 * (‖(V (p.1, p.2)).fst‖ ^ 2 + ‖(V (p.1, p.2)).snd‖ ^ 2) := by
    have h4 (p : ℂ × ℂ) := fderiv_slice (hx.differentiable (by simp) p)
    have h5 (p : ℂ × ℂ) := fderiv_slice (hy.differentiable (by simp) p)
    obtain ⟨h6, h7⟩ := integrable_parts (m := m) hx hxc hc.continuous (continuous_const (y := 1))
    obtain ⟨h8, h9⟩ := integrable_parts (m := m) hy hyc hc.continuous (continuous_const (y := 1))
    simp only [one_mul] at h6 h7 h8 h9
    simp only [mul_add]
    simp only [h4, h5]
    exact (h7.fun_add h9).fun_add (h6.fun_add h8)
  refine (integral_mono_of_nonneg (.of_forall fun p => ?_) h3 (.of_forall fun p => ?_)).trans_eq
    (integral_prod _ h3)
  · exact add_nonneg (mul_nonneg (by unfold fieldSize; positivity) (by positivity)) (by positivity)
  · have h4 := (norm_fderiv_inr_sq_le (hV.differentiable (by simp) p)).1
    have h5 := WithLp.prod_norm_sq_eq_of_L2 (V p)
    dsimp only
    rw [h5, add_comm]
    exact add_le_add_left h4 _

/-- Integrals do not change under the half turn. -/
private theorem integral_comp_turn {f : ℂ × ℂ → ℝ} (hf : Integrable f) :
    (Integrable fun p : ℂ × ℂ => f (p.1, -p.2)) ∧ ∫ p : ℂ × ℂ, f (p.1, -p.2) = ∫ p, f p := by
  have h1 : MeasurePreserving (Prod.map id Neg.neg) (volume : Measure (ℂ × ℂ)) volume :=
    (MeasurePreserving.id volume).prod (Measure.measurePreserving_neg volume)
  have h2 := ((MeasurableEquiv.refl ℂ).prodCongr (.neg ℂ)).measurableEmbedding
  exact ⟨(h1.integrable_comp_emb h2).2 hf, h1.integral_comp h2 f⟩

/-- The pair `φ V` plus its image under the half turn. -/
private def turned (φ : ℂ → ℝ)
    (V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))) (p : ℂ × ℂ) :
    WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
  φ p.2 • V p + halfTurn (φ (-p.2) • V (p.1, -p.2))

section Turned

variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1) (hV : ContDiff ℝ ∞ V)
include hφ hV

private theorem contDiff_smul_snd : ContDiff ℝ ∞ fun p : ℂ × ℂ => φ p.2 • V p :=
  (hφ.comp contDiff_snd).smul hV

private theorem contDiff_turned : ContDiff ℝ ∞ (turned φ V) :=
  (contDiff_smul_snd hφ hV).add (halfTurn.contDiff.comp
    ((contDiff_smul_snd hφ hV).comp (contDiff_fst.prodMk contDiff_snd.neg)))

include hφ1 in
/-- The linearised equations for `turned φ V`. -/
private theorem norm_pairHessian_turned_sq_le (hg : ∀ b z, g b (-z) = g b z) (p : ℂ × ℂ) :
    ‖pairHessian κ m g (turned φ V) p‖ ^ 2 ≤
      4 * (φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + 16 * ‖V p‖ ^ 2) +
        4 * (φ (-p.2) ^ 2 * ‖pairHessian κ m g V (p.1, -p.2)‖ ^ 2 + 16 * ‖V (p.1, -p.2)‖ ^ 2) := by
  have hU := (contDiff_smul_snd hφ hV).differentiable (by simp)
  have h1 (p : ℂ × ℂ) : ‖pairHessian κ m g (fun p => φ p.2 • V p) p‖ ^ 2 ≤
      2 * (φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + 16 * ‖V p‖ ^ 2) := by
    have h2 : HasFDerivAt (fun p : ℂ × ℂ => φ p.2) _ p :=
      (hφ.differentiable (by simp) p.2).hasFDerivAt.comp p hasFDerivAt_snd
    have h3 := norm_pairHessian_smul_sub_le (κ := κ) (m := m) g h2.differentiableAt
      (hV.differentiable (by simp) p)
    have h4 : ‖fderiv ℝ (fun p : ℂ × ℂ => φ p.2) p‖ ≤ 1 := by
      rw [h2.fderiv]
      exact ((fderiv ℝ φ p.2).opNorm_comp_le _).trans (mul_le_one₀ (hφ1 _) (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ ℂ ℂ))
    have h5 := norm_le_norm_add_norm_sub' (pairHessian κ m g (fun p => φ p.2 • V p) p)
      (φ p.2 • pairHessian κ m g V p)
    rw [norm_smul] at h5
    have h6 : ‖pairHessian κ m g (fun p => φ p.2 • V p) p‖ ≤
        ‖φ p.2‖ * ‖pairHessian κ m g V p‖ + 4 * ‖V p‖ := by
      nlinarith [norm_nonneg (V p)]
    have h7 := pow_le_pow_left₀ (norm_nonneg _) h6 2
    have h8 : ‖φ p.2‖ ^ 2 = φ p.2 ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (‖φ p.2‖ * ‖pairHessian κ m g V p‖ - 4 * ‖V p‖)]
  have h2 : pairHessian κ m g (turned φ V) p = pairHessian κ m g (fun p => φ p.2 • V p) p +
      halfTurn (pairHessian κ m g (fun p => φ p.2 • V p) (p.1, -p.2)) := by
    rw [← pairHessian_halfTurn hg (hU _)]
    exact pairHessian_add g (hU p) ((halfTurn.differentiable.comp
      (hU.comp (differentiable_fst.prodMk differentiable_snd.neg))) p)
  have h3 := norm_add_le (pairHessian κ m g (fun p => φ p.2 • V p) p)
    (halfTurn (pairHessian κ m g (fun p => φ p.2 • V p) (p.1, -p.2)))
  rw [← h2, norm_halfTurn] at h3
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have h5 := h1 p
  have h6 := h1 (p.1, -p.2)
  dsimp only at h6
  linarith [sq_nonneg (‖pairHessian κ m g (fun p => φ p.2 • V p) p‖ -
    ‖pairHessian κ m g (fun p => φ p.2 • V p) (p.1, -p.2)‖)]

end Turned

/-- The weighted estimate for `turned φ V`. -/
private theorem exists_integral_turned_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → (ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) →
      ∀ V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
        ContDiff ℝ ∞ V → HasCompactSupport V →
        ∀ φ : ℂ → ℝ, ContDiff ℝ ∞ φ → (∀ z, ‖fderiv ℝ φ z‖ ≤ 1) →
          (Integrable fun p => fieldSize (c p.1) m p.2 * ‖turned φ V p‖ ^ 2 +
            ‖(fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ∧
          (Integrable fun p => φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2) ∧
          ∫ p, (fieldSize (c p.1) m p.2 * ‖turned φ V p‖ ^ 2 +
            ‖(fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ≤
              C * ∫ p, (φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + ‖V p‖ ^ 2) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_equivariant_le hκ
  refine ⟨ε, C * 128, hε, by positivity,
    fun {m c g} hm hc hcm hg hgs V hV hVc φ hφ hφ1 => ?_⟩
  have hU : HasCompactSupport fun p : ℂ × ℂ => φ p.2 • V p :=
    hVc.mono fun p hp hp' => hp (by simp [show V p = 0 from hp'])
  have hPc : HasCompactSupport (turned φ V) :=
    hU.add ((hU.comp_homeomorph ((Homeomorph.refl ℂ).prodCongr (.neg ℂ))).comp_left (map_zero _))
  have hP := contDiff_turned hφ hV
  have hi1 : Integrable fun p => φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 :=
    integrable_mul (contDiff_pairHessian hgs hV).continuous (hasCompactSupport_pairHessian g hVc)
      ((hφ.continuous.comp continuous_snd).pow 2)
  have hi2 := integrable_norm_sq (μ := volume) hV.continuous hVc
  have hi3 := integrable_parts (m := m) hP hPc hc.continuous (continuous_const (y := 1))
  simp only [one_mul] at hi3
  refine ⟨hi3.1.fun_add hi3.2, hi1, ?_⟩
  refine (h hm hc hcm hg hgs _ hP hPc fun b z => ?_).trans ?_
  · simp only [turned, neg_neg, map_add, halfTurn_halfTurn]
    exact add_comm _ _
  · have hi3 := (hi1.fun_add (hi2.const_mul 16)).const_mul 4
    obtain ⟨hi4, h4⟩ := integral_comp_turn hi3
    have h5 := integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) (hi3.fun_add hi4)
      (.of_forall (norm_pairHessian_turned_sq_le (κ := κ) (m := m) hφ hφ1 hV fun b z =>
        (hg b).eq_of_norm_eq hκ hm (norm_neg z)))
    rw [integral_add hi3 hi4, h4, integral_const_mul, integral_add hi1 (hi2.const_mul 16),
      integral_const_mul] at h5
    rw [integral_add hi1 hi2, mul_assoc]
    have h6 : 0 ≤ ∫ p, φ p.2 ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 :=
      integral_nonneg fun p => by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hC.le

/-- The function `√(‖z‖ ^ 2 + a ^ 2)`. -/
private theorem exists_weight {a : ℝ} (ha : a ≠ 0) : ∃ w : ℂ → ℝ, ContDiff ℝ ∞ w ∧
    (∀ z, ‖fderiv ℝ w z‖ ≤ 1) ∧ (∀ z, w (-z) = w z) ∧ ∀ z, w z ^ 2 = ‖z‖ ^ 2 + a ^ 2 := by
  have h1 (z : ℂ) : ‖WithLp.toLp 2 (z, a)‖ ^ 2 = ‖z‖ ^ 2 + a ^ 2 := by
    simp [WithLp.prod_norm_sq_eq_of_L2]
  refine ⟨fun z => ‖WithLp.toLp 2 (z, a)‖, ContDiff.norm ℝ
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℝ).symm.contDiff.comp
      (contDiff_id.prodMk contDiff_const)) fun z h => ha ?_, fun z => ?_, fun z => ?_, h1⟩
  · simpa using congrArg (·.snd) h
  · refine (norm_fderiv_le_of_lipschitz ℝ (C := 1) (LipschitzWith.of_dist_le_mul fun z w => ?_))
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, Real.norm_eq_abs]
    refine (abs_norm_sub_norm_le _ _).trans_eq ?_
    rw [← WithLp.toLp_sub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h1, h1, norm_neg]

/-- A vector with the weight `‖z‖` from sums with even and odd weights. -/
private theorem two_mul_norm_sq_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {z : ℂ}
    {w : ℝ} (hw : ‖z‖ ^ 2 ≤ w ^ 2) (a b : F) : 2 * (‖z‖ ^ 2 * ‖a‖ ^ 2) ≤
      ‖w • a + w • b‖ ^ 2 + ‖z.re • a + (-z.re) • b‖ ^ 2 + ‖z.im • a + (-z.im) • b‖ ^ 2 := by
  have h1 : 2 * ‖a‖ ≤ ‖a + b‖ + ‖a - b‖ := by
    have h2 := norm_add_le (a + b) (a - b)
    rwa [add_add_sub_cancel, ← two_smul ℝ a, norm_smul, Real.norm_two] at h2
  have h2 : 2 * ‖a‖ ^ 2 ≤ ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖a + b‖ - ‖a - b‖), norm_nonneg a]
  have h3 (t : ℝ) : ‖t • a + (-t) • b‖ ^ 2 = t ^ 2 * ‖a - b‖ ^ 2 := by
    rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h3, h3, ← smul_add, norm_smul, mul_pow ‖w‖, Real.norm_eq_abs, sq_abs, add_assoc, ← add_mul]
  have h4 : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply]
    ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z‖)
  have h6 := mul_le_mul_of_nonneg_right hw (sq_nonneg ‖a + b‖)
  linarith

section Turned

variable {φ : ℂ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφ1 : ∀ z, ‖fderiv ℝ φ z‖ ≤ 1) (hV : ContDiff ℝ ∞ V)
include hφ hφ1 hV

/-- The derivative of `turned φ V` along the second plane. -/
private theorem norm_fderiv_turned_sq_le (p : ℂ × ℂ) :
    ‖φ p.2 • (fderiv ℝ V p).comp (.inr ℝ ℂ ℂ) +
        φ (-p.2) • -(halfTurn.comp ((fderiv ℝ V (p.1, -p.2)).comp (.inr ℝ ℂ ℂ)))‖ ^ 2 ≤
      2 * ‖(fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ)‖ ^ 2 +
        4 * (‖V p‖ ^ 2 + ‖V (p.1, -p.2)‖ ^ 2) := by
  have h1 (z : ℂ) : HasFDerivAt (fun z => φ z • V (p.1, z)) _ z :=
    (hφ.differentiable (by simp) z).hasFDerivAt.fun_smul (HasFDerivAt.comp (f := fun z => (p.1, z))
      z (hV.differentiable (by simp) (p.1, z)).hasFDerivAt (hasFDerivAt_prodMk_right p.1 z))
  have h2 : HasFDerivAt (fun z => turned φ V (p.1, z)) _ p.2 :=
    (h1 p.2).add (halfTurn.hasFDerivAt.comp p.2 ((h1 (-p.2)).comp p.2 (hasFDerivAt_id p.2).fun_neg))
  have h3 := h2.fderiv.symm.trans
    (fderiv_slice ((contDiff_turned hφ hV).differentiable (by simp) p))
  have h4 (z : ℂ) : ‖(fderiv ℝ φ z).smulRight (V (p.1, z))‖ ≤ ‖V (p.1, z)‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 z)
  have h5 : ‖halfTurn.comp ((fderiv ℝ φ (-p.2)).smulRight (V (p.1, -p.2)))‖ ≤ ‖V (p.1, -p.2)‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => by
      rw [ContinuousLinearMap.comp_apply, norm_halfTurn]
      exact ContinuousLinearMap.le_of_opNorm_le _ (h4 _) v
  have h6 : φ p.2 • (fderiv ℝ V p).comp (.inr ℝ ℂ ℂ) +
      φ (-p.2) • -(halfTurn.comp ((fderiv ℝ V (p.1, -p.2)).comp (.inr ℝ ℂ ℂ))) =
        (fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ) - (fderiv ℝ φ p.2).smulRight (V p) +
          halfTurn.comp ((fderiv ℝ φ (-p.2)).smulRight (V (p.1, -p.2))) := by
    rw [← h3]
    ext v
    simp
    abel
  rw [h6]
  have h7 := norm_add_le_of_le (norm_sub_le_of_le (le_refl
    ‖(fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ)‖) (h4 p.2)) h5
  refine (pow_le_pow_left₀ (norm_nonneg _) h7 2).trans ?_
  linarith [sq_nonneg (‖(fderiv ℝ (turned φ V) p).comp (.inr ℝ ℂ ℂ)‖ - ‖V (p.1, p.2)‖ -
    ‖V (p.1, -p.2)‖), sq_nonneg (‖V (p.1, p.2)‖ - ‖V (p.1, -p.2)‖)]

end Turned

/-- The weighted estimate for a pair, from those for the pairs `turned φ V`. -/
private theorem exists_integral_pair_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ {m : ℂ}
    {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c → (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) →
    (∀ b, IsPotential κ (c b) m (g b)) → (ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) →
      ∀ V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)),
        ContDiff ℝ ∞ V → HasCompactSupport V →
          ∫ p, ‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2 +
            ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ≤
              C * ∫ p, (‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + ‖V p‖ ^ 2) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_turned_le hκ
  refine ⟨ε, 3 * C + 12, hε, by positivity, fun {m c g} hm hc hcm hg hgs V hV hVc => ?_⟩
  have hi {φ : ℂ → ℝ} := fun hφ hφ1 => h hm hc hcm hg hgs V hV hVc φ hφ hφ1
  have hre : (ContDiff ℝ ∞ re) ∧ ∀ z, ‖fderiv ℝ re z‖ ≤ 1 := ⟨reCLM.contDiff, fun z => by
    rw [show fderiv ℝ re z = reCLM from reCLM.fderiv, reCLM_norm]⟩
  have him : (ContDiff ℝ ∞ im) ∧ ∀ z, ‖fderiv ℝ im z‖ ≤ 1 := ⟨imCLM.contDiff, fun z => by
    rw [show fderiv ℝ im z = imCLM from imCLM.fderiv, imCLM_norm]⟩
  obtain ⟨hr1, hr2, hr3⟩ := hi hre.1 hre.2
  obtain ⟨hm1, hm2, hm3⟩ := hi him.1 him.2
  have hi2 := integrable_norm_sq (μ := volume) hV.continuous hVc
  obtain ⟨hi3, h3⟩ := integral_comp_turn hi2
  have hT := integrable_norm_sq (μ := volume) (contDiff_pairHessian (κ := κ) (m := m) hgs
    hV).continuous (hasCompactSupport_pairHessian g hVc)
  -- the estimate with `√(‖z‖ ^ 2 + a ^ 2)` for `a ≠ 0`
  have key (a : ℝ) (ha : a ≠ 0) : ∫ p, ‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2 +
      ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) ≤ (3 * C + 12) *
        (∫ p, (‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + ‖V p‖ ^ 2)) +
          C * a ^ 2 * ∫ p, ‖pairHessian κ m g V p‖ ^ 2 := by
    obtain ⟨w, hw, hw1, hwe, hwa⟩ := exists_weight ha
    obtain ⟨hw1', hw2, hw3⟩ := hi hw hw1
    have h4 := ((hw1'.fun_add hr1).fun_add hm1).fun_add ((hi2.fun_add hi3).const_mul 6)
    refine (integral_mono_of_nonneg (.of_forall fun p => ?_) h4 (.of_forall fun p => ?_)).trans ?_
    · exact mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by unfold fieldSize; positivity)
        (by positivity)) (by positivity))
    · have h5 : ‖p.2‖ ^ 2 ≤ w p.2 ^ 2 := by
        rw [hwa]
        exact le_add_of_nonneg_right (sq_nonneg a)
      have h6 := two_mul_norm_sq_le h5 (V p) (halfTurn (V (p.1, -p.2)))
      have h7 := two_mul_norm_sq_le h5 ((fderiv ℝ V p).comp (.inr ℝ ℂ ℂ))
        (-(halfTurn.comp ((fderiv ℝ V (p.1, -p.2)).comp (.inr ℝ ℂ ℂ))))
      have h8 := norm_fderiv_turned_sq_le hw hw1 hV p
      have h9 := norm_fderiv_turned_sq_le hre.1 hre.2 hV p
      have h10 := norm_fderiv_turned_sq_le him.1 him.2 hV p
      rw [hwe] at h8
      rw [neg_re] at h9
      rw [neg_im] at h10
      have h11 : 0 ≤ fieldSize (c p.1) m p.2 := by unfold fieldSize; positivity
      have h12 (φ : ℂ → ℝ) : turned φ V p =
          φ p.2 • V p + φ (-p.2) • halfTurn (V (p.1, -p.2)) := by rw [turned, map_smul]
      dsimp only
      rw [h12 w, h12 re, h12 im, hwe, neg_re, neg_im]
      have h13 := mul_le_mul_of_nonneg_left h6 h11
      have h14 := mul_nonneg h11 (mul_nonneg (sq_nonneg ‖p.2‖) (sq_nonneg ‖V p‖))
      linarith
    · have h5 (p : ℂ × ℂ) : p.2.re ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 +
          p.2.im ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 = ‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 := by
        rw [← add_mul, ← normSq_eq_norm_sq, normSq_apply]
        ring
      have hz := hr2.fun_add hm2
      have h6 := integral_add hr2 hm2
      simp only [h5] at hz h6
      simp only [hwa, add_mul] at hw3
      rw [integral_add (hz.fun_add (hT.const_mul _)) hi2, integral_add hz (hT.const_mul _),
        integral_const_mul] at hw3
      rw [integral_add hr2 hi2] at hr3
      rw [integral_add hm2 hi2] at hm3
      rw [integral_add ((hw1'.fun_add hr1).fun_add hm1) ((hi2.fun_add hi3).const_mul 6),
        integral_add (hw1'.fun_add hr1) hm1, integral_add hw1' hr1, integral_const_mul,
        integral_add hi2 hi3, h3, integral_add hz hi2]
      have h7 : 0 ≤ ∫ p : ℂ × ℂ, ‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 :=
        integral_nonneg fun p => by positivity
      have h8 := congrArg (C * ·) h6
      simp only [mul_add] at h8
      linarith [mul_nonneg hC.le h7]
  have h4 : Tendsto (fun a : ℝ => (3 * C + 12) *
      (∫ p, (‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + ‖V p‖ ^ 2)) +
        C * a ^ 2 * ∫ p, ‖pairHessian κ m g V p‖ ^ 2) (𝓝[≠] 0) (𝓝 _) :=
    ((by fun_prop : Continuous fun a : ℝ => _ + C * a ^ 2 * _).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have h5 := ge_of_tendsto h4 (eventually_mem_nhdsWithin.mono key)
  simpa using h5

/-- **The distance from a line of zeros as a weight**: the size of the perturbation and the
derivatives are bounded by the linearised equations. -/
theorem exists_integral_norm_sq_mul_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Continuous (fun p : ℂ × ℂ => S p.1 p.2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * √(fieldSize (c b) m z) * (‖x b z‖ + ‖y b z‖)) →
        ∫ b, ∫ z, ‖z‖ ^ 2 * (fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
            ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2) ≤
          C * ∫ b, ∫ z, (‖z‖ ^ 2 * ‖S b z‖ ^ 2 + ‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) := by
  obtain ⟨ε, C, hε, hC, h⟩ := exists_integral_pair_le hκ
  refine ⟨min ε (1 / (8 * (C + 1))), 8 * C, lt_min hε (by positivity), by positivity,
    fun {m c g} hm hc hcm hg x y S hx hy hxc hyc hS hSd => ?_⟩
  set δ := min ε (1 / (8 * (C + 1)))
  have hδ0 : 0 ≤ δ := le_min hε.le (by positivity)
  have hδ : 4 * C * δ ^ 2 ≤ 1 / 2 := by
    have h1 : 1 / (8 * (C + 1)) * (8 * (C + 1)) = 1 := one_div_mul_cancel (by positivity)
    have h2 : δ ≤ 1 / (8 * (C + 1)) := min_le_right _ _
    have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 8 * (C + 1) by positivity)
    nlinarith [mul_nonneg hC.le hδ0]
  have hgs := contDiff_potential hκ hm hc hg
  set V : ℂ × ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2)) :=
    fun p => WithLp.toLp 2 (x p.1 p.2, y p.1 p.2) with hVd
  have hV : ContDiff ℝ ∞ V := (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace ℂ (Fin 2))).symm.contDiff.comp (hx.prodMk hy)
  have hVn (p : ℂ × ℂ) : ‖V p‖ ^ 2 = ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 _
  have hVc : HasCompactSupport V := by
    refine .of_support_subset_isCompact (hxc.isCompact.union hyc.isCompact) fun p hp =>
      by_contra fun h => hp ?_
    obtain ⟨h1, h2⟩ := not_or.1 h
    simp [hVd, image_eq_zero_of_notMem_tsupport h1, image_eq_zero_of_notMem_tsupport h2]
  have hSc : HasCompactSupport fun p : ℂ × ℂ => S p.1 p.2 := by
    refine .of_support_subset_isCompact hVc fun p hp => by_contra fun h => hp ?_
    have h0 := image_eq_zero_of_notMem_tsupport h
    have h1 : x p.1 p.2 = 0 := congrArg (·.fst) h0
    have h2 : y p.1 p.2 = 0 := congrArg (·.snd) h0
    have h3 := hSd p.1 p.2
    rw [show baseHessian κ m g x y p.1 p.2 = 0 from pairHessian_eq_zero (V := V) g h, h1, h2,
      sub_zero, norm_zero, add_zero, mul_zero] at h3
    exact norm_le_zero_iff.1 h3
  have hz : Continuous fun p : ℂ × ℂ => ‖p.2‖ ^ 2 := continuous_snd.norm.pow 2
  obtain ⟨hi1, hi2⟩ := integrable_parts (m := m) hV hVc hc.continuous hz
  have hF := hi1.fun_add hi2
  have hi3 := integrable_mul hS hSc hz
  have hi4 := integrable_norm_sq (μ := volume) hV.continuous hVc
  have hL (p : ℂ × ℂ) : 0 ≤ fieldSize (c p.1) m p.2 := by unfold fieldSize; positivity
  have h1 := h hm hc (fun b => (hcm b).trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (norm_nonneg m))) hg hgs V hV hVc
  simp only [mul_add] at h1
  -- the equations differ little from `S`
  have h2 (p : ℂ × ℂ) : ‖p.2‖ ^ 2 * ‖pairHessian κ m g V p‖ ^ 2 + ‖V p‖ ^ 2 ≤
      2 * (‖p.2‖ ^ 2 * ‖S p.1 p.2‖ ^ 2) + ‖V p‖ ^ 2 + 4 * δ ^ 2 *
        (‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2) +
          ‖p.2‖ ^ 2 * ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) := by
    have h3 : ‖pairHessian κ m g V p‖ ≤ ‖S p.1 p.2‖ +
        δ * √(fieldSize (c p.1) m p.2) * (‖x p.1 p.2‖ + ‖y p.1 p.2‖) := by
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right (hSd p.1 p.2) _)
    have h4 : (δ * √(fieldSize (c p.1) m p.2) * (‖x p.1 p.2‖ + ‖y p.1 p.2‖)) ^ 2 ≤
        2 * δ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hL p), hVn, mul_assoc, mul_comm 2, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg δ)
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (add_sq_le) (hL p)
    have h5 : ‖pairHessian κ m g V p‖ ^ 2 ≤
        2 * ‖S p.1 p.2‖ ^ 2 + 4 * δ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2) := by
      refine (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans (add_sq_le.trans ?_)
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (sq_nonneg ‖p.2‖)
    have h7 : 0 ≤ δ ^ 2 * (‖p.2‖ ^ 2 * ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) := by positivity
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (.of_forall fun p => by positivity) (((hi3.const_mul 2).fun_add hi4).fun_add
      (hF.const_mul (4 * δ ^ 2))) (.of_forall h2)) hC.le)
  rw [integral_add ((hi3.const_mul 2).fun_add hi4) (hF.const_mul _), integral_add
    (hi3.const_mul 2) hi4, integral_const_mul, integral_const_mul] at h3
  have h4 : 0 ≤ ∫ p : ℂ × ℂ, (‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2) +
      ‖p.2‖ ^ 2 * ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2) := integral_nonneg fun p =>
    add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (hL p) (sq_nonneg _))) (by positivity)
  have h5 := mul_le_mul_of_nonneg_right hδ h4
  have h6 := (integral_add hi3 hi4).symm.trans (integral_prod _ (hi3.fun_add hi4))
  simp only [fun b z => hVn (b, z), ← add_assoc] at h6
  rw [← h6]
  have h7 (b z : ℂ) : 0 ≤ ‖z‖ ^ 2 * (fieldSize (c b) m z * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
      ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2) := mul_nonneg (sq_nonneg _) (add_nonneg
    (add_nonneg (mul_nonneg (hL (b, z)) (by positivity)) (sq_nonneg _)) (sq_nonneg _))
  refine le_trans (b := 2 * ∫ p : ℂ × ℂ, (‖p.2‖ ^ 2 * (fieldSize (c p.1) m p.2 * ‖V p‖ ^ 2) +
    ‖p.2‖ ^ 2 * ‖(fderiv ℝ V p).comp (.inr ℝ ℂ ℂ)‖ ^ 2)) ?_ ?_
  · rw [← integral_const_mul]
    refine (integral_mono_of_nonneg (.of_forall fun b => integral_nonneg (h7 b))
      (hF.const_mul 2).integral_prod_left ?_).trans_eq (integral_prod _ (hF.const_mul 2)).symm
    filter_upwards [(hF.const_mul 2).prod_right_ae] with b hb
    refine integral_mono_of_nonneg (.of_forall (h7 b)) hb (.of_forall fun z => ?_)
    have h8 : ‖fderiv ℝ (x b) z‖ ^ 2 + ‖fderiv ℝ (y b) z‖ ^ 2 ≤ _ :=
      (norm_fderiv_inr_sq_le (hV.differentiable (by simp) (b, z))).2
    have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg ‖z‖)
    have h10 := mul_nonneg (sq_nonneg ‖z‖) (mul_nonneg (hL (b, z)) (sq_nonneg ‖V (b, z)‖))
    dsimp only at h10 ⊢
    rw [hVn] at h10 ⊢
    linarith
  · have h8 : 0 ≤ C * ∫ p, ‖V p‖ ^ 2 :=
      mul_nonneg hC.le (integral_nonneg fun p => sq_nonneg _)
    simp only [← hVn]
    linarith

end SeibergWitten.ZeroLine
