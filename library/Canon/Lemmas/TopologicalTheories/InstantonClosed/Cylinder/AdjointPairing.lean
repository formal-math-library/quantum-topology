/-
The Green operator of an end and time reversal.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightedFredholm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The transpose of the Green operator of an end

For an end `v' + A v + B₀ v = f` with an eigenbasis, the adjoint equation `-u' + A u + B₀ u = h`
is the equation in reversed time, so the transpose of the Green operator `G` for the pairing
`∫ ⟪f t, h t⟫` of a decaying and a bounded path is `G` between two reversals of time.

## Main definitions

* `FarTopology.InstantonClosed.Cylinder.reverseTime`: reversal of time on bounded paths.
* `FarTopology.InstantonClosed.Cylinder.IsDecayingPath κ g`: decay as `exp (-κ |t|)`.

## Main results

* `FarTopology.InstantonClosed.Cylinder.IsEndGap.isDecayingPath`: Green operators keep decay.
* `FarTopology.InstantonClosed.Cylinder.IsSolution.integral_inner`: integration by parts.
* `FarTopology.InstantonClosed.Cylinder.integral_inner_green`: the transpose.
-/

open Real Set Filter Topology MeasureTheory
open scoped BoundedContinuousFunction RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H]

/-- Reversal of time on the bounded continuous paths. -/
def reverseTime (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuous ⟨fun t => -t, continuous_neg⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 fun f => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun t => f.norm_coe_le_norm _

/-- The reversed path. -/
@[simp]
theorem reverseTime_apply (f : ℝ →ᵇ H) (t : ℝ) : reverseTime H f t = f (-t) := rfl

/-- The path decays as `exp (-κ |t|)` in both directions. -/
def IsDecayingPath {E : Type*} [Norm E] (κ : ℝ) (g : ℝ → E) : Prop :=
  ∃ C : ℝ, ∀ t, ‖g t‖ ≤ C * exp (-κ * |t|)

namespace IsDecayingPath

variable {κ : ℝ} {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}

/-- Sums decay. -/
theorem add (hf : IsDecayingPath κ f) (hg : IsDecayingPath κ g) : IsDecayingPath κ (f + g) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  refine ⟨C + D, fun t => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hC t) (hD t))

/-- A bounded factor keeps decay. -/
theorem of_norm_le {F : Type*} [Norm F] {k : ℝ → F} (hg : IsDecayingPath κ g) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ t, ‖k t‖ ≤ C * ‖g t‖) : IsDecayingPath κ k := by
  obtain ⟨D, hD⟩ := hg
  exact ⟨C * D, fun t => (h t).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD t) hC)⟩

/-- Decay is symmetric in time. -/
theorem reverse (hg : IsDecayingPath κ g) : IsDecayingPath κ fun t => g (-t) := by
  obtain ⟨C, hC⟩ := hg
  exact ⟨C, fun t => by simpa using hC (-t)⟩

/-- A decaying continuous path is integrable. -/
theorem integrable_norm (hg : IsDecayingPath κ g) (hκ : 0 < κ) (hc : Continuous g) :
    Integrable fun t => ‖g t‖ := by
  obtain ⟨C, hC⟩ := hg
  have h1 : IntegrableOn (fun t : ℝ => exp (-κ * |t|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_iff_pos.2 hκ) 0).congr_fun
      (fun t ht => by simp only [abs_of_pos (mem_Ioi.1 ht)]) measurableSet_Ioi
  have h2 : IntegrableOn (fun t : ℝ => exp (-κ * |t|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hκ 0).congr_fun
      (fun t ht => by simp only [abs_of_nonpos (mem_Iic.1 ht), neg_mul_neg]) measurableSet_Iic
  have h3 : Integrable fun t : ℝ => exp (-κ * |t|) := by simpa using h2.union h1
  exact (h3.const_mul C).mono' hc.norm.aestronglyMeasurable
    (ae_of_all _ fun t => by rw [norm_norm]; exact hC t)

/-- The pairing of a decaying and a bounded path is integrable. -/
theorem integrable_inner {g : ℝ → H} (hg : IsDecayingPath κ g) (hκ : 0 < κ) (hc : Continuous g)
    (v : ℝ →ᵇ H) : Integrable fun t => ⟪v t, g t⟫ :=
  ((hg.integrable_norm hκ hc).const_mul ‖v‖).mono'
    (v.continuous.inner hc).aestronglyMeasurable (ae_of_all _ fun t =>
      (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm t) (norm_nonneg _)))

end IsDecayingPath

variable {i A : S →ₗ[ℝ] H} {B₀ : H →L[ℝ] H} {μ κ : ℝ} {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- **The Green operator of an end with a gap keeps decay slower than the gap.** -/
theorem IsEndGap.isDecayingPath (hg : IsEndGap i A B₀ μ) (hG : IsEndOperator i A B₀ G)
    (hκ : 0 ≤ κ) (hκμ : κ < μ) {f : ℝ →ᵇ H} (hf : IsDecayingPath κ f) :
    IsDecayingPath κ (G f) := by
  obtain ⟨D, hD⟩ := hf
  have hD0 : 0 ≤ D := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hD 0)) (exp_pos _)
  set C := max D (max ‖G f‖ ‖f‖)
  have hb : ∀ b : ℝ, (b = κ ∨ b = -κ) → ∀ t, ‖exp (b * t) • f t‖ ≤ C := fun b hb t => by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    refine le_max_of_le_left ((mul_le_mul_of_nonneg_left (hD t) (exp_pos _).le).trans ?_)
    rw [mul_left_comm, ← exp_add]
    refine mul_le_of_le_one_right hD0 (exp_le_one_iff.2 ?_)
    rcases hb with rfl | rfl <;> nlinarith [le_abs_self t, neg_le_abs t, abs_nonneg t]
  have hμ : ∀ b : ℝ, (b = κ ∨ b = -κ) → |b| < μ := fun b hb => by
    rcases hb with rfl | rfl <;> simpa [abs_of_nonneg hκ] using hκμ
  have h0 : ∀ t, ‖exp (0 * t) • G f t‖ ≤ C ∧ ‖exp (0 * t) • f t‖ ≤ C := fun t => by
    simp only [zero_mul, exp_zero, one_smul]
    exact ⟨le_max_of_le_right (le_max_of_le_left ((G f).norm_coe_le_norm t)),
      le_max_of_le_right (le_max_of_le_right (f.norm_coe_le_norm t))⟩
  have key : ∀ b : ℝ, (b = κ ∨ b = -κ) → ∃ C', ∀ t, ‖exp (b * t) • G f t‖ ≤ C' := fun b hb' =>
    hg.exists_norm_exp_smul_le (a := 0) (by simpa using hg.pos) (hμ b hb') (hG.isWeak f)
      f.continuous (G f).continuous (fun t => (h0 t).1) (fun t => (h0 t).2) (hb b hb')
  obtain ⟨C₁, hC₁⟩ := key κ (.inl rfl)
  obtain ⟨C₂, hC₂⟩ := key (-κ) (.inr rfl)
  refine ⟨max C₁ C₂, fun t => ?_⟩
  have hmul : ‖exp (κ * |t|) • G f t‖ ≤ max C₁ C₂ := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]; exact le_max_of_le_left (hC₁ t)
    · rw [abs_of_nonpos h, show κ * -t = -κ * t by ring]; exact le_max_of_le_right (hC₂ t)
  rw [norm_smul, norm_of_nonneg (exp_pos _).le] at hmul
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact hmul

variable {b : HilbertBasis ι ℝ H} {e : ι → S} {lam : ι → ℝ}

/-- Finitely many coefficients of two vectors pair to at most the product of their lengths. -/
theorem abs_sum_inner_mul_inner_le (F : Finset ι) (x y : H) :
    |∑ k ∈ F, ⟪x, b k⟫ * ⟪b k, y⟫| ≤ ‖x‖ * ‖y‖ := by
  classical
  have hcut : ∑ k ∈ F, ⟪x, b k⟫ * ⟪b k, y⟫ = ⟪cut b F x, y⟫ := by
    simp only [cut_apply, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm x (b k)]
  have hle : ‖cut b F x‖ ≤ ‖x‖ := norm_le_of_sum_sq_le (norm_nonneg x) fun F' => by
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_inner_sq_le (b := b) F' x)
    rw [inner_cut]
    split
    · exact le_rfl
    · simpa using sq_nonneg _
  rw [hcut]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg y))

/-- **Integration by parts.**  A decaying solution of `v' + A v = p` is paired with a bounded
solution of `u' - A u = q`. -/
theorem IsSolution.integral_inner [Countable ι] {p q v u : ℝ →ᵇ H} (hκ : 0 < κ)
    (hv : IsSolution b lam p v) (hu : IsSolution b (-lam) q u) (hpd : IsDecayingPath κ p)
    (hvd : IsDecayingPath κ v) : ∫ t, ⟪p t, u t⟫ = -∫ t, ⟪v t, q t⟫ := by
  obtain ⟨Cv, hCv⟩ := id hvd
  have hpi : ∀ {p : ℝ →ᵇ H}, IsDecayingPath κ p → ∀ (q : ℝ →ᵇ H) k,
      Integrable fun t => ⟪p t, b k⟫ * ⟪b k, q t⟫ := fun {p} hp q k => by
    refine ((hp.integrable_norm hκ p.continuous).mul_const ‖q‖).mono'
      ((p.continuous.inner continuous_const).mul
        (continuous_const.inner q.continuous)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, real_inner_comm (b k) (p t)]
    exact mul_le_mul (abs_inner_le k _) ((abs_inner_le k _).trans (q.norm_coe_le_norm t))
      (abs_nonneg _) (norm_nonneg _)
  have hmode : ∀ k, (∫ t, ⟪p t, b k⟫ * ⟪b k, u t⟫) + ∫ t, ⟪v t, b k⟫ * ⟪b k, q t⟫ = 0 := fun k => by
    have hprod : ∀ t, HasDerivAt (fun s => ⟪v s, b k⟫ * ⟪b k, u s⟫)
        (⟪p t, b k⟫ * ⟪b k, u t⟫ + ⟪v t, b k⟫ * ⟪b k, q t⟫) t := fun t => by
      simp only [real_inner_comm (b k)]
      exact ((hv k t).mul (hu k t)).congr_deriv (by rw [Pi.neg_apply]; ring)
    have hbd : ∀ t, |⟪v t, b k⟫ * ⟪b k, u t⟫| ≤ Cv * ‖u‖ * exp (-κ * |t|) := fun t => by
      rw [abs_mul, mul_right_comm, real_inner_comm (b k) (v t)]
      exact mul_le_mul ((abs_inner_le k _).trans (hCv t))
        ((abs_inner_le k _).trans (u.norm_coe_le_norm t)) (abs_nonneg _)
        ((norm_nonneg _).trans (hCv t))
    have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
        Tendsto (fun t => ⟪v t, b k⟫ * ⟪b k, u t⟫) l (𝓝 0) := fun {l} hl => by
      refine squeeze_zero_norm hbd ?_
      simpa using ((tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))).const_mul (Cv * ‖u‖))
    rw [← integral_add (hpi hpd u k) (hpi hvd q k), integral_of_hasDerivAt_of_tendsto hprod
      ((hpi hpd u k).add (hpi hvd q k)) (hlim tendsto_abs_atBot_atTop)
      (hlim tendsto_abs_atTop_atTop), sub_zero]
  have key : ∀ {p : ℝ →ᵇ H}, IsDecayingPath κ p → ∀ q : ℝ →ᵇ H, Tendsto
      (fun F : Finset ι => ∑ k ∈ F, ∫ t, ⟪p t, b k⟫ * ⟪b k, q t⟫) atTop
      (𝓝 (∫ t, ⟪p t, q t⟫)) := fun {p} hp q => by
    simp_rw [← integral_finsetSum _ fun k _ => hpi hp q k]
    exact tendsto_integral_filter_of_dominated_convergence (fun t => ‖p t‖ * ‖q‖)
      (.of_forall fun F => (continuous_finsetSum _ fun k _ =>
        (p.continuous.inner continuous_const).mul
          (continuous_const.inner q.continuous)).aestronglyMeasurable)
      (.of_forall fun F => ae_of_all _ fun t => (abs_sum_inner_mul_inner_le F _ _).trans
        (mul_le_mul_of_nonneg_left (q.norm_coe_le_norm t) (norm_nonneg _)))
      ((hp.integrable_norm hκ p.continuous).mul_const _)
      (ae_of_all _ fun t => b.hasSum_inner_mul_inner (p t) (q t))
  refine tendsto_nhds_unique (key hpd u) ((key hvd q).neg.congr fun F => ?_)
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => (eq_neg_of_add_eq_zero_left (hmode k)).symm

/-- **The transpose of the Green operator** is the Green operator in reversed time. -/
theorem integral_inner_green (hie : ∀ k, i (e k) = b k)
    (hAe : ∀ k, A (e k) + B₀ (b k) = lam k • b k) (hB₀ : ∀ x y, ⟪B₀ x, y⟫ = ⟪x, B₀ y⟫)
    (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|) (hg : IsEndGap i A B₀ μ)
    (hG : IsEndOperator i A B₀ G) (hκ : 0 < κ) (hκμ : κ < μ) {f : ℝ →ᵇ H}
    (hf : IsDecayingPath κ f) (h : ℝ →ᵇ H) :
    ∫ t, ⟪G f t, h t⟫ = ∫ t, ⟪f t, reverseTime H (G (reverseTime H h)) t⟫ := by
  have : Countable ι := by
    choose F hF using fun n : ℕ => hfin n
    refine Set.countable_univ_iff.1 ((Set.countable_iUnion fun n => (F n).countable_toSet).mono
      fun k _ => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt |lam k|
    exact mem_iUnion.2 ⟨n, of_not_not fun h' => (hn.trans_le (hF n k h')).false⟩
  have hsol : ∀ f : ℝ →ᵇ H, IsSolution b lam f (G f) := fun f k t => by
    have := hG.isWeak f (e k) t
    simp only [hie] at this
    simp only [real_inner_comm _ (b k)]
    refine this.congr_deriv ?_
    rw [hB₀, sub_sub, ← inner_add_right, hAe, real_inner_smul_right]
  have hrev : IsSolution b (-lam) (-h : ℝ →ᵇ H) (reverseTime H (G (reverseTime H h))) :=
    fun k t => ((hsol (reverseTime H h) k (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by
      simp
      ring)
  rw [(hsol f).integral_inner hκ hrev hf (hg.isDecayingPath hG hκ.le hκμ hf), ← integral_neg]
  simp

end FarTopology.InstantonClosed.Cylinder
