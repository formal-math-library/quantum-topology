/-
The derivative of the gradient depends continuously on the connection in square mean.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonFloer.GradientDerivSmooth
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Continuity of the derivative of the gradient in square mean

Difference quotients of the gradient with step `t` approximate its derivative at both connections
up to a multiple of `t` for the supremum, and their difference is at most `2 / t` times the
distance of the connections in square mean, as the gradient is Lipschitz there.  So the derivative
along a bounded form moves little in square mean with the connection, with no bound on the
connections.

## Main results

* `FarTopology.InstantonClosed.exists_l2_gradientDeriv_sub_le`: the bound with a free step.
-/

open scoped Manifold ContDiff Quaternion Topology
open Filter MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} (P : PerturbationFamily e)

/-- **The derivative of the gradient at two connections**, along a bounded form, differs in square
mean by a multiple of the distance in square mean divided by any step, plus one of the step. -/
theorem exists_l2_gradientDeriv_sub_le : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (π : P.Element) A A' b (R t : ℝ), IsConnection A → IsConnection A' → IsConnection b →
      0 < R → (∀ a x, ‖b a x‖ ≤ R) → 0 < t →
        ∫ x, ∑ a, ‖(P.gradientDeriv π A b - P.gradientDeriv π A' b) a x‖ ^ 2
            ∂Manifold.frameVolume e.toFun ≤
          (K * P.norm π) ^ 2 * (t⁻¹ ^ 2 * (∫ x, ∑ a, ‖(A - A') a x‖ ^ 2
            ∂Manifold.frameVolume e.toFun) + (t * R ^ 2) ^ 2) := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := Manifold.frameVolume e.toFun
  have : IsFiniteMeasure ν := ⟨(isCompact_univ (X := M)).measure_lt_top⟩
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_norm_gradient_taylor_le P
  obtain ⟨K₂, hK₂0, hK₂⟩ := exists_l2_lipschitz P
  set V := ν.real Set.univ
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨4 * K₂ + 4 * K₁ * (3 * V + 1), by positivity, fun π A A' b R t hA hA' hb hR hbR ht => ?_⟩
  have hn : 0 ≤ P.norm π := tsum_nonneg fun i => mul_nonneg (P.weight_pos i).le (abs_nonneg _)
  set n := P.norm π
  set d : Form M := fun a x => P.gradient π (A + t • b) a x - P.gradient π (A' + t • b) a x
  set d₀ : Form M := fun a x => P.gradient π A a x - P.gradient π A' a x
  have hlip : ∀ {B B' : Form M}, IsConnection B → IsConnection B' → B - B' = A - A' →
      ∫ x, ∑ a, ‖P.gradient π B a x - P.gradient π B' a x‖ ^ 2 ∂ν ≤
        (K₂ * n) ^ 2 * ∫ x, ∑ a, ‖(A - A') a x‖ ^ 2 ∂ν := fun hB hB' he => by
    have h := hK₂ π _ _ hB hB'
    rwa [he] at h
  have hcont : ∀ {B : Form M}, IsConnection B → ∀ a, Continuous (P.gradient π B a) := fun hB a =>
    (P.isConnection_gradient π hB a).1.continuous
  have hdc : ∀ a, Continuous (d a) := fun a =>
    (hcont (hA.add (hb.smul t)) a).sub (hcont (hA'.add (hb.smul t)) a)
  have hd0c : ∀ a, Continuous (d₀ a) := fun a => (hcont hA a).sub (hcont hA' a)
  have hint : ∀ {f : M → ℝ}, Continuous f → Integrable f ν := fun hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the pointwise comparison with the difference quotients
  have hstep : ∀ {B : Form M}, IsConnection B → ∀ a x,
      ‖P.gradientDeriv π B b a x - t⁻¹ • (P.gradient π (B + t • b) a x - P.gradient π B a x)‖ ≤
        K₁ * n * (t * R ^ 2) := fun {B} hB a x => by
    have h := hK₁ π B (t • b) (t * R) hB (hb.smul t) (mul_pos ht hR) (fun i y => by
      simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hbR i y) ht.le) a x
    rw [gradientDeriv_smul P π hB hb, Pi.smul_apply, Pi.smul_apply, norm_sub_rev] at h
    refine le_of_mul_le_mul_left ?_ ht
    have e : ∀ v : ℍ[ℝ], t * ‖v‖ = ‖t • v‖ := fun v => by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    rw [e, smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
    exact h.trans_eq (by ring)
  have hpt : ∀ x, ∑ a, ‖(P.gradientDeriv π A b - P.gradientDeriv π A' b) a x‖ ^ 2 ≤
      4 * t⁻¹ ^ 2 * ∑ a, ‖d a x‖ ^ 2 + 4 * t⁻¹ ^ 2 * ∑ a, ‖d₀ a x‖ ^ 2 +
        3 * (8 * (K₁ * n * (t * R ^ 2)) ^ 2) := fun x => by
    refine (Finset.sum_le_sum (g := fun a => 4 * t⁻¹ ^ 2 * ‖d a x‖ ^ 2 +
      4 * t⁻¹ ^ 2 * ‖d₀ a x‖ ^ 2 + 8 * (K₁ * n * (t * R ^ 2)) ^ 2) fun a _ => ?_).trans_eq ?_
    · set c := K₁ * n * (t * R ^ 2)
      set p := P.gradientDeriv π A b a x
      set q := P.gradientDeriv π A' b a x
      have hle : ‖p - q‖ ≤ t⁻¹ * ‖d a x‖ + t⁻¹ * ‖d₀ a x‖ + 2 * c := by
        have h1 := hstep hA a x
        have h2 := hstep hA' a x
        set u := t⁻¹ • (P.gradient π (A + t • b) a x - P.gradient π A a x) with hu
        set v := t⁻¹ • (P.gradient π (A' + t • b) a x - P.gradient π A' a x) with hv
        have huv : u - v = t⁻¹ • d a x - t⁻¹ • d₀ a x := by
          simp only [hu, hv, d, d₀, smul_sub]; abel
        calc ‖p - q‖ = ‖(p - u) - (q - v) + (u - v)‖ := by congr 1; abel
          _ ≤ c + c + (t⁻¹ * ‖d a x‖ + t⁻¹ * ‖d₀ a x‖) := by
            refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
              (add_le_add h1 h2)) ?_)
            rw [huv]
            exact (norm_sub_le _ _).trans_eq (by simp [norm_smul, abs_of_pos ht])
          _ = _ := by ring
      have h0 := norm_nonneg (p - q)
      simp only [Pi.sub_apply]
      nlinarith [pow_le_pow_left₀ h0 hle 2, sq_nonneg (t⁻¹ * ‖d a x‖ - t⁻¹ * ‖d₀ a x‖),
        sq_nonneg (t⁻¹ * ‖d a x‖ + t⁻¹ * ‖d₀ a x‖ - 2 * c)]
    · simp [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hL : IsConnection (P.gradientDeriv π A b) ∧ IsConnection (P.gradientDeriv π A' b) :=
    ⟨isConnection_gradientDeriv P π hA hb, isConnection_gradientDeriv P π hA' hb⟩
  have hid : Continuous fun x => ∑ a, ‖d a x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ => (hdc a).norm.pow 2
  have hid₀ : Continuous fun x => ∑ a, ‖d₀ a x‖ ^ 2 :=
    continuous_finsetSum _ fun a _ => (hd0c a).norm.pow 2
  refine (integral_mono (hint (continuous_finsetSum _ fun a _ =>
    ((hL.1 a).1.continuous.sub (hL.2 a).1.continuous).norm.pow 2))
    ((((hint hid).const_mul _).add ((hint hid₀).const_mul _)).add (integrable_const _))
    hpt).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add, integral_add ((hint hid).const_mul _) ((hint hid₀).const_mul _),
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  rotate_left
  · exact ((hint hid).const_mul _).add ((hint hid₀).const_mul _)
  · exact integrable_const _
  have e1 := hlip (hA.add (hb.smul t)) (hA'.add (hb.smul t)) (add_sub_add_right_eq_sub _ _ _)
  have e2 := hlip hA hA' rfl
  set I := ∫ x, ∑ a, ‖(A - A') a x‖ ^ 2 ∂ν
  have hI : 0 ≤ I := integral_nonneg fun x => Finset.sum_nonneg fun a _ => sq_nonneg _
  have ha : (0 : ℝ) ≤ t⁻¹ ^ 2 := sq_nonneg _
  calc _ ≤ 8 * (K₂ * n) ^ 2 * (t⁻¹ ^ 2 * I) + 24 * V * (K₁ * n) ^ 2 * (t * R ^ 2) ^ 2 := by
        have f1 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ 4 * t⁻¹ ^ 2)
        have f2 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 4 * t⁻¹ ^ 2)
        simp only [d, d₀]
        nlinarith
    _ ≤ _ := by
        have g1 : 8 * (K₂ * n) ^ 2 ≤ ((4 * K₂ + 4 * K₁ * (3 * V + 1)) * n) ^ 2 := by
          have : 0 ≤ K₁ * (3 * V + 1) := by positivity
          nlinarith [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * K₂ * n)
            (mul_le_mul_of_nonneg_right (by linarith : 4 * K₂ ≤ 4 * K₂ + 4 * K₁ * (3 * V + 1))
              hn) 2]
        have g2 : 24 * V * (K₁ * n) ^ 2 ≤ ((4 * K₂ + 4 * K₁ * (3 * V + 1)) * n) ^ 2 := by
          have h16 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 4 * K₁ * (3 * V + 1) * n)
            (mul_le_mul_of_nonneg_right (by linarith :
              4 * K₁ * (3 * V + 1) ≤ 4 * K₂ + 4 * K₁ * (3 * V + 1)) hn) 2
          nlinarith [sq_nonneg (K₁ * n), mul_nonneg (sq_nonneg (K₁ * n)) hV,
            mul_nonneg (sq_nonneg (K₁ * n)) (mul_nonneg hV hV)]
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right g1 (mul_nonneg ha hI))
          (mul_le_mul_of_nonneg_right g2 (sq_nonneg _))

end FarTopology.InstantonClosed
