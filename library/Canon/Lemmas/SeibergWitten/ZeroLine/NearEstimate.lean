/-
The linear estimate near the solutions along a line of zeros in dimension four.
-/
import Canon.Lemmas.SeibergWitten.ZeroLine.BaseEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.Region
import Canon.Lemmas.SeibergWitten.ZeroLine.SliceEstimate
import Canon.Lemmas.SeibergWitten.ZeroLine.SlowDerivative

/-!
# The estimate near the solutions on the planes

On the product of two planes take the linearised equations near the solutions along a line of zeros
on the second plane, with a constant that changes slowly along the first one. They bound the fast
part of a pair, the derivatives of both parts along the first plane, and both parts in the size of
`β`. The other derivatives of the slow part are bounded with a weight, up to the slow part itself.

## Main result

* `SeibergWitten.ZeroLine.exists_integral_le_baseHessian`: the estimate.
-/

open Complex MeasureTheory SeibergWitten.VortexLine
open scoped ContDiff

noncomputable section

namespace SeibergWitten.ZeroLine

variable {κ : ℝ} {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ} {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}

section Parts

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : ℂ → ℂ → V}
  (hf : ContDiff ℝ ∞ fun p : ℂ × ℂ => f p.1 p.2)
include hf

/-- The derivatives in one variable. -/
private theorem fderiv_parts (p : ℂ × ℂ) :
    fderiv ℝ (fun b => f b p.2) p.1 =
        (fderiv ℝ (fun p : ℂ × ℂ => f p.1 p.2) p).comp (.inl ℝ ℂ ℂ) ∧
      fderiv ℝ (f p.1) p.2 = (fderiv ℝ (fun p : ℂ × ℂ => f p.1 p.2) p).comp (.inr ℝ ℂ ℂ) :=
  have h := (hf.differentiable (by simp) p).hasFDerivAt
  ⟨(HasFDerivAt.comp (f := fun b => (b, p.2)) p.1 h (hasFDerivAt_prodMk_left p.1 p.2)).fderiv,
    (HasFDerivAt.comp (f := fun z => (p.1, z)) p.2 h (hasFDerivAt_prodMk_right p.1 p.2)).fderiv⟩

theorem continuous_fderiv_parts :
    (Continuous fun p : ℂ × ℂ => fderiv ℝ (fun b => f b p.2) p.1) ∧
      Continuous fun p : ℂ × ℂ => fderiv ℝ (f p.1) p.2 := by
  have h := hf.continuous_fderiv (by simp)
  simp only [fun p => (fderiv_parts hf p).1, fun p => (fderiv_parts hf p).2]
  exact ⟨h.clm_comp continuous_const, h.clm_comp continuous_const⟩

theorem fderiv_parts_eq_zero {p : ℂ × ℂ}
    (hp : p ∉ tsupport fun p : ℂ × ℂ => f p.1 p.2) :
    f p.1 p.2 = 0 ∧ fderiv ℝ (fun b => f b p.2) p.1 = 0 ∧ fderiv ℝ (f p.1) p.2 = 0 := by
  rw [(fderiv_parts hf p).1, (fderiv_parts hf p).2, fderiv_of_notMem_tsupport (𝕜 := ℝ) hp]
  exact ⟨image_eq_zero_of_notMem_tsupport (f := fun p : ℂ × ℂ => f p.1 p.2) hp, rfl, rfl⟩

end Parts

/-- The functions in the estimate. -/
private def energy (m : ℂ) (c : ℂ → ℝ) (g : ℂ → ℂ → ℝ) (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
    (p : ℂ × ℂ) : ℝ :=
  ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 + ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 +
    ‖fderiv ℝ (y p.1) p.2‖ ^ 2 +
      ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) +
        fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2

private theorem norm_baseHessian_sq (b z : ℂ) : ‖baseHessian κ m g x y b z‖ ^ 2 =
    ‖fderiv ℝ (fun b => x b z) b 1 + I • fderiv ℝ (fun b => x b z) b I +
        (hessian κ m (g b) (x b) (y b) z).fst‖ ^ 2 +
      ‖fderiv ℝ (fun b => y b z) b 1 - I • fderiv ℝ (fun b => y b z) b I +
        (hessian κ m (g b) (x b) (y b) z).snd‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 _

/-- The linearised equations on the planes. -/
private theorem norm_hessian_sq_le_baseHessian (b z : ℂ) :
    ‖hessian κ m (g b) (x b) (y b) z‖ ^ 2 ≤ 2 * ‖baseHessian κ m g x y b z‖ ^ 2 +
      8 * (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2) := by
  set D := fderiv ℝ (fun b => x b z) b
  set E := fderiv ℝ (fun b => y b z) b
  have h1 (L : ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2)) (w : ℂ) (hw : ‖w‖ = 1) : ‖L w‖ ≤ ‖L‖ :=
    (L.le_opNorm w).trans_eq (by rw [hw, mul_one])
  have h2 : ‖D 1 + I • D I‖ ≤ 2 * ‖D‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul]
    linarith [h1 D 1 norm_one, h1 D I norm_I]
  have h3 : ‖E 1 - I • E I‖ ≤ 2 * ‖E‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_I, one_mul]
    linarith [h1 E 1 norm_one, h1 E I norm_I]
  have h4 : hessian κ m (g b) (x b) (y b) z = baseHessian κ m g x y b z -
      WithLp.toLp 2 (D 1 + I • D I, E 1 - I • E I) := (add_sub_cancel_left _ _).symm
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (baseHessian κ m g x y b z)
    (WithLp.toLp 2 (D 1 + I • D I, E 1 - I • E I))) 2
  rw [← h4] at h5
  refine (h5.trans add_sq_le).trans ?_
  rw [WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (D 1 + I • D I, E 1 - I • E I)), WithLp.toLp_fst,
    WithLp.toLp_snd]
  have h6 := pow_le_pow_left₀ (norm_nonneg _) h2 2
  have h7 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  linarith

private theorem integral_eq_integral {f : ℂ × ℂ → ℝ} (hf : Integrable f) :
    ∫ p, f p = ∫ b, ∫ z, f (b, z) :=
  integral_prod f hf

theorem integral_le_of_slices {F G : ℂ × ℂ → ℝ} (hF : Integrable F) (hG : Integrable G)
    (h : ∀ b, ∫ z, F (b, z) ≤ ∫ z, G (b, z)) : ∫ p, F p ≤ ∫ p, G p :=
  (integral_eq_integral hF).trans_le ((integral_mono hF.integral_prod_left hG.integral_prod_left
    h).trans_eq (integral_eq_integral hG).symm)

section Integrals

variable (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
  (hy : ContDiff ℝ ∞ fun p : ℂ × ℂ => y p.1 p.2)
include hx hy

theorem baseHessian_eq_zero {p : ℂ × ℂ}
    (hp : p ∉ tsupport fun p : ℂ × ℂ => x p.1 p.2) (hq : p ∉ tsupport fun p : ℂ × ℂ => y p.1 p.2) :
    hessian κ m (g p.1) (x p.1) (y p.1) p.2 = 0 ∧ baseHessian κ m g x y p.1 p.2 = 0 := by
  have h1 : hessian κ m (g p.1) (x p.1) (y p.1) p.2 = 0 := hessian_eq_zero
    (fun h => hp (map_mem_closure (Continuous.prodMk_right p.1) h fun _ hw => hw))
    fun h => hq (map_mem_closure (Continuous.prodMk_right p.1) h fun _ hw => hw)
  refine ⟨h1, ?_⟩
  rw [baseHessian, h1, (fderiv_parts_eq_zero hx hp).2.1, (fderiv_parts_eq_zero hy hq).2.1]
  simp

private theorem continuous_baseHessian (hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2) :
    Continuous fun p : ℂ × ℂ => baseHessian κ m g x y p.1 p.2 := by
  have h (w : ℂ) {x : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)}
      (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2) :
      Continuous fun p : ℂ × ℂ => fderiv ℝ (fun b => x b p.2) p.1 w :=
    (continuous_fderiv_parts hx).1.clm_apply continuous_const
  exact ((WithLp.prod_continuous_toLp 2 _ _).comp (((h 1 hx).add ((h I hx).const_smul I)).prodMk
    ((h 1 hy).sub ((h I hy).const_smul I)))).add (contDiff_hessian_family hg hx hy).continuous

variable (hxc : HasCompactSupport fun p : ℂ × ℂ => x p.1 p.2)
  (hyc : HasCompactSupport fun p : ℂ × ℂ => y p.1 p.2)
include hxc hyc

private theorem integrable_parts (hg : ContDiff ℝ ∞ fun p : ℂ × ℂ => g p.1 p.2)
    (hc : Continuous c) :
    (Integrable fun p : ℂ × ℂ => ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 +
      ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2) ∧
    (Integrable fun p : ℂ × ℂ =>
      ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) +
        fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) ∧
    (Integrable fun p : ℂ × ℂ => ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2) ∧
    Integrable fun p : ℂ × ℂ => ‖baseHessian κ m g x y p.1 p.2‖ ^ 2 := by
  have hβ : Continuous fun p : ℂ × ℂ => betaSection m (g p.1) p.2 :=
    continuous_const.mul (continuous_ofReal.comp hg.continuous.neg.rexp)
  have hF : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 := by
    unfold fieldSize
    fun_prop
  have hi {f : ℂ × ℂ → ℝ} := integrable_of_eq_zero (μ := volume) (f := f) hxc hyc
  refine ⟨hi ?_ fun p hp hq => ?_, hi ?_ fun p hp hq => ?_, hi ?_ fun p hp hq => ?_,
    hi ?_ fun p hp hq => ?_⟩
  · exact ((continuous_fderiv_parts hx).1.norm.pow 2).add
      ((continuous_fderiv_parts hy).1.norm.pow 2)
  · rw [(fderiv_parts_eq_zero hx hp).2.1, (fderiv_parts_eq_zero hy hq).2.1]
    simp
  · exact (((hβ.norm.pow 2).mul ((hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2))).add
      (hF.mul (hy.continuous.norm.pow 2))).add ((continuous_fderiv_parts hy).2.norm.pow 2)
  · rw [(fderiv_parts_eq_zero hx hp).1, (fderiv_parts_eq_zero hy hq).1,
      (fderiv_parts_eq_zero hy hq).2.2]
    simp
  · exact (contDiff_hessian_family hg hx hy).continuous.norm.pow 2
  · rw [(baseHessian_eq_zero hx hy hp hq).1]
    simp
  · exact (continuous_baseHessian hx hy hg).norm.pow 2
  · rw [(baseHessian_eq_zero hx hy hp hq).2]
    simp

end Integrals

/-- The estimate for the linearised equations at the solutions on the planes. -/
private theorem exists_integral_energy_le (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) →
      ∀ x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Integrable (energy m c g x y) ∧
          (∫ p, energy m c g x y p) + ∫ p : ℂ × ℂ, ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 ≤
            C * ∫ p : ℂ × ℂ, ‖baseHessian κ m g x y p.1 p.2‖ ^ 2 := by
  obtain ⟨ε, C₁, hε, hC₁, h1⟩ := exists_le_base hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_norm_betaSection_le hκ
  refine ⟨ε, C₁ + (C₂ + 1) * (2 + 8 * C₁), hε, by positivity,
    fun {m c g} hm hc hcm hg x y hx hy hxc hyc => ?_⟩
  have hgs := contDiff_potential hκ hm hc hg
  obtain ⟨hP, hQ, hN, hT⟩ := integrable_parts (κ := κ) (m := m) hx hy hxc hyc hgs hc.continuous
  have h3 (p : ℂ × ℂ) : energy m c g x y p = (‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 +
      ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2) +
      (‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) +
        fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 + ‖fderiv ℝ (y p.1) p.2‖ ^ 2) := by
    rw [energy]
    ring
  have h4 : ∫ p : ℂ × ℂ, (‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 +
      ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2) ≤
        C₁ * ∫ p : ℂ × ℂ, ‖baseHessian κ m g x y p.1 p.2‖ ^ 2 := by
    have h4 := h1 hm hc hcm hg x y hx hy hxc hyc
    simp only [← norm_baseHessian_sq] at h4
    have hm0 : 0 < ‖m‖ := norm_pos_iff.2 hm
    have h5 : Integrable fun p : ℂ × ℂ => ‖m‖ ^ 2 / (‖m‖ ^ (4 / 3 : ℝ) + c p.1 ^ 2) *
        (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) := by
      refine integrable_of_eq_zero hxc hyc ?_ fun p hp hq => ?_
      · have h6 (p : ℂ × ℂ) : ‖m‖ ^ (4 / 3 : ℝ) + c p.1 ^ 2 ≠ 0 := by positivity
        exact (continuous_const.div (continuous_const.add ((hc.continuous.comp
          continuous_fst).pow 2)) h6).mul
            ((hx.continuous.norm.pow 2).add (hy.continuous.norm.pow 2))
      · rw [(fderiv_parts_eq_zero hx hp).1, (fderiv_parts_eq_zero hy hq).1]
        simp
    refine (integral_mono hP (hP.fun_add h5) fun p => ?_).trans ((integral_prod _
      (hP.fun_add h5)).trans_le (h4.trans_eq (congrArg (C₁ * ·) (integral_prod _ hT).symm)))
    exact le_add_of_nonneg_right (by positivity)
  have h5 := integral_mono hN ((hT.const_mul 2).fun_add (hP.const_mul 8))
    fun p => norm_hessian_sq_le_baseHessian (κ := κ) (m := m) (g := g) (x := x) (y := y) p.1 p.2
  have h6 := integral_le_of_slices hQ (hN.const_mul C₂) fun b => (h2 hm (hg b) (x b) (y b)
    (contDiff_slice hx b) (contDiff_slice hy b) (hasCompactSupport_slice hxc b)
      (hasCompactSupport_slice hyc b)).trans_eq (integral_const_mul C₂ _).symm
  rw [integral_add (hT.const_mul 2) (hP.const_mul 8), integral_const_mul, integral_const_mul] at h5
  rw [integral_const_mul] at h6
  refine ⟨(integrable_congr (.of_forall h3)).2 (hP.fun_add hQ), ?_⟩
  rw [integral_congr_ae (.of_forall h3), integral_add hP hQ]
  have h7 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right (mul_le_mul_of_nonneg_left h4
    (show (0 : ℝ) ≤ 8 by norm_num)) _)) (show 0 ≤ C₂ + 1 by positivity)
  linarith

/-- **The linear estimate near the solutions on the planes.** -/
theorem exists_integral_le_baseHessian (hκ : 0 < κ) : ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ {m : ℂ} {c : ℂ → ℝ} {g : ℂ → ℂ → ℝ}, m ≠ 0 → ContDiff ℝ ∞ c →
      (∀ b, ‖fderiv ℝ c b‖ ≤ ε * ‖m‖) → (∀ b, IsPotential κ (c b) m (g b)) →
      ∀ (x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2))
        (S : ℂ → ℂ → WithLp 2 (EuclideanSpace ℂ (Fin 2) × EuclideanSpace ℂ (Fin 2))),
        ContDiff ℝ ∞ (fun p : ℂ × ℂ => x p.1 p.2) → ContDiff ℝ ∞ (fun p : ℂ × ℂ => y p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => x p.1 p.2) →
        HasCompactSupport (fun p : ℂ × ℂ => y p.1 p.2) → Continuous (fun p : ℂ × ℂ => S p.1 p.2) →
        (∀ b z, ‖S b z - baseHessian κ m g x y b z‖ ≤
          ε * ‖betaSection m (g b) z‖ * (‖x b z‖ + ‖y b z‖)) →
        ∫ b, ∫ z, (‖fderiv ℝ (fun b => x b z) b‖ ^ 2 + ‖fderiv ℝ (fun b => y b z) b‖ ^ 2 +
            ‖fderiv ℝ (y b) z‖ ^ 2 + ‖betaSection m (g b) z‖ ^ 2 * (‖x b z‖ ^ 2 + ‖y b z‖ ^ 2) +
            fieldSize (c b) m z * ‖y b z‖ ^ 2) ≤ C * ∫ b, ∫ z, ‖S b z‖ ^ 2 ∧
        ∀ (d : ℂ → ℝ) (B : ℝ), ContDiff ℝ ∞ d → (∀ z, ‖fderiv ℝ d z‖ ≤ B) →
          (∀ b z, x b z ≠ 0 ∨ y b z ≠ 0 → |d z| ≤ B) →
          ∫ b, ∫ z, d z ^ 2 * ‖fderiv ℝ (x b) z‖ ^ 2 ≤ C * ∫ b, ∫ z, (B ^ 2 * ‖S b z‖ ^ 2 +
            (B ^ 2 + d z ^ 2 * fieldSize (c b) m z) * ‖x b z‖ ^ 2) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h1⟩ := exists_integral_energy_le hκ
  obtain ⟨C₂, hC₂, h2⟩ := exists_integral_mul_norm_fderiv_sq_le hκ
  refine ⟨min ε₁ (1 / (8 * C₁ + 1)), 4 * C₁ + C₂ * (1 + 4 * C₁), by positivity, by positivity,
    fun {m c g} hm hc hcm hg x y S hx hy hxc hyc hS hSx => ?_⟩
  set ε := min ε₁ (1 / (8 * C₁ + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεC : 4 * ε ^ 2 * C₁ ≤ 1 / 2 := by
    have h3 : ε ≤ 1 / (8 * C₁ + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : ε ≤ 1 := by linarith [mul_pos hε0 hC₁]
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_pos hε0 hC₁).le
    linarith
  obtain ⟨hE, h3⟩ := h1 hm hc (fun b => (hcm b).trans (mul_le_mul_of_nonneg_right
    (min_le_left _ _) (norm_nonneg m))) hg x y hx hy hxc hyc
  obtain ⟨-, -, hN, hT⟩ := integrable_parts (κ := κ) (m := m) hx hy hxc hyc
    (contDiff_potential hκ hm hc hg) hc.continuous
  have hR : Integrable fun p : ℂ × ℂ => ‖S p.1 p.2‖ ^ 2 := by
    refine integrable_of_eq_zero hxc hyc (hS.norm.pow 2) fun p hp hq => ?_
    have h4 := hSx p.1 p.2
    rw [(baseHessian_eq_zero hx hy hp hq).2, (fderiv_parts_eq_zero hx hp).1,
      (fderiv_parts_eq_zero hy hq).1] at h4
    simp at h4
    simp [h4]
  have hβE (p : ℂ × ℂ) : ‖betaSection m (g p.1) p.2‖ ^ 2 * (‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ≤
      energy m c g x y p := by
    have hF : 0 ≤ fieldSize (c p.1) m p.2 := by
      unfold fieldSize
      positivity
    have h4 : 0 ≤ ‖fderiv ℝ (fun b => x b p.2) p.1‖ ^ 2 + ‖fderiv ℝ (fun b => y b p.2) p.1‖ ^ 2 +
        ‖fderiv ℝ (y p.1) p.2‖ ^ 2 + fieldSize (c p.1) m p.2 * ‖y p.1 p.2‖ ^ 2 := by positivity
    rw [energy]
    linarith
  have hN0 : 0 ≤ ∫ p : ℂ × ℂ, ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 :=
    integral_nonneg fun p => sq_nonneg _
  have h4 : ∫ p : ℂ × ℂ, ‖baseHessian κ m g x y p.1 p.2‖ ^ 2 ≤
      4 * ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2 := by
    have h5 := integral_mono hT ((hR.const_mul 2).fun_add (hE.const_mul (4 * ε ^ 2))) fun p => ?_
    · rw [integral_add (hR.const_mul 2) (hE.const_mul _), integral_const_mul,
        integral_const_mul] at h5
      have h6 : 0 ≤ ∫ p : ℂ × ℂ, ‖baseHessian κ m g x y p.1 p.2‖ ^ 2 :=
        integral_nonneg fun p => sq_nonneg _
      have h7 := mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hN0).trans h3)
        (show 0 ≤ 4 * ε ^ 2 by positivity)
      linarith [mul_le_mul_of_nonneg_right hεC h6]
    · have h6 : ‖baseHessian κ m g x y p.1 p.2‖ ≤ ‖S p.1 p.2‖ +
          ε * ‖betaSection m (g p.1) p.2‖ * (‖x p.1 p.2‖ + ‖y p.1 p.2‖) :=
        (norm_le_norm_add_norm_sub _ _).trans (by gcongr; exact hSx p.1 p.2)
      have h7 := (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans add_sq_le
      have h8 := mul_le_mul_of_nonneg_left (hβE p) (show 0 ≤ 4 * ε ^ 2 by positivity)
      have h9 := mul_le_mul_of_nonneg_left (add_sq_le (a := ‖x p.1 p.2‖) (b := ‖y p.1 p.2‖))
        (show 0 ≤ 2 * (ε * ‖betaSection m (g p.1) p.2‖) ^ 2 by positivity)
      dsimp only
      linarith
  have h5 : (∫ p, energy m c g x y p) +
      ∫ p : ℂ × ℂ, ‖hessian κ m (g p.1) (x p.1) (y p.1) p.2‖ ^ 2 ≤
        4 * C₁ * ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h4 hC₁.le]
  have hR0 : 0 ≤ ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2 := integral_nonneg fun p => sq_nonneg _
  refine ⟨(integral_eq_integral hE).ge.trans (le_trans ?_ (congrArg (_ * ·)
    (integral_eq_integral hR)).le), fun d B hd hdB hB => ?_⟩
  · have h6 : 0 ≤ C₂ * (1 + 4 * C₁) * ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2 := by positivity
    linarith
  · have hFs : Continuous fun p : ℂ × ℂ => fieldSize (c p.1) m p.2 := by
      have := hc.continuous
      unfold fieldSize
      fun_prop
    have hd2 : Continuous fun p : ℂ × ℂ => d p.2 ^ 2 := (hd.continuous.comp continuous_snd).pow 2
    have hF : Integrable fun p : ℂ × ℂ => d p.2 ^ 2 * ‖fderiv ℝ (x p.1) p.2‖ ^ 2 := by
      refine integrable_of_eq_zero hxc hyc (hd2.mul ((continuous_fderiv_parts hx).2.norm.pow 2))
        fun p hp _ => ?_
      rw [(fderiv_parts_eq_zero hx hp).2.2]
      simp
    have hU : Integrable fun p : ℂ × ℂ =>
        (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1) m p.2) * ‖x p.1 p.2‖ ^ 2 := by
      refine integrable_of_eq_zero hxc hyc ((continuous_const.add (hd2.mul hFs)).mul
        (hx.continuous.norm.pow 2)) fun p hp _ => ?_
      rw [(fderiv_parts_eq_zero hx hp).1]
      simp
    have hW : Integrable fun p : ℂ × ℂ => ‖betaSection m (g p.1) p.2‖ ^ 2 * ‖y p.1 p.2‖ ^ 2 := by
      have hβ : Continuous fun p : ℂ × ℂ => betaSection m (g p.1) p.2 := continuous_const.mul
        (continuous_ofReal.comp (contDiff_potential hκ hm hc hg).continuous.neg.rexp)
      refine integrable_of_eq_zero hxc hyc ((hβ.norm.pow 2).mul (hy.continuous.norm.pow 2))
        fun p _ hq => ?_
      rw [(fderiv_parts_eq_zero hy hq).1]
      simp
    have hG := ((hN.fun_add hW).const_mul (B ^ 2)).fun_add hU
    have h6 := integral_le_of_slices hF (hG.const_mul C₂) fun b => (h2 hm (hg b) (x b) (y b)
      (contDiff_slice hx b) (contDiff_slice hy b) (hasCompactSupport_slice hxc b)
        (hasCompactSupport_slice hyc b) d B hd hdB (hB b)).trans_eq (integral_const_mul C₂ _).symm
    have h7 := integral_mono hW hE fun p => (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (sq_nonneg ‖x p.1 p.2‖)) (sq_nonneg _)).trans (hβE p)
    have h8 : 0 ≤ ∫ p : ℂ × ℂ, (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1) m p.2) * ‖x p.1 p.2‖ ^ 2 :=
      integral_nonneg fun p => by unfold fieldSize; positivity
    rw [integral_const_mul, integral_add ((hN.fun_add hW).const_mul _) hU, integral_const_mul,
      integral_add hN hW] at h6
    refine (integral_eq_integral hF).ge.trans (le_trans ?_ (congrArg (_ * ·)
      (integral_eq_integral ((hR.const_mul (B ^ 2)).fun_add hU))).le)
    rw [integral_add (hR.const_mul _) hU, integral_const_mul]
    have h9 := mul_le_mul_of_nonneg_left ((add_le_add_right h7 _).trans ((add_comm _ _).trans_le
      h5)) (show 0 ≤ C₂ * B ^ 2 by positivity)
    have h10 : 0 ≤ (4 * C₁ + C₂) * (B ^ 2 * ∫ p : ℂ × ℂ, ‖S p.1 p.2‖ ^ 2) +
      (4 * C₁ + C₂ * (4 * C₁)) * ∫ p : ℂ × ℂ,
        (B ^ 2 + d p.2 ^ 2 * fieldSize (c p.1) m p.2) * ‖x p.1 p.2‖ ^ 2 := by positivity
    linarith

end SeibergWitten.ZeroLine
