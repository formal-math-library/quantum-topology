/-
The zero modes of a vortex.
-/
import Canon.Lemmas.AndersenKashaev.Decay
import Canon.Lemmas.SeibergWitten.PlaneVortex.Kernel
import Canon.Lemmas.SeibergWitten.PlaneVortex.Variation
import Mathlib.RingTheory.Polynomial.DegreeLT

/-!
# The zero modes of a vortex

The zero modes of a vortex `P exp u` of degree `m` are its variations in the directions of the
polynomials of degree less than `m`. So their dimension is `m`.

## Main definition

* `SeibergWitten.PlaneVortex.polynomialMode`: the variation in the direction of a polynomial.

## Main results

* `SeibergWitten.PlaneVortex.exists_norm_sq_polynomialMode_le`: the variations decay exponentially
  away from the zeros, with constants that depend on the degree only.
* `SeibergWitten.PlaneVortex.IsVortex.exists_basis_polynomialMode`: the zero modes.
-/

open Bornology Complex InnerProductSpace Laplacian MeasureTheory Polynomial
open StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {κ : ℝ} {q α u : ℂ → ℂ} {P R : ℂ[X]} {z : ℂ}

variable (κ u P R) in
/-- The variation of the vortex `P exp u` in the direction of the polynomial `R`. -/
def polynomialMode (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z,
    (R.eval z + P.eval z * variation κ P R z) * exp (u z)]

theorem contDiff_polynomialMode (hκ : 0 < κ) (hP : P.Monic) (hR : R.degree < P.degree)
    (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (polynomialMode κ u P R) := by
  have hγ := contDiff_variation hκ hP hR
  have hd (P : ℂ[X]) : ContDiff ℝ ∞ fun z => P.eval z :=
    (P.differentiable.contDiff (n := ∞)).restrict_scalars ℝ
  exact contDiff_pair (contDiff_const.mul (contDiff_wirtinger hγ).2)
    (((hd R).add ((hd P).mul hγ)).mul (contDiff_exp.comp hu))

/-- The variations solve the linearised equation. -/
theorem IsVortex.linearised_polynomialMode (h : IsVortex κ q α) (hκ : 0 < κ) (hP : P.Monic)
    (hR : R.degree < P.degree) (hu : ContDiff ℝ ∞ u) (hα : ∀ z, α z = P.eval z * exp (u z))
    (z : ℂ) : linearised κ q α (polynomialMode κ u P R) z = 0 := by
  have hγ := contDiff_variation hκ hP hR
  have hs : (√(2 * κ) : ℂ) ^ 2 = 2 * κ := by
    exact_mod_cast congrArg ofReal (Real.sq_sqrt (mul_pos two_pos hκ).le)
  have hc0 : I * √(2 * κ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  have hc : I * √(2 * κ) * (I * √(2 * κ)) = -(2 * κ) := by
    linear_combination (√(2 * κ) : ℂ) ^ 2 * I_sq - hs
  have hc2 : I * √(2 * κ) * (2 / (I * √(2 * κ))) = 2 := mul_div_cancel₀ 2 hc0
  have hγ' := contDiff_wirtinger hγ
  ext i
  fin_cases i
  · have h1 : exp (u z) * conj (exp (u z)) = Real.exp (2 * potential κ P z) := by
      rw [mul_conj', norm_exp, h.re_eq_potential hκ hP hu hα, ← ofReal_pow, ← Real.exp_nat_mul]
      simp
    have h2 : 4 * wirtinger (wirtingerBar (variation κ P R)) z = _ :=
      ((congrArg _ (LowDimensionalTopology.TwistedHodge.wirtinger_wirtingerBar_comm
        (contDiff_infty.1 hγ 2) z)).trans
          (laplacian_eq_wirtinger (contDiff_infty.1 hγ 2).contDiffAt).symm).trans
          (laplacian_variation hκ hP hR z)
    have h3 := (wirtinger_const_mul (2 / (I * √(2 * κ)))
      (hγ'.2.differentiable (by simp) z)).1
    change 2 * wirtinger (fun w => 2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) w) z +
      I * √(2 * κ) * conj (α z) * ((R.eval z + P.eval z * variation κ P R z) * exp (u z)) = 0
    rw [← h1] at h2
    refine mul_left_cancel₀ hc0 ?_
    rw [h3, hα, map_mul]
    linear_combination h2 + 2 * wirtinger (wirtingerBar (variation κ P R)) z * hc2 +
      conj (P.eval z) * conj (exp (u z)) *
        ((R.eval z + P.eval z * variation κ P R z) * exp (u z)) * hc
  · have h1 := h.two_mul_wirtingerBar hP.ne_zero hu hα z
    have h2 := hγ.differentiable (by simp) z
    have h3 (P : ℂ[X]) := P.differentiable.differentiableAt (x := z)
    have h4 := hu.differentiable (by simp) z
    have h5 := ((h3 P).restrictScalars ℝ).fun_mul h2
    change 2 * wirtingerBar (fun w => (R.eval w + P.eval w * variation κ P R w) * exp (u w)) z -
      I * q z * ((R.eval z + P.eval z * variation κ P R z) * exp (u z)) -
      I * √(2 * κ) * α z * (2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z) = 0
    rw [(wirtinger_mul (((h3 R).restrictScalars ℝ).fun_add h5) h4.cexp).2,
      (wirtinger_add ((h3 R).restrictScalars ℝ) h5).2,
      (wirtinger_mul ((h3 P).restrictScalars ℝ) h2).2, (wirtinger_exp h4).2,
      (wirtinger_of_differentiableAt (h3 P)).2, (wirtinger_of_differentiableAt (h3 R)).2, hα]
    linear_combination (R.eval z + P.eval z * variation κ P R z) * exp (u z) * h1 -
      P.eval z * exp (u z) * wirtingerBar (variation κ P R) z * hc2

/-- **The variations decay exponentially** away from the zeros, with constants that depend on the
degree only. -/
theorem exists_norm_sq_polynomialMode_le (hκ : 0 < κ) (m : ℕ) : ∃ c B : ℝ, 0 < c ∧ 0 ≤ B ∧
    ∀ {q α u : ℂ → ℂ} {P R : ℂ[X]} {K : ℝ}, IsVortex κ q α → P.Monic → P.natDegree = m →
      ContDiff ℝ ∞ u → (∀ z, α z = P.eval z * exp (u z)) → R.degree < P.degree → 0 < K →
        (∀ z, ‖R.eval z * exp (u z)‖ ≤ K) → ∀ z, ‖polynomialMode κ u P R z‖ ^ 2 ≤
          B * K ^ 2 * (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum := by
  obtain ⟨c, B, hc, hB, hle⟩ := exists_norm_sq_variation_le hκ m
  refine ⟨c, (2 / κ + 1) * B, hc, by positivity,
    fun {q α u P R K} h hP hm hu hα hR hK hRK z => ?_⟩
  have he (z : ℂ) : ‖exp (u z)‖ = Real.exp (potential κ P z) := by
    rw [norm_exp, h.re_eq_potential hκ hP hu hα]
  obtain ⟨h1, h2⟩ := hle hP hm hR hK (fun z => by simpa [he] using hRK z) z
  have h3 : ‖(2 / (I * √(2 * κ)) : ℂ)‖ ^ 2 = 2 / κ := by
    rw [norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (by positivity), norm_ofNat]
    field_simp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have h4 : ‖polynomialMode κ u P R z 0‖ ^ 2 = 2 / κ * ‖wirtingerBar (variation κ P R) z‖ ^ 2 := by
    rw [← h3, ← mul_pow, ← norm_mul]
    rfl
  have h5 : ‖polynomialMode κ u P R z 1‖ ^ 2 =
      ‖(R.eval z + P.eval z * variation κ P R z) * Real.exp (potential κ P z)‖ ^ 2 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← he, ← norm_mul]
    rfl
  rw [h4, h5]
  refine (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) h1).trans_eq (by ring)

/-- **The variations are zero modes.** -/
theorem IsVortex.polynomialMode_mem_zeroModes (h : IsVortex κ q α) (hκ : 0 < κ) (hP : P.Monic)
    (hR : R.degree < P.degree) (hu : ContDiff ℝ ∞ u) (hα : ∀ z, α z = P.eval z * exp (u z)) :
    polynomialMode κ u P R ∈ zeroModes κ q α := by
  have h1 := contDiff_polynomialMode hκ hP hR hu
  refine ⟨h1, (memLp_two_iff_integrable_sq_norm h1.continuous.aestronglyMeasurable).2 ?_,
    h.linearised_polynomialMode hκ hP hR hu hα⟩
  obtain ⟨c, B, hc, hB, hle⟩ := exists_norm_sq_polynomialMode_le hκ P.natDegree
  obtain ⟨K, hK⟩ := exists_norm_eval_mul_exp_le hκ hP hR
  refine Integrable.mono' (g := fun z => B * max K 1 ^ 2 *
    (P.roots.map fun a => Real.exp (-c * ‖z - a‖)).sum) ?_
      (h1.continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  · refine Integrable.const_mul ?_ _
    induction P.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ((AndersenKashaev.integrable_exp_neg_mul_norm (volume : Measure ℂ) hc).comp_sub_right
        a).add ih
  · rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine hle h hP rfl hu hα hR (lt_max_of_lt_right one_pos) (fun z => ?_) z
    refine le_max_of_le_left ((hK z).trans_eq' ?_)
    rw [norm_mul, norm_mul, norm_exp, h.re_eq_potential hκ hP hu hα, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The variations in the directions of different polynomials are different. -/
theorem eq_zero_of_polynomialMode_eq_zero (hκ : 0 < κ) (hP : P.Monic)
    (hR : R.degree < P.degree) (h0 : polynomialMode κ u P R = 0) : R = 0 := by
  have hγ := contDiff_variation hκ hP hR
  have hc0 : I * √(2 * κ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  have h1 (z : ℂ) : R.eval z + P.eval z * variation κ P R z = 0 :=
    (mul_eq_zero.1 (congrFun (congrArg (fun x z => x z 1) h0) z)).resolve_right (exp_ne_zero _)
  have h2 (z : ℂ) : wirtingerBar (variation κ P R) z = 0 :=
    (mul_eq_zero.1 (congrFun (congrArg (fun x z => x z 0) h0) z)).resolve_left
      (div_ne_zero two_ne_zero hc0)
  have h3 : Differentiable ℂ (variation κ P R) := fun z =>
    differentiableAt_of_wirtingerBar_eq_zero (hγ.differentiable (by simp) z) (h2 z)
  obtain ⟨A, -, hA⟩ := exists_norm_variation_le hκ P.natDegree
  obtain ⟨K, hK⟩ := exists_norm_eval_mul_exp_le hκ hP hR
  have h4 (z : ℂ) : variation κ P R z = variation κ P R 0 := by
    refine h3.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨A * max K 1, ?_⟩) z 0
    rintro _ ⟨w, rfl⟩
    refine (hA hP rfl hR (lt_max_of_lt_right one_pos) (fun z => le_max_of_le_left ?_) w).1
    simpa using hK z
  have h5 : R = -variation κ P R 0 • P := Polynomial.funext fun z => by
    rw [eval_smul, smul_eq_mul, ← h4 z]
    linear_combination h1 z
  by_contra hR0
  have h6 : -variation κ P R 0 ≠ 0 := fun h6 => hR0 (by rw [h5, h6, zero_smul])
  have h7 := congrArg degree h5
  rw [degree_smul_of_smul_regular P (IsSMulRegular.of_ne_zero h6)] at h7
  exact hR.ne h7

section Basis

variable (h : IsVortex κ q α) (hκ : 0 < κ) (hP : P.Monic) (hu : ContDiff ℝ ∞ u)
  (hα : ∀ z, α z = P.eval z * exp (u z))
include h hκ hP hu hα

/-- A zero mode is determined by its polynomial. -/
private theorem eq_polynomialMode {x : ℂ → EuclideanSpace ℂ (Fin 2)} {γ : ℂ → ℂ}
    (hx : x ∈ zeroModes κ q α) (hR : R.degree < P.degree) (hγ : ContDiff ℝ ∞ γ)
    (hxγ : ∀ z, x z 1 = (R.eval z + P.eval z * γ z) * exp (u z))
    (hγx : ∀ z, 2 * wirtingerBar γ z = I * √(2 * κ) * x z 0) : x = polynomialMode κ u P R := by
  have hy := h.polynomialMode_mem_zeroModes hκ hP hR hu hα
  obtain ⟨h1, h2, h3⟩ := (zeroModes κ q α).sub_mem hx hy
  have hv := contDiff_variation hκ hP hR
  have hc0 : I * √(2 * κ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  refine sub_eq_zero.1 (funext (h.eq_zero_of_eq_mul hκ (γ := fun z => γ z + -1 * variation κ P R z)
    (hγ.add (contDiff_const.mul hv)) h1 h2 h3 (fun z => ?_) fun z => ?_))
  · change x z 1 - (R.eval z + P.eval z * variation κ P R z) * exp (u z) = _
    rw [hxγ, hα]
    ring
  · have h4 := hv.differentiable (by simp) z
    change _ = I * √(2 * κ) * (x z 0 - 2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z)
    rw [(wirtinger_add (hγ.differentiable (by simp) z) (h4.const_mul (-1))).2,
      (wirtinger_const_mul (-1) h4).2]
    linear_combination hγx z + wirtingerBar (variation κ P R) z *
      mul_div_cancel₀ (2 : ℂ) hc0

/-- The variations are complex linear in the polynomial. -/
theorem IsVortex.polynomialMode_add_smul {S : ℂ[X]} (hR : R.degree < P.degree)
    (hS : S.degree < P.degree) (c : ℂ) : polynomialMode κ u P (R + c • S) =
      polynomialMode κ u P R + c • polynomialMode κ u P S := by
  have h1 := contDiff_variation hκ hP hR
  have h2 := contDiff_variation hκ hP hS
  have hc0 : I * √(2 * κ) ≠ 0 :=
    mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne')
  refine (eq_polynomialMode h hκ hP hu hα (γ := fun z => variation κ P R z + c * variation κ P S z)
    (add_mem (h.polynomialMode_mem_zeroModes hκ hP hR hu hα)
      (Submodule.smul_mem _ c (h.polynomialMode_mem_zeroModes hκ hP hS hu hα)))
    ((degree_add_le _ _).trans_lt (max_lt hR ((degree_smul_le c S).trans_lt hS)))
    (h1.add (contDiff_const.mul h2)) (fun z => ?_) fun z => ?_).symm
  · change (R.eval z + P.eval z * variation κ P R z) * exp (u z) +
      c * ((S.eval z + P.eval z * variation κ P S z) * exp (u z)) = _
    rw [eval_add, eval_smul, smul_eq_mul]
    ring
  · change _ = I * √(2 * κ) * (2 / (I * √(2 * κ)) * wirtingerBar (variation κ P R) z +
      c * (2 / (I * √(2 * κ)) * wirtingerBar (variation κ P S) z))
    have h3 := h2.differentiable (by simp) z
    rw [(wirtinger_add (h1.differentiable (by simp) z) (h3.const_mul c)).2,
      (wirtinger_const_mul c h3).2]
    linear_combination -(wirtingerBar (variation κ P R) z + c * wirtingerBar (variation κ P S) z) *
      mul_div_cancel₀ (2 : ℂ) hc0

theorem IsVortex.polynomialMode_smul (hR : R.degree < P.degree) (c : ℂ) :
    polynomialMode κ u P (c • R) = c • polynomialMode κ u P R := by
  have h1 := h.polynomialMode_add_smul hκ hP hu hα hR hR (c - 1)
  rwa [sub_smul, sub_smul, one_smul, one_smul, add_sub_cancel, add_sub_cancel] at h1

/-- **The zero modes of a vortex** are its variations. -/
theorem IsVortex.exists_basis_polynomialMode :
    ∃ b : Module.Basis (Fin P.natDegree) ℂ (zeroModes κ q α),
      ∀ j, (b j : ℂ → EuclideanSpace ℂ (Fin 2)) = polynomialMode κ u P (X ^ (j : ℕ)) := by
  have hd (R : degreeLT ℂ P.natDegree) : (R : ℂ[X]).degree < P.degree := by
    rw [degree_eq_natDegree hP.ne_zero]
    exact mem_degreeLT.1 R.2
  let L : degreeLT ℂ P.natDegree →ₗ[ℂ] zeroModes κ q α :=
    { toFun R := ⟨polynomialMode κ u P R, h.polynomialMode_mem_zeroModes hκ hP (hd R) hu hα⟩
      map_add' R S := Subtype.ext (by
        simpa using h.polynomialMode_add_smul hκ hP hu hα (hd R) (hd S) 1)
      map_smul' c R := Subtype.ext (h.polynomialMode_smul hκ hP hu hα (hd R) c) }
  have hL : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun R hR => Subtype.ext
      (eq_zero_of_polynomialMode_eq_zero hκ hP (hd R) (congrArg Subtype.val hR)), fun x => ?_⟩
    obtain ⟨R, γ, hR, hγ, hxγ, hγx⟩ :=
      h.exists_eq_mul_exp_of_linearised_eq_zero hP hu hα x.2.1 x.2.2.2
    refine ⟨⟨R, mem_degreeLT.2 (by rwa [← degree_eq_natDegree hP.ne_zero])⟩,
      Subtype.ext (eq_polynomialMode h hκ hP hu hα x.2 hR hγ hxγ hγx).symm⟩
  refine ⟨(degreeLT.basis ℂ P.natDegree).map (.ofBijective L hL), fun j => ?_⟩
  rw [Module.Basis.map_apply, LinearEquiv.ofBijective_apply, ← degreeLT.basis_val]
  rfl

end Basis

end SeibergWitten.PlaneVortex
