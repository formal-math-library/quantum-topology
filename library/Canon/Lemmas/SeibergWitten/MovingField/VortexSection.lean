/-
Solutions of the Seiberg-Witten equations for a large field that varies are vortex sections.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Bounds
import Canon.Lemmas.EmbeddedContact.ThickCurve.FromSection
import Canon.Lemmas.SeibergWitten.MovingField.Decay
import Canon.Lemmas.SeibergWitten.MovingField.FieldStructure
import Canon.Lemmas.SeibergWitten.MovingField.GradientBounds
import Canon.Lemmas.SeibergWitten.VortexPosition.Basic
import Canon.Lemmas.SeibergWitten.VortexPosition.TestFunctions

/-!
# Solutions for a large field are vortex sections

We consider solutions of the Seiberg-Witten equations on `ℂ × ℂ` for a large field without zeros
that varies, and assume that their mass is bounded. The part of the spinor along the vacuum is a
section of a complex line bundle. We show that it is a vortex section for the complex structure
given by the field, where the field is near the first factor.

## Main result

* `SeibergWitten.MovingField.exists_isVortexSection`: **solutions are vortex sections**.
-/

open Asymptotics Complex EmbeddedContact MeasureTheory Metric Set
open SeibergWitten.VortexPosition SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.MovingField

section Curvature

variable {κ : ℝ} {U : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}

/-- The part of the curvature that is not of type `(1, 1)` is bounded by the second part of the
spinor. -/
private theorem abs_connectionCurvature_sub_le (h : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
    (fun p => conj (s p) * t p) U A α β) (hp : p ∈ U) (hκ : 0 ≤ κ) (hm : ‖s p‖ ^ 2 + ‖t p‖ ^ 2 ≠ 0)
    (x y : ℂ × ℂ) :
    |connectionCurvature A p (fieldStructure s t p x) (fieldStructure s t p y) -
      connectionCurvature A p x y| ≤
        8 * κ * (‖firstPart s t α β p‖ * ‖secondPart s t α β p‖) * ‖x‖ * ‖y‖ := by
  have hm0 : 0 < ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := hm.symm.lt_of_le (by positivity)
  have h1 {a b c d : ℂ} (ha : ‖a‖ ≤ ‖x‖) (hb : ‖b‖ ≤ ‖y‖) (hc : ‖c‖ ≤ ‖x‖) (hd : ‖d‖ ≤ ‖y‖) :
      ‖a * b - c * d‖ ≤ 2 * (‖x‖ * ‖y‖) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have := mul_le_mul ha hb (norm_nonneg b) (norm_nonneg x)
    have := mul_le_mul hc hd (norm_nonneg d) (norm_nonneg x)
    linarith
  have x1 := norm_fst_le x
  have x2 := norm_snd_le x
  have y1 := norm_fst_le y
  have y2 := norm_snd_le y
  have h2 : ‖s p ^ 2 * (x.1 * y.2 - x.2 * y.1) +
      s p * t p * (x.1 * conj y.1 - conj x.1 * y.1 + x.2 * conj y.2 - conj x.2 * y.2) +
      t p ^ 2 * (conj x.1 * conj y.2 - conj x.2 * conj y.1)‖ ≤
        4 * (‖s p‖ ^ 2 + ‖t p‖ ^ 2) * (‖x‖ * ‖y‖) := by
    have k1 := h1 x1 y2 x2 y1
    have k2 := h1 x1 ((norm_conj _).trans_le y1) ((norm_conj _).trans_le x1) y1
    have k3 := h1 x2 ((norm_conj _).trans_le y2) ((norm_conj _).trans_le x2) y2
    have k4 := h1 ((norm_conj _).trans_le x1) ((norm_conj _).trans_le y2)
      ((norm_conj _).trans_le x2) ((norm_conj _).trans_le y1)
    have k5 := norm_add_le (x.1 * conj y.1 - conj x.1 * y.1) (x.2 * conj y.2 - conj x.2 * y.2)
    rw [← add_sub_assoc] at k5
    refine (norm_add₃_le).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have k6 : ‖s p‖ * ‖t p‖ * ‖x.1 * conj y.1 - conj x.1 * y.1 + x.2 * conj y.2 - conj x.2 * y.2‖ ≤
        ‖s p‖ * ‖t p‖ * (4 * (‖x‖ * ‖y‖)) := by
      gcongr
      linarith
    have k7 := mul_le_mul_of_nonneg_left k1 (sq_nonneg ‖s p‖)
    have k8 := mul_le_mul_of_nonneg_left k4 (sq_nonneg ‖t p‖)
    have k9 : 0 ≤ (‖s p‖ - ‖t p‖) ^ 2 * (‖x‖ * ‖y‖) := by positivity
    linarith
  rw [connectionCurvature_fieldStructure_sub h hp hm, abs_mul, abs_of_nonneg hκ]
  refine (mul_le_mul_of_nonneg_left (abs_re_le_norm _) hκ).trans ?_
  rw [norm_mul, norm_div, norm_mul, norm_conj, norm_mul, norm_conj, norm_neg, norm_mul, norm_I,
    norm_real, Real.norm_of_nonneg hm0.le, RCLike.norm_ofNat, mul_one, mul_div_assoc]
  have h3 := (div_le_iff₀ hm0).2 (h2.trans_eq (by ring :
    _ = 4 * (‖x‖ * ‖y‖) * (‖s p‖ ^ 2 + ‖t p‖ ^ 2)))
  have h4 := mul_le_mul_of_nonneg_left h3 (by positivity :
    0 ≤ κ * (‖firstPart s t α β p‖ * ‖secondPart s t α β p‖))
  linarith

/-- The curvature on the two factors controls the length of the first part. -/
private theorem mul_one_sub_norm_sq_le (h : IsSolutionOn κ (fun p => ‖s p‖ ^ 2 - ‖t p‖ ^ 2)
    (fun p => conj (s p) * t p) U A α β) (hp : p ∈ U) {C : ℝ} (hC : 1 ≤ C) (hκ : 1 ≤ κ)
    (h0 : 1 ≤ C * (‖s p‖ ^ 2 + ‖t p‖ ^ 2)) (h1 : -C ≤ κ * defect s t α β p)
    (h2 : excess s t α β A κ p ≤ C * √κ) (ht : 20 * ‖t p‖ ≤ ‖s p‖) :
    0 ≤ 2 * C * √κ - connectionCurvature A p (1, 0) (fieldStructure s t p (1, 0)) -
        connectionCurvature A p (0, 1) (fieldStructure s t p (0, 1)) ∧
      2 * κ * (1 - ‖firstPart s t α β p‖ ^ 2) ≤ 4 * C * (2 * C * √κ -
        connectionCurvature A p (1, 0) (fieldStructure s t p (1, 0)) -
          connectionCurvature A p (0, 1) (fieldStructure s t p (0, 1))) := by
  have hm0 : 0 < ‖s p‖ ^ 2 + ‖t p‖ ^ 2 := by
    by_contra! h
    nlinarith
  have h3 := connectionCurvature_fieldStructure_add h hp hm0.ne'
  have h4 := defect_eq (s := s) (t := t) (α := α) (β := β) hm0.ne'
  set m := ‖s p‖ ^ 2 + ‖t p‖ ^ 2
  set F := connectionCurvature A p (1, 0) (fieldStructure s t p (1, 0)) +
    connectionCurvature A p (0, 1) (fieldStructure s t p (0, 1))
  set P := κ * defect s t α β p with hP
  set Q := κ * ‖secondPart s t α β p‖ ^ 2 / m with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hs1 : 1 ≤ √κ := Real.one_le_sqrt.2 hκ
  have h5 : |antiSelfDual A p 1| ≤ C * √κ + P := by
    refine (Real.abs_le_sqrt ?_).trans (tsub_le_iff_right.1 h2)
    have := Finset.single_le_sum (f := fun k => antiSelfDual A p k ^ 2) (fun k _ => sq_nonneg _)
      (Finset.mem_univ 1)
    linarith
  have h6 : |2 * (conj (s p) * t p).im * antiSelfDual A p 1| ≤ m / 10 * (C * √κ + P) := by
    rw [abs_mul, abs_mul, abs_two]
    have k1 := abs_im_le_norm (conj (s p) * t p)
    rw [norm_mul, norm_conj] at k1
    have k2 : ‖s p‖ * (20 * ‖t p‖) ≤ ‖s p‖ * ‖s p‖ := by gcongr
    gcongr
    nlinarith [sq_nonneg ‖t p‖]
  have h7 : m * F = -(m * (P + 2 * Q)) - 2 * (conj (s p) * t p).im * antiSelfDual A p 1 := by
    rw [h3, hQ, hP]
    field_simp
  have h8 : m * (P + 2 * Q - (C * √κ + P) / 10) ≤ m * -F := by
    linarith [le_abs_self (2 * (conj (s p) * t p).im * antiSelfDual A p 1),
      neg_abs_le (2 * (conj (s p) * t p).im * antiSelfDual A p 1)]
  have h9 := le_of_mul_le_mul_left h8 hm0
  have h10 : m * (κ * (1 - ‖firstPart s t α β p‖ ^ 2)) = P + Q := by
    rw [hQ, hP, h4]
    ring
  have h11 : κ * (1 - ‖firstPart s t α β p‖ ^ 2) ≤ C * (P + C + Q) := by
    refine le_of_mul_le_mul_left (h10.trans_le ?_) hm0
    have : 0 ≤ (C * m - 1) * (P + C + Q) := mul_nonneg (by linarith) (by linarith)
    linarith
  have h12 : P + C + Q ≤ 2 * (2 * C * √κ - F) := by nlinarith
  have h13 := mul_le_mul_of_nonneg_left h12 (zero_le_one.trans hC)
  constructor <;> linarith

/-- A covariant derivative is bounded by its values on the basis. -/
theorem norm_covariantDeriv_apply_le (A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ) (η : ℂ × ℂ → ℂ)
    (p z : ℂ × ℂ) : ‖covariantDeriv A η p z‖ ≤ (∑ i, ‖covariantDeriv A η p (axis i)‖) * ‖z‖ := by
  have h1 : covariantDeriv A η p z = z.1.re * covariantDeriv A η p (axis 0) +
      z.1.im * covariantDeriv A η p (axis 1) + z.2.re * covariantDeriv A η p (axis 2) +
        z.2.im * covariantDeriv A η p (axis 3) := by
    have h1 : z = z.1.re • axis 0 + z.1.im • axis 1 + z.2.re • axis 2 + z.2.im • axis 3 := by
      ext <;> simp [axis]
    conv_lhs => rw [h1]
    simp only [covariantDeriv, map_add, map_smul, real_smul, smul_eq_mul, ofReal_add, ofReal_mul]
    ring
  have h2 {a : ℝ} (ha : |a| ≤ ‖z‖) (i : Fin 4) :
      ‖a * covariantDeriv A η p (axis i)‖ ≤ ‖covariantDeriv A η p (axis i)‖ * ‖z‖ := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, mul_comm]
    gcongr
  rw [h1, Fin.sum_univ_four, add_mul, add_mul, add_mul]
  exact norm_add₄_le.trans (add_le_add (add_le_add (add_le_add
    (h2 ((abs_re_le_norm _).trans (norm_fst_le z)) 0)
    (h2 ((abs_im_le_norm _).trans (norm_fst_le z)) 1))
    (h2 ((abs_re_le_norm _).trans (norm_snd_le z)) 2))
    (h2 ((abs_im_le_norm _).trans (norm_snd_le z)) 3))

end Curvature

variable {D K : ℝ}

variable (D K) in
/-- The sizes of the terms in the equations. -/
private theorem exists_sizes : ∃ C : ℝ, 1 ≤ C ∧ ∀ (S : BoundedSolution D K), ∀ p ∈ S.domain,
    1 ≤ C * (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2) ∧ S.κ * ‖S.second p‖ ^ 2 ≤ C ∧
      -C ≤ S.κ * defect S.s S.t S.α S.β p ∧ excess S.s S.t S.α S.β S.A S.κ p ≤ C * √S.κ ∧
      (∀ i j, |curvature S.A i j p| ≤ C * S.κ) ∧
      ∀ z, ‖covariantDeriv S.A S.first p z‖ ≤ C * √S.κ * ‖z‖ := by
  choose c hc using fun i => isBigO_principal.1
    (BoundedSolution.isBigO_covariantDeriv_first (D := D) (K := K) i)
  obtain ⟨N, hN, hKN⟩ : ∃ N : ℝ, 1 ≤ N ∧ 2 * D ^ 2 + |K| + 1 ≤ N :=
    ⟨_, by linarith [abs_nonneg K, sq_nonneg D], le_rfl⟩
  refine ⟨|D| + |K| * N + 4 * N + (∑ i, |c i|) * (2 * N), by
    have : 0 ≤ |D| + |K| * N + (∑ i, |c i|) * (2 * N) := by positivity
    linarith, fun S p hp => ?_⟩
  have hκ := S.one_le
  have hκ0 := zero_lt_one.trans_le hκ
  have hK := S.nonneg hp
  have hs1 : 1 ≤ √S.κ := Real.one_le_sqrt.2 hκ
  have hs2 := Real.mul_self_sqrt hκ0.le
  have h0 := S.isBoundedAt p hp
  have h1 := S.isVacuumOn.one_le p hp
  have h2 := S.isVacuumOn.norm_sq_le hp
  obtain ⟨h3, h4⟩ := S.size_bounds hp
  have h5 : S.size p ≤ N := (S.size_le hp).trans (by linarith [le_abs_self K])
  have h6 : K * S.size p ≤ |K| * N :=
    mul_le_mul (le_abs_self K) h5 (S.size_nonneg hp) (abs_nonneg K)
  have h7 : -K ≤ S.κ * defect S.s S.t S.α S.β p := by
    have := mul_nonneg hκ0.le h0.defect_nonneg
    rw [mul_add, mul_div_cancel₀ _ hκ0.ne'] at this
    linarith
  have h8 : 0 ≤ (∑ i, |c i|) * (2 * N) := by positivity
  have h9 : |K| ≤ |K| * N := le_mul_of_one_le_right (abs_nonneg K) hN
  have hD := abs_nonneg D
  rw [abs_of_nonneg hK] at *
  refine ⟨?_, by linarith, by linarith, h0.excess_le.trans (by gcongr; linarith), fun i j => ?_,
    fun z => ?_⟩
  · exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self D]) (by positivity))
  · have k1 : √(1 + ∑ k, antiSelfDual S.A p k ^ 2) =
        excess S.s S.t S.α S.β S.A S.κ p + S.κ * defect S.s S.t S.α S.β p := by
      rw [excess, sub_add_cancel]
    have k2 : ‖S.α p‖ ^ 2 + ‖S.β p‖ ^ 2 = ‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2 - defect S.s S.t S.α S.β p := by
      rw [defect, sub_sub_cancel]
    have k3 := h0.excess_le
    have k4 : K * √S.κ ≤ K * S.κ := by
      gcongr
      nlinarith
    refine (abs_curvature_le S.isSolutionOn hp hκ0.le i j).trans ?_
    rw [k1, k2]
    have k5 : S.κ * (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2) ≤ S.κ * (2 * D ^ 2) := by gcongr
    calc _ ≤ (K + 4 * D ^ 2) * S.κ := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [sq_nonneg D]) hκ0.le
  · have k1 : S.slope p ≤ 2 * N * √S.κ := by
      have : √(gradientSq S.A S.α p + gradientSq S.A S.β p) ≤ N * √S.κ := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ0.le]
        calc _ ≤ K * S.κ * S.size p := h4
          _ ≤ N * S.κ * N := mul_le_mul (mul_le_mul_of_nonneg_right
            (by linarith [sq_nonneg D]) hκ0.le) h5 (S.size_nonneg hp) (by positivity)
          _ = _ := by ring
      rw [BoundedSolution.slope]
      nlinarith
    have k2 (i) : ‖covariantDeriv S.A S.first p (axis i)‖ ≤ |c i| * (2 * N * √S.κ) := by
      have k3 : 0 ≤ S.slope p := add_nonneg (Real.sqrt_nonneg _) zero_le_one
      refine (hc i (S, p) hp).trans (mul_le_mul (le_abs_self _) ?_ (norm_nonneg _) (abs_nonneg _))
      rwa [Real.norm_of_nonneg k3]
    refine (norm_covariantDeriv_apply_le _ _ _ _).trans (mul_le_mul_of_nonneg_right
      ((Finset.sum_le_sum fun i _ => k2 i).trans ?_) (norm_nonneg z))
    rw [← Finset.sum_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

variable (D K) in
/-- Solutions of the expected size are vortex sections. -/
private theorem exists_isVortexSection_first : ∃ C : ℝ, 0 < C ∧ ∀ M, C ≤ M →
    ∀ S : BoundedSolution D K, C ≤ S.κ → (∀ p ∈ S.domain, 20 * ‖S.t p‖ ≤ ‖S.s p‖) →
      IsVortexSection (fieldStructure S.s S.t) M (2 * S.κ) S.domain S.first S.A := by
  obtain ⟨C, hC, h1⟩ := exists_sizes D K
  obtain ⟨C₁, hC₁, h2⟩ := exists_norm_covariantDeriv_firstPart_sub_le D K
  obtain ⟨C₂, hC₂, h3⟩ := exists_le_exp D K
  have hCC : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hC₂₂ : 0 ≤ C₂ ^ 2 := sq_nonneg C₂
  refine ⟨20 * C ^ 2 + C₁ + 16 * C₂ ^ 2 + 8 * C₂, by positivity, fun M hM S hκ ht => ?_⟩
  have hκ0 : 0 < S.κ := zero_lt_one.trans_le S.one_le
  have hM0 : 0 < M := by linarith
  have hs1 : 1 ≤ √S.κ := Real.one_le_sqrt.2 S.one_le
  have hs2 : √S.κ ≤ √(2 * S.κ) := Real.sqrt_le_sqrt (by linarith)
  have hu2 (p) (hp : p ∈ S.domain) : ‖S.first p‖ ≤ 2 := by
    obtain ⟨k1, -, k2, -⟩ := h1 S p hp
    have hm := S.isVacuumOn.norm_sq_pos hp
    rw [defect_eq hm.ne'] at k2
    have k3 : 0 ≤ ‖S.second p‖ ^ 2 / (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2) := by positivity
    refine le_of_sq_le_sq ?_ zero_le_two
    by_contra! k4
    have k5 : S.κ * ((‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2) * 3) ≤ C := by
      nlinarith [mul_nonneg hκ0.le k3, mul_pos hκ0 hm]
    have k6 : S.κ * 3 ≤ C * C := by nlinarith
    nlinarith
  refine ⟨S.contDiffOn_first, S.isSolutionOn.contDiffOn_form, hu2, fun p hp x => ?_,
    fun p hp x => ?_, fun p hp x y => ?_, fun p hp x => ?_, fun p hp x y => ?_, fun p hp => ?_,
    fun p hp hw => ?_⟩
  · obtain ⟨-, -, -, -, -, k1⟩ := h1 S p hp
    refine (k1 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
    gcongr
    linarith
  · refine (h2 S.one_le S.isVacuumOn S.isSolutionOn hp (S.isBoundedAt p hp) x).trans ?_
    gcongr
    linarith
  · obtain ⟨-, -, -, -, k1, -⟩ := h1 S p hp
    refine (abs_connectionCurvature_le k1 x y).trans ?_
    have k2 : 12 * (C * S.κ) ≤ M * (2 * S.κ) := by nlinarith
    gcongr
  · obtain ⟨-, -, -, k1, -⟩ := h1 S p hp
    have k2 := two_mul_connectionCurvature_le S.isSolutionOn hp hκ0.le (S.norm_sq_ne_zero hp) x
    have k3 : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le x) 2
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le x) 2
      linarith
    have k4 : excess S.s S.t S.α S.β S.A S.κ p * (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) ≤
        C * √S.κ * (2 * ‖x‖ ^ 2) :=
      (mul_le_mul_of_nonneg_right k1 (by positivity)).trans (by gcongr)
    have k5 : C * √S.κ * ‖x‖ ^ 2 ≤ M * √(2 * S.κ) * ‖x‖ ^ 2 := by gcongr; linarith
    linarith
  · obtain ⟨-, k1, -⟩ := h1 S p hp
    refine (abs_connectionCurvature_sub_le S.isSolutionOn hp hκ0.le (S.norm_sq_ne_zero hp)
      x y).trans ?_
    have k2 : √S.κ * ‖S.second p‖ ≤ C := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hκ0.le]
      exact k1.trans hCC
    have k3 : 8 * S.κ * (‖S.first p‖ * ‖S.second p‖) ≤ M * √(2 * S.κ) := by
      calc _ ≤ 8 * S.κ * (2 * ‖S.second p‖) := by gcongr; exact hu2 p hp
        _ = 16 * √S.κ * (√S.κ * ‖S.second p‖) := by
          nth_rewrite 1 [← Real.mul_self_sqrt hκ0.le]
          ring
        _ ≤ 16 * √S.κ * C := by gcongr
        _ = 16 * C * √S.κ := by ring
        _ ≤ M * √(2 * S.κ) := by gcongr; linarith
    gcongr
  · obtain ⟨k1, -, k2, k3, -⟩ := h1 S p hp
    obtain ⟨k4, k5⟩ := mul_one_sub_norm_sq_le S.isSolutionOn hp hC S.one_le k1 k2 k3 (ht p hp)
    have k6 : 2 * C * √S.κ ≤ M * √(2 * S.κ) := by gcongr; linarith
    refine k5.trans (mul_le_mul (by linarith) ?_ k4 hM0.le)
    gcongr
  · by_contra! k1
    have k2 := (h3 S.κ (by linarith) S.isVacuumOn S.isSolutionOn S.isBoundedAt (by positivity) hp
      k1).1
    have k3 : √(2 * S.κ) ≤ 2 * √S.κ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ0.le]
      linarith
    have k4 : 8 * C₂ ≤ √S.κ * (M / √(2 * S.κ)) / C₂ := by
      rw [le_div_iff₀ hC₂, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ ≤ 8 * C₂ * C₂ * (2 * √S.κ) := by gcongr
        _ = √S.κ * (16 * C₂ ^ 2) := by ring
        _ ≤ _ := by gcongr; linarith
    have k5 : C₂ * Real.exp (-(√S.κ * (M / √(2 * S.κ)) / C₂)) ≤ 1 / 8 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith [Real.add_one_le_exp (√S.κ * (M / √(2 * S.κ)) / C₂)]
    have k6 : C₂ * (1 / S.κ) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_iff₀ hκ0]
      linarith
    linarith

variable (D K) in
/-- The torsion of a solution of the expected size is small. -/
private theorem exists_hasSmallTorsion_first : ∃ C : ℝ, 0 < C ∧ ∀ M, C ≤ M →
    ∀ S : BoundedSolution D K, C ≤ S.κ →
      HasSmallTorsion (fieldStructure S.s S.t) M (2 * S.κ) S.domain S.first S.A := by
  obtain ⟨C, hC, h1⟩ := exists_sizes D K
  obtain ⟨C₁, hC₁, h2⟩ := exists_le_exp D K
  obtain ⟨C₂, hC₂, h3⟩ := exists_abs_integral_le D K
  refine ⟨2 * C ^ 2 + 12 * C₁ + 2 * C₂, by positivity, fun M hM S hκ => ?_⟩
  have hκ0 : 0 < S.κ := zero_lt_one.trans_le S.one_le
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) hM
  have hn (p) (hp : p ∈ S.domain) : 0 ≤ 1 - ‖S.first p‖ ^ 2 + M / (2 * S.κ) := by
    obtain ⟨k1, -, k2, -⟩ := h1 S p hp
    have hm := S.isVacuumOn.norm_sq_pos hp
    rw [defect_eq hm.ne'] at k2
    have k3 : 0 ≤ S.κ * (‖S.second p‖ ^ 2 / (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2)) := by positivity
    have k4 : C ^ 2 / S.κ ≤ M / (2 * S.κ) := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]
      nlinarith
    have k5 : -C ≤ (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2) * (S.κ * (1 - ‖S.first p‖ ^ 2)) := by linarith
    have k6 : 0 ≤ S.κ * (1 - ‖S.first p‖ ^ 2) + C ^ 2 := by
      by_contra! k7
      nlinarith
    rw [← mul_div_cancel_left₀ (1 - ‖S.first p‖ ^ 2) hκ0.ne']
    refine le_trans ?_ (add_le_add_right k4 _)
    rw [← add_div]
    positivity
  refine ⟨hn, fun p a ha hp hw => ?_, fun g hg hc hV x y => ?_⟩
  · obtain ⟨k1, k2⟩ := h2 S.κ (by linarith [sq_nonneg C]) S.isVacuumOn S.isSolutionOn S.isBoundedAt
      ha hp fun q hq => by linarith [hw q hq]
    have k3 : √(2 * S.κ) ≤ 2 * √S.κ := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hκ0.le]
      linarith
    have k4 : Real.exp (-(√S.κ * a / C₁)) ≤ Real.exp (-(√(2 * S.κ) * a / M)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_div_iff₀ hM0 hC₁]
      calc _ ≤ 2 * √S.κ * a * C₁ := by gcongr
        _ = √S.κ * a * (2 * C₁) := by ring
        _ ≤ _ := by gcongr; linarith [sq_nonneg C]
    have k5 := mul_le_mul_of_nonneg_left k4 hC₁.le
    have k6 : 12 * C₁ * Real.exp (-(√(2 * S.κ) * a / M)) ≤
        M * Real.exp (-(√(2 * S.κ) * a / M)) := by
      gcongr
      linarith [sq_nonneg C]
    refine ⟨k1.trans ?_, fun x y => (abs_connectionCurvature_le k2 x y).trans ?_⟩
    · have k7 : C₁ * (1 / S.κ) ≤ M * (1 / (2 * S.κ)) := by
        rw [mul_one_div, mul_one_div, div_le_div_iff₀ hκ0 (by positivity)]
        nlinarith
      have := Real.exp_pos (-(√(2 * S.κ) * a / M))
      nlinarith
    · have k7 : 12 * (C₁ * (S.κ * Real.exp (-(√S.κ * a / C₁)) + 1)) ≤
          M * (2 * S.κ * Real.exp (-(√(2 * S.κ) * a / M)) + 1) := by
        have := mul_le_mul_of_nonneg_left k5 hκ0.le
        have := mul_le_mul_of_nonneg_left k6 hκ0.le
        have : 0 ≤ M * (S.κ * Real.exp (-(√(2 * S.κ) * a / M))) := by positivity
        linarith [sq_nonneg C]
      gcongr
  · refine (h3 S.κ (by linarith [sq_nonneg C]) S.isVacuumOn S.isSolutionOn S.isBoundedAt hg hc hV
      x y).trans ?_
    have k1 (c : ℝ) : ContinuousOn (fun p => 1 - ‖S.first p‖ ^ 2 + c) (tsupport g) :=
      (continuousOn_const.sub ((S.contDiffOn_first.continuousOn.mono hV).norm.pow 2)).add
        continuousOn_const
    have k2 : C₂ / S.κ ≤ M / (2 * S.κ) := by
      rw [div_le_div_iff₀ hκ0 (by positivity)]
      nlinarith
    have k3 := integral_mono (integrable_add_mul hg hc (k1 (C₂ / S.κ)))
      (integrable_add_mul hg hc (k1 (M / (2 * S.κ)))) fun p => by dsimp only; gcongr
    have k4 : 0 ≤ ∫ p, (|g p| + (‖fderiv ℝ g p‖ + ‖fderiv ℝ (fderiv ℝ g) p‖) *
        (1 - ‖S.first p‖ ^ 2 + M / (2 * S.κ))) := integral_nonneg fun p => by
      by_cases hp : p ∈ tsupport g
      · have := hn p (hV hp)
        positivity
      · exact (abs_add_mul_eq_zero hp _).ge
    refine (mul_le_mul_of_nonneg_left k3 (by positivity)).trans
      (mul_le_mul_of_nonneg_right ?_ k4)
    gcongr
    linarith [sq_nonneg C]

variable (D K) in
/-- The trace of the curvature of a solution of the expected size. -/
private theorem exists_hasVortexTrace_first {L : ℝ} (hL : 1 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ M, C ≤ M →
    ∀ S : BoundedSolution D K, (∀ p ∈ S.domain, (∀ x, ‖x‖ ≤ L * ‖fieldFrame S.s S.t p x‖ ∧
      ‖fieldFrame S.s S.t p x‖ ≤ L * ‖x‖) ∧ ∀ q ∈ S.domain,
        ‖fieldFrame S.s S.t p - fieldFrame S.s S.t q‖ ≤ L * ‖p - q‖) →
      HasVortexTrace (fieldFrame S.s S.t) M (2 * S.κ) S.domain S.first S.A := by
  obtain ⟨C, hC, h1⟩ := exists_sizes D K
  refine ⟨L + C ^ 3 + 24 * C * L ^ 2, by positivity, fun M hM S h p hp => ?_⟩
  have k0 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  have k1 : 0 ≤ C * L ^ 2 := by positivity
  have hκ0 : 0 < S.κ := zero_lt_one.trans_le S.one_le
  refine ⟨fun x => ⟨((h p hp).1 x).1.trans (by gcongr; linarith),
    ((h p hp).1 x).2.trans (by gcongr; linarith)⟩, fun q hq => ?_⟩
  obtain ⟨k2, k3, -, -, k4, -⟩ := h1 S q hq
  have hm := S.isVacuumOn.norm_sq_pos hq
  have k5 (x y : ℂ × ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
      |connectionCurvature S.A q (fieldFrame S.s S.t p x) (fieldFrame S.s S.t p y) -
        connectionCurvature S.A q (fieldFrame S.s S.t q x) (fieldFrame S.s S.t q y)| ≤
          24 * C * L ^ 2 * (S.κ * ‖q - p‖) := by
    have e1 : connectionCurvature S.A q (fieldFrame S.s S.t p x) (fieldFrame S.s S.t p y) -
        connectionCurvature S.A q (fieldFrame S.s S.t q x) (fieldFrame S.s S.t q y) =
        connectionCurvature S.A q ((fieldFrame S.s S.t p - fieldFrame S.s S.t q) x)
          (fieldFrame S.s S.t p y) + connectionCurvature S.A q (fieldFrame S.s S.t q x)
            ((fieldFrame S.s S.t p - fieldFrame S.s S.t q) y) := by
      simp only [connectionCurvature, sub_apply, map_sub]
      ring
    have e2 (z : ℂ × ℂ) (hz : ‖z‖ = 1) :
        ‖(fieldFrame S.s S.t p - fieldFrame S.s S.t q) z‖ ≤ L * ‖q - p‖ := by
      have := (fieldFrame S.s S.t p - fieldFrame S.s S.t q).le_of_opNorm_le ((h p hp).2 q hq) z
      rwa [hz, mul_one, norm_sub_rev] at this
    have e3 (z : ℂ × ℂ) (hz : ‖z‖ = 1) (q) (hq : q ∈ S.domain) : ‖fieldFrame S.s S.t q z‖ ≤ L := by
      have := ((h q hq).1 z).2
      rwa [hz, mul_one] at this
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add (abs_connectionCurvature_le k4 _ _)
      (abs_connectionCurvature_le k4 _ _)).trans ?_)
    calc _ ≤ 12 * (C * S.κ) * (L * ‖q - p‖) * L + 12 * (C * S.κ) * L * (L * ‖q - p‖) := by
          gcongr
          exacts [e2 x hx, e3 y hy p hp, e3 x hx q hq, e2 y hy]
      _ = _ := by ring
  have k6 := connectionCurvature_fieldFrame_add S.isSolutionOn hq hm.ne'
  have k7 : S.κ * (‖S.second q‖ ^ 2 / (‖S.s q‖ ^ 2 + ‖S.t q‖ ^ 2) ^ 2) ≤ C ^ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have := one_le_pow₀ (n := 2) k2
    calc _ ≤ C * 1 := by linarith
      _ ≤ C * (C * (‖S.s q‖ ^ 2 + ‖S.t q‖ ^ 2)) ^ 2 := by gcongr
      _ = _ := by ring
  have k8 : 0 ≤ S.κ * (‖S.second q‖ ^ 2 / (‖S.s q‖ ^ 2 + ‖S.t q‖ ^ 2) ^ 2) := by positivity
  have k9 := abs_le.1 (k5 (1, 0) (I, 0) (by simp) (by simp))
  have k10 := abs_le.1 (k5 (0, 1) (0, I) (by simp) (by simp))
  have k11 : C ^ 3 ≤ M * √(2 * S.κ) := by
    have := Real.one_le_sqrt.2 (by linarith [S.one_le] : 1 ≤ 2 * S.κ)
    nlinarith
  have k12 : 24 * C * L ^ 2 * (S.κ * ‖q - p‖) ≤ M * (S.κ * ‖q - p‖) := by gcongr; linarith
  rw [mul_div_cancel_left₀ _ two_ne_zero, abs_le]
  constructor <;> linarith

variable (D K) in
/-- The two-form of the zeros is bounded by the defect. -/
private theorem exists_norm_windingForm_le (M : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ S : BoundedSolution D K, C ≤ S.κ →
      IsVortexSection (fieldStructure S.s S.t) M (2 * S.κ) S.domain S.first S.A →
        ∀ p ∈ S.domain, ‖windingForm S.first S.A p‖ ≤ C * (S.κ * |defect S.s S.t S.α S.β p|) := by
  obtain ⟨C, hC, h1⟩ := exists_sizes D K
  have hC3 : 1 ≤ C ^ 3 := one_le_pow₀ hC
  refine ⟨8 * C ^ 3 + (32 * M ^ 2 + |M|) * (16 * C), by positivity, fun S hκ hu p hp => ?_⟩
  have h2 : 0 ≤ (32 * M ^ 2 + |M|) * (16 * C) := by positivity
  have hκ0 : 0 < S.κ := zero_lt_one.trans_le S.one_le
  have hU := S.isVacuumOn.isOpen
  rcases le_or_gt (3 / 4) (‖S.first p‖ ^ 2) with k1 | k1
  · rw [windingForm_eq_zero hU hu.contDiffOn hu.contDiffOn_form hp k1, norm_zero]
    positivity
  obtain ⟨k2, k3, -⟩ := h1 S p hp
  have hm := S.isVacuumOn.norm_sq_pos hp
  have k4 : 1 ≤ 8 * C * |defect S.s S.t S.α S.β p| := by
    have k5 : 8 * C ^ 2 * ‖S.second p‖ ^ 2 ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < C)
      calc _ = 8 * C ^ 3 * ‖S.second p‖ ^ 2 := by ring
        _ ≤ S.κ * ‖S.second p‖ ^ 2 := by gcongr; linarith
        _ ≤ _ := by linarith
    have k6 : C * (‖S.second p‖ ^ 2 / (‖S.s p‖ ^ 2 + ‖S.t p‖ ^ 2)) ≤
        C ^ 2 * ‖S.second p‖ ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hm]
      nlinarith [mul_nonneg (zero_le_one.trans hC) (sq_nonneg ‖S.second p‖)]
    have k7 := mul_le_mul_of_nonneg_left (le_abs_self (defect S.s S.t S.α S.β p))
      (zero_le_one.trans hC)
    rw [defect_eq hm.ne'] at k7 ⊢
    nlinarith
  refine (hu.norm_windingForm_le hU (by positivity) hp).trans ?_
  calc _ ≤ (32 * M ^ 2 + |M|) * (2 * S.κ) * 1 := by
        rw [mul_one]
        gcongr
        exact le_abs_self M
    _ ≤ (32 * M ^ 2 + |M|) * (2 * S.κ) * (8 * C * |defect S.s S.t S.α S.β p|) := by gcongr
    _ = (32 * M ^ 2 + |M|) * (16 * C) * (S.κ * |defect S.s S.t S.α S.β p|) := by ring
    _ ≤ _ := by gcongr; linarith

/-- **Solutions for a field that varies** are vortex sections, where the field is near the first
factor. -/
theorem exists_isVortexSection (D : ℝ) {r : ℝ} (hr : 0 < r) : ∃ K : ℝ, 0 < K ∧ ∀ κ, K ≤ κ →
    ∀ {U V : Set (ℂ × ℂ)} {s t α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ},
      IsThickSolution s t α β A D κ U → IsOpen V → Bornology.IsBounded V →
      (∀ p ∈ V, closedBall p r ⊆ U) → (∀ p ∈ V, 20 * ‖t p‖ ≤ ‖s p‖) →
      let J := fieldStructure s t
      let u := firstPart s t α β
      IsNearlyStandard J K V ∧ IsVortexSection J K (2 * κ) V u A ∧
        HasSmallTorsion J K (2 * κ) V u A ∧ HasVortexTrace (fieldFrame s t) K (2 * κ) V u A ∧
          ∫ p in V, ‖windingForm u A p‖ ≤ K := by
  obtain ⟨K, hK, h0⟩ := exists_isBoundedAt D hr
  obtain ⟨C₁, hC₁, h1⟩ := exists_isNearlyStandard D hr
  obtain ⟨C₂, hC₂, h2⟩ := exists_isVortexSection_first D K
  obtain ⟨C₃, hC₃, h3⟩ := exists_hasSmallTorsion_first D K
  obtain ⟨L, hL, h4⟩ := exists_norm_fieldFrame_sub_le D hr
  obtain ⟨C₄, hC₄, h5⟩ := exists_hasVortexTrace_first D K hL
  obtain ⟨C₅, hC₅, h6⟩ := exists_norm_windingForm_le D K C₂
  have hD : 0 ≤ C₅ * |D| := by positivity
  refine ⟨1 + K + C₁ + C₂ + C₃ + C₄ + C₅ + C₅ * |D|, by positivity,
    fun κ hκ {U V s t α β A} h hV hVb hVU ht => ?_⟩
  have hVU' : closure V ⊆ U := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp r hr
    exact hVU q hq hpq.le
  have hVU₁ := subset_closure.trans hVU'
  let S : BoundedSolution D K := ⟨κ, V, s, t, α, β, A, by linarith, ⟨hV,
    h.isVacuumOn.contDiffOn_fst.mono hVU₁, h.isVacuumOn.contDiffOn_snd.mono hVU₁,
    fun p hp => h.isVacuumOn.one_le p (hVU₁ hp),
    fun p hp => h.isVacuumOn.norm_iteratedFDeriv_le p (hVU₁ hp)⟩,
    ⟨h.isSolutionOn.contDiffOn_form.mono hVU₁, h.isSolutionOn.contDiffOn_first.mono hVU₁,
      h.isSolutionOn.contDiffOn_second.mono hVU₁,
      fun p hp => h.isSolutionOn.dbarAlong_fst p (hVU₁ hp),
      fun p hp => h.isSolutionOn.dbarAlong_snd p (hVU₁ hp),
      fun p hp => h.isSolutionOn.curvature_eq p (hVU₁ hp),
      fun p hp => h.isSolutionOn.trace_eq p (hVU₁ hp)⟩,
    fun p hp => h0 κ (by linarith) h (hVU p hp)⟩
  have k1 (M) (hM : C₂ ≤ M) := h2 M hM S (by change C₂ ≤ κ; linarith) ht
  refine ⟨(h1 h.isVacuumOn hVU ht).of_le (by linarith), k1 _ (by linarith),
    h3 _ (by linarith) S (by change C₃ ≤ κ; linarith), h5 _ (by linarith) S fun p hp =>
      ⟨(h4 h.isVacuumOn p (hVU p hp)).1, fun q hq => (h4 h.isVacuumOn p (hVU p hp)).2 q (hVU₁ hq)⟩,
    ?_⟩
  have k2 := h6 S (by change C₅ ≤ κ; linarith) (k1 C₂ le_rfl)
  have k3 : 0 ≤ κ := by linarith
  have k4 : IntegrableOn (fun p => κ * |defect s t α β p|) (closure V) :=
    (continuousOn_const.mul ((h.isVacuumOn.contDiffOn_defect h.isSolutionOn).continuousOn.mono
      hVU').abs).integrableOn_compact hVb.isCompact_closure
  calc _ ≤ ∫ p in V, C₅ * (κ * |defect s t α β p|) :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
          ((k4.mono_set subset_closure).const_mul C₅)
          ((ae_restrict_iff' hV.measurableSet).2 (.of_forall k2))
    _ = C₅ * ∫ p in V, κ * |defect s t α β p| := integral_const_mul _ _
    _ ≤ C₅ * ∫ p in closure V, κ * |defect s t α β p| :=
      mul_le_mul_of_nonneg_left (setIntegral_mono_set k4 (.of_forall fun p => by positivity)
        subset_closure.eventuallyLE) hC₅.le
    _ ≤ C₅ * |D| := by
      gcongr
      exact (h.integral_defect_le _ hVb.isCompact_closure hVU').trans (le_abs_self D)
    _ ≤ _ := by linarith

end SeibergWitten.MovingField
