import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.CuspLink
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Presentation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Commutation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.CornerImages
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Images of the cusp subgroup of the figure-eight group

The group maps onto the integers, the meridian to one and the longitude to zero. On the arc of
Riley's representations by matrices whose meridian has an eigenvalue `exp (π i θ)`, `1/3 ≤ θ ≤
1/2`, the longitude's eigenvalue runs from `-1` to `1`, so for every `q ≠ 0` some representation
kills `meridian * longitude ^ q` but not the meridian.

## Main results

* `Canon.UpperHalfSpace3.FigureEight.exists_abelianisation`
* `Canon.UpperHalfSpace3.FigureEight.exists_hom_kill`
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3.FigureEight

open EisensteinInt
open scoped QuadraticAlgebra

/-- The cusp shifts as a homomorphism of pairs. -/
def cuspShiftHom : Multiplicative (ℤ × ℤ) →* riley :=
  MonoidHom.mk' (fun v => cuspShift v.toAdd.1 v.toAdd.2) fun _ _ => cuspShift_add _ _ _ _

/-- A cusp shift is a product of powers of the meridian and the longitude. -/
theorem toGroup_cuspShift_eq (n j : ℤ) :
    toGroup (cuspShift n j) = toGroup (cuspShift 1 0) ^ n * toGroup (cuspShift 0 1) ^ j := by
  have h := map_mul cuspShiftHom (Multiplicative.ofAdd (n, 0)) (Multiplicative.ofAdd (0, j))
  have h1 := map_zpow cuspShiftHom (Multiplicative.ofAdd (1, 0)) n
  have h2 := map_zpow cuspShiftHom (Multiplicative.ofAdd (0, 1)) j
  rw [← ofAdd_zsmul] at h1 h2
  simp [cuspShiftHom] at h h1 h2
  rw [← map_zpow, ← map_zpow, ← map_mul, ← h1, ← h2]
  exact congrArg toGroup h

/-- The abelianisation: the meridian goes to one, the longitude to zero. -/
theorem exists_abelianisation :
    ∃ χ : figureEightGroup →* Multiplicative ℤ, ∀ n j : ℤ,
      χ (toGroup (cuspShift n j)) = Multiplicative.ofAdd n := by
  let P : Fin 4 → Multiplicative ℤ :=
    ![Multiplicative.ofAdd (-1), Multiplicative.ofAdd (-1), 1, 1]
  obtain ⟨χ, hχ⟩ := exists_hom_groupPairing (P := P) rfl fun c => by
    fin_cases c <;> simp [cycleRelator, cycleElt, crossing, P]
  refine ⟨χ, fun n j => ?_⟩
  have hm : χ (toGroup (cuspShift 1 0)) = Multiplicative.ofAdd 1 := by
    rw [← groupPairing_one_inv, map_inv, hχ]
    rfl
  have hl : χ (toGroup (cuspShift 0 1)) = 1 := by
    rw [← longitudeWord_groupPairing, map_longitudeWord,
      show (χ ∘ groupPairing : Fin 4 → Multiplicative ℤ) = P from funext hχ]
    simp [longitudeWord, cornerWord, P]
  rw [toGroup_cuspShift_eq, map_mul, map_zpow, map_zpow, hm, hl, _root_.one_zpow, mul_one,
    ← ofAdd_zsmul, zsmul_one, Int.cast_id]

/-- The longitude's eigenvalue on Riley's curve. -/
theorem Parameters.IsRiley.longitudeLift_apply {P : Parameters} (hP : P.IsRiley) :
    P.longitudeLift 0 0 = P.root * (P.eigen ^ 2 - P.eigen⁻¹ ^ 2) + P.eigen⁻¹ ^ 2 - 1 -
      2 * P.eigen ^ 2 + P.eigen ^ 4 := by
  have hm := hP.eigen_ne_zero
  have hu := hP.root_sq
  rw [Parameters.coefficient] at hu
  simp [hP.coe_meridianMatrix, hP.coe_secondMeridianMatrix, Parameters.longitudeLift, longitudeWord,
    cornerWord, Parameters.pairing, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two]
  grind

/-- Twice the real part of the longitude's eigenvalue on the arc, halved. -/
def arcCos (θ : ℝ) : ℝ := Real.cos (4 * Real.pi * θ) - Real.cos (2 * Real.pi * θ) - 1

/-- On the arc some matrix representation has longitude eigenvalue `exp (i arccos (arcCos θ))`. -/
theorem exists_arcRepresentation {θ : ℝ} (hθ : θ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2)) :
    ∃ ρ : figureEightGroup →* SL(2, ℂ),
      (ρ (toGroup (cuspShift 1 0)) : Matrix (Fin 2) (Fin 2) ℂ) =
          !![Complex.exp ((Real.pi * θ : ℝ) * Complex.I), 1;
            0, (Complex.exp ((Real.pi * θ : ℝ) * Complex.I))⁻¹] ∧
        ρ (toGroup (cuspShift 0 1)) 0 0 = Complex.exp (Real.arccos (arcCos θ) * Complex.I) ∧
        ρ (toGroup (cuspShift 0 1)) 1 0 = 0 := by
  set a := Real.pi * θ with ha
  set m := Complex.exp ((a : ℂ) * Complex.I) with hm'
  have hm : m ≠ 0 := Complex.exp_ne_zero _
  set k := 3 - 2 * Real.cos (2 * a) with hk
  have hm2 : m ^ 2 = Real.cos (2 * a) + Real.sin (2 * a) * Complex.I := by
    rw [hm', ← Complex.exp_nat_mul, ← mul_assoc, ← Complex.exp_ofReal_mul_I_re,
      ← Complex.exp_ofReal_mul_I_im, Complex.re_add_im]
    push_cast
    rfl
  have hm2i : m⁻¹ ^ 2 = Real.cos (2 * a) - Real.sin (2 * a) * Complex.I := by
    rw [hm', ← Complex.exp_neg, ← Complex.exp_nat_mul,
      show ((2 : ℕ) : ℂ) * -((a : ℂ) * Complex.I) = ((-(2 * a) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hcos : Real.cos (2 * a) ≤ -1 / 2 := by
    have h3 : Real.cos (2 * (Real.pi / 3)) = -1 / 2 := by
      rw [Real.cos_two_mul, Real.cos_pi_div_three]; norm_num
    rw [← h3]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
      (by rw [ha]; nlinarith [hθ.2, Real.pi_pos]) (by rw [ha]; nlinarith [hθ.1, Real.pi_pos])
  have hd : 0 ≤ k ^ 2 - 4 * k := by nlinarith
  have hs : 0 ≤ Real.sin (2 * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by rw [ha]; nlinarith [hθ.1, Real.pi_pos])
      (by rw [ha]; nlinarith [hθ.2, Real.pi_pos])
  set u : ℂ := (((k + √(k ^ 2 - 4 * k)) / 2 : ℝ) : ℂ) with hu'
  have hk' : (3 - m ^ 2 - m⁻¹ ^ 2 : ℂ) = k := by
    rw [hm2, hm2i, hk]
    push_cast
    ring
  have hu : u ^ 2 - (3 - m ^ 2 - m⁻¹ ^ 2) * u + (3 - m ^ 2 - m⁻¹ ^ 2) = 0 := by
    rw [hk', hu']
    norm_cast
    linear_combination (Real.mul_self_sqrt hd) / 4
  set P : Parameters := ⟨m, u⟩
  have hu0 : u ≠ 0 := by
    rw [hu', Complex.ofReal_ne_zero]
    nlinarith [Real.sqrt_nonneg (k ^ 2 - 4 * k)]
  have hP : P.IsRiley := ⟨hm, hu0, hu⟩
  obtain ⟨ρ, hρ⟩ := exists_hom_groupPairing (P := P.pairing) rfl
    (Parameters.cycleRelator_pairing hP)
  have hx : ρ (toGroup (cuspShift 1 0)) = P.meridianMatrix := by
    rw [← groupPairing_one_inv, map_inv, hρ]
    simp [Parameters.pairing]
  have hl : ρ (toGroup (cuspShift 0 1)) = P.longitudeLift := by
    rw [← longitudeWord_groupPairing, map_longitudeWord, Parameters.longitudeLift]
    congr 1
    funext f
    exact hρ f
  refine ⟨ρ, by rw [hx, hP.coe_meridianMatrix], ?_,
    by rw [hl, hP.longitudeLift_triangular.1]⟩
  · have h4 : Real.cos (4 * Real.pi * θ) = 2 * Real.cos (2 * a) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]; congr 1; rw [ha]; ring
    have hC : arcCos θ = 2 * Real.cos (2 * a) ^ 2 - Real.cos (2 * a) - 2 := by
      rw [arcCos, h4, show 2 * Real.pi * θ = 2 * a by rw [ha]; ring]
      ring
    have hone : arcCos θ ^ 2 + (√(k ^ 2 - 4 * k) * Real.sin (2 * a)) ^ 2 = 1 := by
      rw [mul_pow, Real.sq_sqrt hd, Real.sin_sq, hC, hk]
      ring
    have hsin : Real.sin (Real.arccos (arcCos θ)) = √(k ^ 2 - 4 * k) * Real.sin (2 * a) := by
      rw [Real.sin_arccos, ← hone, add_sub_cancel_left, Real.sqrt_sq (by positivity)]
    have hbd : |arcCos θ| ≤ 1 :=
      abs_le_one_iff_mul_self_le_one.2
          (by nlinarith [sq_nonneg (√(k ^ 2 - 4 * k) * Real.sin (2 * a))])
    rw [hl, hP.longitudeLift_apply, show P.root = u from rfl, show P.eigen = m from rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos (abs_le.1 hbd).1 (abs_le.1 hbd).2, hsin,
      show m ^ 4 = (m ^ 2) ^ 2 by ring, hm2, hm2i, hu', hC]
    have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hpy : (Real.sin (2 * a) : ℂ) ^ 2 = 1 - (Real.cos (2 * a) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sin_sq]; push_cast; rfl
    rw [hk]
    push_cast
    push_cast at hpy
    linear_combination (-(1 : ℂ)) * hpy + (Complex.sin (2 * a) ^ 2) * hI

/-- For `q ≠ 0` a homomorphism kills `meridian * longitude ^ q` but not the meridian. -/
theorem exists_hom_kill {q : ℤ} (hq : q ≠ 0) :
    ∃ f : figureEightGroup →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3),
      f (toGroup (cuspShift 1 q)) = 1 ∧ f (toGroup (cuspShift 1 0)) ≠ 1 := by
  set g : ℝ → ℝ := fun θ => Real.pi * θ + q * Real.arccos (arcCos θ) with hg
  have hgc : Continuous g := by
    unfold g arcCos
    fun_prop
  have hg0 : g (1 / 3) = Real.pi / 3 + q * Real.pi := by
    have h : arcCos (1 / 3) = -1 := by
      rw [arcCos, show 4 * Real.pi * (1 / 3) = Real.pi / 3 + Real.pi by ring,
        show 2 * Real.pi * (1 / 3) = Real.pi - Real.pi / 3 by ring, Real.cos_add_pi,
        Real.cos_pi_sub]
      ring
    rw [hg]
    simp only [h, Real.arccos_neg_one]
    ring
  have hg1 : g (1 / 2) = Real.pi / 2 := by
    have h : arcCos (1 / 2) = 1 := by
      rw [arcCos, show 4 * Real.pi * (1 / 2) = 2 * Real.pi by ring,
        show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_two_pi, Real.cos_pi]
      ring
    rw [hg]
    simp only [h, Real.arccos_one]
    ring
  obtain ⟨θ, hθ, hθg⟩ : ∃ θ ∈ Set.Icc (1 / 3 : ℝ) (1 / 2), g θ = 0 ∨ g θ = Real.pi := by
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have hq1 : (q : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
        hgc.continuousOn (show (0 : ℝ) ∈ Set.Icc (g (1 / 3)) (g (1 / 2)) by
          rw [hg0, hg1]; constructor <;> nlinarith [Real.pi_pos])
      exact ⟨θ, hθ, Or.inl h⟩
    · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hpos
      obtain ⟨θ, hθ, h⟩ := intermediate_value_Icc' (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)
        hgc.continuousOn (show Real.pi ∈ Set.Icc (g (1 / 2)) (g (1 / 3)) by
          rw [hg0, hg1]; constructor <;> nlinarith [Real.pi_pos])
      exact ⟨θ, hθ, Or.inr h⟩
  obtain ⟨ρ, hx, hl, hl10⟩ := exists_arcRepresentation hθ
  set m := Complex.exp ((Real.pi * θ : ℝ) * Complex.I) with hm
  have hm0 : m ≠ 0 := Complex.exp_ne_zero _
  have hmm : m - m⁻¹ ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    rw [hm, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.sub_im, Complex.zero_im,
      Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg] at h2
    have := Real.sin_pos_of_pos_of_lt_pi (x := Real.pi * θ)
      (by nlinarith [Real.pi_pos, hθ.1]) (by nlinarith [Real.pi_pos, hθ.2])
    linarith
  refine ⟨toIsometryEquiv.comp ρ, ?_, fun h => ?_⟩
  · set M := ρ (toGroup (cuspShift 1 q))
    have hsplit : M = ρ (toGroup (cuspShift 1 0)) * ρ (toGroup (cuspShift 0 1)) ^ q := by
      simp only [M]
      rw [toGroup_cuspShift_eq, zpow_one, map_mul, map_zpow]
    -- the triangular matrices and their corner
    let S : Subgroup SL(2, ℂ) :=
      { carrier := {A | A 1 0 = 0}
        one_mem' := by simp
        mul_mem' := fun {A B} hA hB => by
          show (A * B) 1 0 = 0
          simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
          rw [hA, hB]; ring
        inv_mem' := fun {A} hA => by
          show A⁻¹ 1 0 = 0
          rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
          simpa using hA }
    have hpow : ∀ n : ℤ, (ρ (toGroup (cuspShift 0 1)) ^ n) 1 0 = 0 ∧
        (ρ (toGroup (cuspShift 0 1)) ^ n) 0 0 =
          Complex.exp (n * Real.arccos (arcCos θ) * Complex.I) := by
      intro n
      have hS : ∀ n : ℤ, (ρ (toGroup (cuspShift 0 1)) ^ n) 1 0 = 0 := fun n =>
        S.zpow_mem (hl10 : ρ (toGroup (cuspShift 0 1)) ∈ S) n
      refine ⟨hS n, ?_⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [_root_.zpow_add_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, ih, hl, hl10, mul_zero, add_zero, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      | pred k ih =>
        have hd : ρ (toGroup (cuspShift 0 1)) 0 0 * ρ (toGroup (cuspShift 0 1)) 1 1 = 1 := by
          have := (ρ (toGroup (cuspShift 0 1))).det_coe
          rwa [Matrix.det_fin_two, hl10, mul_zero, sub_zero] at this
        rw [_root_.zpow_sub_one, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, hl10, neg_zero, mul_zero, add_zero, ih,
          eq_inv_of_mul_eq_one_right hd, hl, ← Complex.exp_neg, ← Complex.exp_add]
        congr 1
        push_cast
        ring
    have h10 : M 1 0 = 0 := by
      rw [hsplit, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        (hpow q).1, hx]
      simp
    have h00 : M 0 0 = Complex.exp (g θ * Complex.I) := by
      rw [hsplit, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        (hpow q).1, (hpow q).2, hx]
      simp [hg, hm, ← Complex.exp_add]
      congr 1
      ring
    have hcomm : Commute (ρ (toGroup (cuspShift 1 0))) M := by
      refine (Commute.map ?_ ρ)
      rw [commute_iff_eq, ← map_mul, ← map_mul, ← cuspShift_add, ← cuspShift_add, add_comm q 0]
    have hdet := M.det_coe
    rw [Matrix.det_fin_two, h10, mul_zero, sub_zero] at hdet
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ M 0 0 = s := by
      refine ⟨_, ?_, rfl⟩
      rw [h00]
      rcases hθg with h | h <;> rw [h]
      · simp
      · right; exact Complex.exp_pi_mul_I
    have h11 : M 1 1 = s := by
      rcases hs with rfl | rfl <;> rw [hs'] at hdet
      · linear_combination hdet
      · linear_combination -hdet
    have h01 : M 0 1 = 0 := by
      have h := congrArg (fun A : SL(2, ℂ) => A 0 1) hcomm.eq
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, hx, hs', h11] at h
      exact (mul_eq_zero.1 (show M 0 1 * (m - m⁻¹) = 0 by linear_combination h)).resolve_right hmm
    show toIsometryEquiv M = 1
    rcases hs with rfl | rfl
    · rw [show M = 1 from Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hs', h11, h01, h10], map_one]
    · rw [show M = -1 from Matrix.SpecialLinearGroup.ext _ _ fun i j => by
        fin_cases i <;> fin_cases j <;> simp [hs', h11, h01, h10]]
      exact (toIsometryEquiv_neg 1).trans (map_one _)
  · have h' : ∀ p : UpperHalfSpace3, ρ (toGroup (cuspShift 1 0)) • p = p := fun p =>
      congrArg (fun e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3 => e p) h
    rcases eq_one_or_eq_neg_one_of_forall_smul_eq h' with he | he <;>
      · have h1 := congrArg (fun A : SL(2, ℂ) => A 0 1) he
        simp [hx] at h1

end Canon.UpperHalfSpace3.FigureEight

end
