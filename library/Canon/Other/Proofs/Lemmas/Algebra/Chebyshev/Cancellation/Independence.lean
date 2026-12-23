import Canon.Other.Proofs.Lemmas.Algebra.Chebyshev.Cancellation.Model
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ordered monomials are independent in the family of models

As the scale of a model tends to zero after rescaling, the rows of the monomials `bʲ cᵏ` with
`j + k = D` tend to a basis of the vectors supported at the places congruent to `D` within `D`.
Varying the base point separates the powers of the first element, so the ordered monomials are
independent in the family.
-/

noncomputable section

namespace Canon.SkewCommModel

open Polynomial Finsupp

variable {A : ℂˣ} {t : ℂ}

/-- The leading rows of the monomials `b^(D-i) c^i`. -/
def leadRow (A : ℂˣ) (t : ℂ) (D : ℕ) (i : Fin (D + 1)) : ℤ →₀ ℂ :=
  row (opB 1 (gap A t) ^ (D - (i : ℕ)) * opC A t 1 (gap A t) ^ (i : ℕ)) 0

/-- If `A x = A⁻¹ y` in a complex vector space then `y = A² x`. -/
lemma eq_sq_smul_of_smul_sub_eq_zero {M : Type*} [AddCommGroup M] [Module ℂ M] {x y : M}
    (h : (A : ℂ) • x - ((A⁻¹ : ℂˣ) : ℂ) • y = 0) : y = (A : ℂ) ^ 2 • x := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  linear_combination (norm := (match_scalars <;> field_simp <;> ring)) -(A : ℂ) • h

/-- In the homogeneous model `c b = A² b c`. -/
lemma opC_mul_opB_lead (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) :
    opC A t 1 (gap A t) * opB 1 (gap A t) =
      (A : ℂ) ^ 2 • (opB 1 (gap A t) * opC A t 1 (gap A t)) := by
  have h := opB_opC_gap hA ht (1 : ℂ) 0
  simp only [mul_zero, zero_pow (two_ne_zero), zero_add, zero_mul, zero_smul] at h
  exact eq_sq_smul_of_smul_sub_eq_zero (M := RowAlg) h

/-- In the homogeneous model `cᵏ b = A^(2k) b cᵏ`. -/
lemma opC_pow_mul_opB_lead (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) (k : ℕ) :
    opC A t 1 (gap A t) ^ k * opB 1 (gap A t) =
      ((A : ℂ) ^ 2) ^ k • (opB 1 (gap A t) * opC A t 1 (gap A t) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ _ k, mul_assoc, opC_mul_opB_lead hA ht, mul_smul_comm, ← mul_assoc, ih,
      smul_mul_assoc, smul_smul, mul_assoc, ← pow_succ']

/-- The gap coefficients do not vanish. -/
lemma gap_ne_zero (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) (n : ℤ) : gap A t n ≠ 0 :=
  inv_ne_zero (mul_ne_zero (point_sub_inv_ne_zero hA ht n) (point_sub_inv_ne_zero hA ht (n - 1)))

/-- Every place of degree `D` is reached by the leading rows of degree `D`. -/
lemma e_mem_span_leadRow (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) :
    ∀ D i : ℕ, i ≤ D → e ((D : ℤ) - 2 * i) ∈ Submodule.span ℂ (Set.range (leadRow A t D)) := by
  intro D
  induction D with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    exact Submodule.subset_span ⟨0, by simp [leadRow, row_one]⟩
  | succ D ih =>
    set S := Submodule.span ℂ (Set.range (leadRow A t (D + 1))) with hS
    have hC : Submodule.span ℂ (Set.range (leadRow A t D)) ≤
        S.comap (opC A t 1 (gap A t)).unop := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine Submodule.subset_span ⟨i.succ, ?_⟩
      simp only [leadRow, Fin.val_succ, Nat.add_sub_add_right]
      rw [pow_succ (opC A t 1 (gap A t)), ← mul_assoc]
      exact row_mul _ _ _
    have hB : Submodule.span ℂ (Set.range (leadRow A t D)) ≤
        S.comap (opB 1 (gap A t)).unop := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, leadRow, ← row_mul, mul_assoc,
        opC_pow_mul_opB_lead hA ht, mul_smul_comm, ← mul_assoc, ← pow_succ, row_smul]
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.castSucc, ?_⟩)
      rw [leadRow, Fin.val_castSucc, Nat.succ_sub (Nat.lt_succ_iff.1 i.isLt)]
    have step : ∀ w : ℤ, e w ∈ Submodule.span ℂ (Set.range (leadRow A t D)) →
        e (w + 1) ∈ S ∧ e (w - 1) ∈ S := by
      intro w hw
      have hb : e (w + 1) + gap A t w • e (w - 1) ∈ S := by
        simpa [opB] using hB hw
      have hc : (((A⁻¹ : ℂˣ) : ℂ) * (point A t w)⁻¹) • e (w + 1) +
          (((A⁻¹ : ℂˣ) : ℂ) * point A t w * gap A t w) • e (w - 1) ∈ S := by
        simpa [opC, mul_assoc] using hC hw
      have hk : ((A⁻¹ : ℂˣ) : ℂ) * gap A t w * (point A t w - (point A t w)⁻¹) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (A⁻¹).ne_zero (gap_ne_zero hA ht w))
          (point_sub_inv_ne_zero hA ht w)
      have hdown : e (w - 1) ∈ S := by
        refine (Submodule.smul_mem_iff _ hk).1 ?_
        have := S.sub_mem hc (S.smul_mem (((A⁻¹ : ℂˣ) : ℂ) * (point A t w)⁻¹) hb)
        convert this using 1
        match_scalars <;> ring
      exact ⟨by simpa using S.sub_mem hb (S.smul_mem (gap A t w) hdown), hdown⟩
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with h | rfl
    · convert (step _ (ih i (by omega))).1 using 2
      push_cast; ring
    · convert (step _ (ih D le_rfl)).2 using 2
      push_cast; ring

/-- The leading rows of one degree are linearly independent. -/
lemma linearIndependent_leadRow (hA : ‖(A : ℂ)‖ = 1) (ht : 1 < ‖t‖) (D : ℕ) :
    LinearIndependent ℂ (leadRow A t D) := by
  rw [linearIndependent_iff_card_le_finrank_span]
  let g : Fin (D + 1) → (ℤ →₀ ℂ) := fun i => e ((D : ℤ) - 2 * (i : ℕ))
  have hg : LinearIndependent ℂ g :=
    (Finsupp.linearIndependent_single_one ℂ ℤ).comp (fun i : Fin (D + 1) => (D : ℤ) - 2 * (i : ℕ))
      fun i j h => Fin.ext (by simp only at h; omega)
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range (leadRow A t D))) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  rw [Set.finrank, ← finrank_span_eq_card hg]
  exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
    e_mem_span_leadRow hA ht D i (Nat.lt_succ_iff.1 i.isLt)))

/-- The parameters of the models used: a base point off the unit circle and a nonzero scale. -/
abbrev Param : Type := {t : ℝ // 1 < t} × {s : ℂ // s ≠ 0}

/-- The first element at a parameter. -/
def paramA (A : ℂˣ) (p : Param) : RowAlg := opA A (p.1.1 : ℂ)

/-- The second element at a parameter. -/
def paramB (A : ℂˣ) (p : Param) : RowAlg :=
  opB (p.2.1)⁻¹ fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n

/-- The third element at a parameter. -/
def paramC (A : ℂˣ) (p : Param) : RowAlg :=
  opC A (p.1.1 : ℂ) (p.2.1)⁻¹ fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n

/-- A family of vectors with continuous coordinates keeps them under a shift with continuous
weights. -/
lemma continuous_shiftOp {u d : ℂ → ℤ → ℂ} (hu : ∀ n, Continuous fun s => u s n)
    (hd : ∀ n, Continuous fun s => d s n) {v : ℂ → ℤ →₀ ℂ} (hv : ∀ m, Continuous fun s => v s m)
    (m : ℤ) : Continuous fun s => (shiftOp (u s) (d s)).unop (v s) m := by
  simp only [shiftOp_apply]
  exact ((hu _).mul (hv _)).add ((hd _).mul (hv _))

/-- The rows of `bʲ cᵏ` depend continuously on the scale. -/
lemma continuous_row (A : ℂˣ) (t : ℂ) (j k : ℕ) (m : ℤ) :
    Continuous fun s : ℂ => row (opB 1 (fun n => s ^ 2 + gap A t n) ^ j *
      opC A t 1 (fun n => s ^ 2 + gap A t n) ^ k) 0 m := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, mul_one]
    induction j generalizing m with
    | zero => simpa [row_one] using continuous_const
    | succ j ih =>
      simp only [pow_succ, row_mul, opB]
      exact continuous_shiftOp (fun n => by fun_prop) (fun n => by fun_prop) ih m
  | succ k ih =>
    simp only [pow_succ _ k, ← mul_assoc, row_mul]
    exact continuous_shiftOp (fun n => by fun_prop) (fun n => by fun_prop) ih m

/-- The row at `0` of an ordered monomial at a parameter. -/
lemma row_param_monomial (A : ℂˣ) (p : Param) (i j k : ℕ) :
    row (paramA A p ^ i * paramB A p ^ j * paramC A p ^ k) 0 =
      (diagEntry A (p.1.1 : ℂ) 0 ^ i * ((p.2.1)⁻¹) ^ (j + k)) •
        row (opB 1 (fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n) ^ j *
          opC A (p.1.1 : ℂ) 1 (fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n) ^ k) 0 := by
  have hb : paramB A p = (p.2.1)⁻¹ • opB 1 (fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n) := by
    rw [opB, ← shiftOp_mul_left]; simp [paramB, opB]
  have hc : paramC A p =
      (p.2.1)⁻¹ • opC A (p.1.1 : ℂ) 1 (fun n => p.2.1 ^ 2 + gap A (p.1.1 : ℂ) n) := by
    rw [opC, ← shiftOp_mul_left]; simp [paramC, opC]
  have ha : row (paramA A p ^ i) 0 = diagEntry A (p.1.1 : ℂ) 0 ^ i • e 0 := by
    simpa [paramA, opA] using row_aeval_diagOp (diagEntry A (p.1.1 : ℂ)) (X ^ i) 0
  rw [hb, hc, smul_pow, smul_pow, mul_assoc, smul_mul_smul_comm, ← pow_add, mul_smul_comm,
    row_smul, row_mul, ha, map_smul, smul_smul, mul_comm]
  rfl

/-- Ordered monomials in the family of models are linearly independent. -/
theorem linearIndependent_monomials (hA : ‖(A : ℂ)‖ = 1) :
    LinearIndependent ℂ fun (e : ℕ × ℕ × ℕ) (p : Param) =>
      paramA A p ^ e.1 * paramB A p ^ e.2.1 * paramC A p ^ e.2.2 := by
  refine (linearIndependent_iff (R := ℂ) (M := Param → RowAlg)).2 fun l hl => ?_
  by_contra hne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.2 hne
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image l.support (fun e => e.2.1 + e.2.2) hsupp
  set M := e₀.2.1 + e₀.2.2 with hM
  set top := l.support.filter fun e => e.2.1 + e.2.2 = M with htop
  have key : ∀ t : ℝ, 1 < t → ∀ k : Fin (M + 1),
      ∑ e ∈ top.filter (fun e => e.2.2 = (k : ℕ)), l e * diagEntry A (t : ℂ) 0 ^ e.1 = 0 := by
    intro t ht
    have htn : 1 < ‖(t : ℂ)‖ := by simpa [abs_of_pos (one_pos.trans ht)] using ht
    let F : ℂ → ℤ → ℂ := fun s m => ∑ e ∈ l.support,
      l e * diagEntry A (t : ℂ) 0 ^ e.1 * s ^ (M - (e.2.1 + e.2.2)) *
        row (opB 1 (fun n => s ^ 2 + gap A (t : ℂ) n) ^ e.2.1 *
          opC A (t : ℂ) 1 (fun n => s ^ 2 + gap A (t : ℂ) n) ^ e.2.2) 0 m
    have hF : ∀ m, F 0 m = 0 := by
      intro m
      have hc : Continuous fun s => F s m :=
        continuous_finsetSum _ fun e _ =>
          (continuous_const.mul (continuous_id.pow _)).mul (continuous_row A _ _ _ m)
      refine congrFun (hc.ext_on (dense_compl_singleton (0 : ℂ)) (g := fun _ => (0 : ℂ))
        continuous_const ?_) 0
      intro s hs
      have h0 := congrArg (fun P => row P 0 m) (congrFun hl ((⟨t, ht⟩, ⟨s, hs⟩) : Param))
      simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
        Pi.zero_apply] at h0
      simp only [row, MulOpposite.unop_zero, LinearMap.zero_apply, Finsupp.zero_apply,
        Finset.unop_sum, LinearMap.sum_apply, Finsupp.finsetSum_apply] at h0
      show F s m = 0
      calc F s m = s ^ M * ∑ e ∈ l.support, row (l e • (paramA A (⟨t, ht⟩, ⟨s, hs⟩) ^ e.1 *
            paramB A (⟨t, ht⟩, ⟨s, hs⟩) ^ e.2.1 * paramC A (⟨t, ht⟩, ⟨s, hs⟩) ^ e.2.2)) 0 m := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e he => ?_
            have hs' : s ^ M = s ^ (M - (e.2.1 + e.2.2)) * s ^ (e.2.1 + e.2.2) := by
              rw [← pow_add, Nat.sub_add_cancel (hmax e he)]
            rw [row_smul, row_param_monomial, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
              smul_eq_mul, inv_pow, hs']
            have hs0 : s ^ (e.2.1 + e.2.2) ≠ 0 := pow_ne_zero _ hs
            field_simp
        _ = 0 := by simp only [row]; rw [h0, mul_zero]
    have hsum : ∑ k : Fin (M + 1), (∑ e ∈ top.filter (fun e => e.2.2 = (k : ℕ)),
        l e * diagEntry A (t : ℂ) 0 ^ e.1) • leadRow A (t : ℂ) M k = 0 := by
      ext m
      rw [Finsupp.zero_apply, ← hF m, Finsupp.finsetSum_apply]
      simp only [F, Finsupp.smul_apply, smul_eq_mul, Finset.sum_mul]
      have hrest : ∀ e ∈ l.support, e ∉ top → l e * diagEntry A (t : ℂ) 0 ^ e.1 *
          (0 : ℂ) ^ (M - (e.2.1 + e.2.2)) * row (opB 1 (fun n => (0 : ℂ) ^ 2 + gap A (t : ℂ) n) ^
            e.2.1 * opC A (t : ℂ) 1 (fun n => (0 : ℂ) ^ 2 + gap A (t : ℂ) n) ^ e.2.2) 0 m = 0 := by
        intro e he hnt
        have : e.2.1 + e.2.2 ≠ M := fun h => hnt (Finset.mem_filter.2 ⟨he, h⟩)
        rw [zero_pow (by have := hmax e he; omega)]; ring
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hrest,
        ← Finset.sum_fiberwise_of_maps_to (s := top)
          (g := fun e => Fin.ofNat (M + 1) e.2.2) (t := Finset.univ) fun _ _ => Finset.mem_univ _]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hfib : top.filter (fun e => Fin.ofNat (M + 1) e.2.2 = k) =
          top.filter (fun e => e.2.2 = (k : ℕ)) := by
        refine Finset.filter_congr fun e he => ?_
        have he' := (Finset.mem_filter.1 he).2
        rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hfib]
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨he1, hk⟩ := Finset.mem_filter.1 he
      have he2 := (Finset.mem_filter.1 he1).2
      rw [show M - (e.2.1 + e.2.2) = 0 by omega, pow_zero, mul_one, leadRow, ← hk,
        show M - e.2.2 = e.2.1 by omega]
      simp
    exact Fintype.linearIndependent_iff.1 (linearIndependent_leadRow hA htn M) _ hsum
  have hk0 : e₀.2.2 < M + 1 := by omega
  let Q : ℂ[X] := ∑ e ∈ top.filter (fun e => e.2.2 = e₀.2.2), Polynomial.C (l e) * X ^ e.1
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ (Set.Infinite.mono ?_
      (Set.Infinite.image (f := fun t : ℝ => diagEntry A (t : ℂ) 0) ?_ (Set.Ioi_infinite (1 : ℝ))))
    · exact Set.image_subset_iff.2 fun t ht => by
        show Q.eval (diagEntry A (t : ℂ) 0) = 0
        simpa [Q, eval_finsetSum] using key t ht ⟨_, hk0⟩
    · intro t ht u hu h
      simp only [diagEntry, point, zpow_zero, mul_one] at h
      have h' : t + t⁻¹ = u + u⁻¹ := by exact_mod_cast h
      have ht0 : (0 : ℝ) < t := one_pos.trans ht
      have hu0 : (0 : ℝ) < u := one_pos.trans hu
      field_simp at h'
      have : (t - u) * (t * u - 1) = 0 := by linear_combination h'
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right
        (ne_of_gt (sub_pos.2 (one_lt_mul_of_lt_of_le ht (Set.mem_Ioi.1 hu).le))))
  have hco := congrArg (fun q => Polynomial.coeff q e₀.1) hQ
  simp only [Q, finsetSum_coeff, coeff_C_mul_X_pow, Polynomial.coeff_zero] at hco
  rw [Finset.sum_eq_single e₀, if_pos rfl] at hco
  · exact Finsupp.mem_support_iff.1 he₀ hco
  · intro e he hne'
    obtain ⟨he1, hk⟩ := Finset.mem_filter.1 he
    have he2 := (Finset.mem_filter.1 he1).2
    rw [if_neg fun h1 => hne' (Prod.ext h1.symm (Prod.ext (by omega) hk))]
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨he₀, hM.symm⟩, rfl⟩ :
      e₀ ∈ top.filter fun e => e.2.2 = e₀.2.2) h

end Canon.SkewCommModel
