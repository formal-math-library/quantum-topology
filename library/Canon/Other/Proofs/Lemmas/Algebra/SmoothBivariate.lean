import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-!
# Irreducibility of a curve without singular points

A polynomial in `X` and `Y` over an algebraically closed field is irreducible if it is primitive
in `Y`, its two leading coefficients are squarefree, the one in `Y` has almost full degree, and
its curve has no singular point: the resultant of two factors would have full degree in `X`, so
the factors would meet, at a singular point or at a double root of a leading coefficient.

## Main results

* `Canon.coeff_det_of_natDegree_le`
* `Canon.irreducible_of_forall_not_singular`
-/

open Polynomial Polynomial.Bivariate

namespace Canon

variable {R : Type*} [CommRing R]

theorem coeff_coeff_swap (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp [map_add, hf, hg]
    | monomial m r =>
      rw [Bivariate.swap_monomial_monomial]
      simp only [coeff_monomial, apply_ite (fun q : R[X] => q.coeff j),
        apply_ite (fun q : R[X] => q.coeff i), coeff_zero]
      split_ifs <;> rfl

theorem natDegree_coeff_le_natDegree_swap (p : R[X][X]) (j : ℕ) :
    (p.coeff j).natDegree ≤ (Bivariate.swap p).natDegree :=
  natDegree_le_iff_coeff_eq_zero.2 fun i hi => by
    rw [← coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hi, coeff_zero]

/-- The coefficient of a determinant at the sum of bounds on the degrees in each column. -/
theorem coeff_det_of_natDegree_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι R[X]) (w : ι → ℕ) (h : ∀ i j, (M i j).natDegree ≤ w j) :
    M.det.coeff (∑ j, w j) = (Matrix.of fun i j => (M i j).coeff (w j)).det := by
  classical
  have key : ∀ (s : Finset ι) (σ : Equiv.Perm ι), (∏ i ∈ s, M (σ i) i).coeff (∑ i ∈ s, w i) =
      ∏ i ∈ s, (M (σ i) i).coeff (w i) := by
    intro s σ
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        coeff_mul_add_eq_of_natDegree_le (h _ _)
          ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ => h _ _)), ih]
  rw [Matrix.det_apply, Matrix.det_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Units.smul_def, coeff_smul, key]
  rfl

/-- The coefficient of a resultant in the second variable at its full degree in the first. -/
theorem coeff_resultant_swap (G₁ G₂ : R[X][X]) (b d a c : ℕ)
    (h₁ : (Bivariate.swap G₁).natDegree ≤ a) (h₂ : (Bivariate.swap G₂).natDegree ≤ c) :
    (resultant G₁ G₂ b d).coeff (b * c + d * a) =
      resultant ((Bivariate.swap G₁).coeff a) ((Bivariate.swap G₂).coeff c) b d := by
  have hw : ∑ j : Fin (b + d), j.addCases (fun _ => c) (fun _ => a) = b * c + d * a := by
    simp [Fin.sum_univ_add]
  rw [resultant, ← hw, coeff_det_of_natDegree_le]
  · rw [resultant]
    congr 1
    ext i j
    induction j using Fin.addCases <;> simp [sylvester, coeff_coeff_swap] <;> split_ifs <;> simp
  · intro i j
    induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
      Fin.addCases_right] <;> split_ifs <;>
      first
        | exact (natDegree_coeff_le_natDegree_swap _ _).trans h₂
        | exact (natDegree_coeff_le_natDegree_swap _ _).trans h₁
        | simp

variable {K : Type*} [Field K]

/-- The resultant of coprime polynomials with one of full degree. -/
theorem resultant_ne_zero_of_natDegree_eq {f g : K[X]} {m n : ℕ} (hco : IsCoprime f g)
    (hg : g.natDegree ≤ n) (hf : f.natDegree = m) (hne : f.coeff m ≠ 0) :
    resultant f g m n ≠ 0 := by
  subst hf
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hg
  rw [resultant_add_right_deg _ _ _ _ _ le_rfl]
  exact mul_ne_zero (pow_ne_zero _ hne) (resultant_ne_zero _ _ hco)

/-- Over an algebraically closed field a curve without singular points is irreducible. -/
theorem irreducible_of_forall_not_singular [IsAlgClosed K] {H : K[X][X]} (hprim : H.IsPrimitive)
    (hM : H.natDegree ≠ 0) (hN : (Bivariate.swap H).natDegree ≠ 0)
    (hL : Squarefree H.leadingCoeff) (hT : Squarefree (Bivariate.swap H).leadingCoeff)
    (hdeg : H.natDegree ≤ (Bivariate.swap H).leadingCoeff.natDegree + 1)
    (hsing : ∀ x y, H.evalEval x y = 0 → (derivative H).evalEval x y = 0 →
      (derivative (Bivariate.swap H)).evalEval y x ≠ 0) :
    Irreducible H := by
  have hH : H ≠ 0 := fun h => hM (by simp [h])
  refine ⟨fun h => hM (natDegree_eq_zero_of_isUnit h), fun G₁ G₂ e => ?_⟩
  by_contra hcon
  obtain ⟨hu₁, hu₂⟩ := not_or.1 hcon
  have hG₁ : G₁ ≠ 0 := fun h => hH (by simp [e, h])
  have hG₂ : G₂ ≠ 0 := fun h => hH (by simp [e, h])
  have hpos : ∀ G, G ∣ H → ¬ IsUnit G → G.natDegree ≠ 0 := fun G hG hu h0 => by
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 h0
    exact hu (isUnit_C.2 (hprim r hG))
  have hb := hpos G₁ ⟨G₂, e⟩ hu₁
  have hd := hpos G₂ ⟨G₁, e.trans (mul_comm _ _)⟩ hu₂
  have hM' : H.natDegree = G₁.natDegree + G₂.natDegree := by rw [e, natDegree_mul hG₁ hG₂]
  have hs₁ : Bivariate.swap G₁ ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).2 hG₁
  have hs₂ : Bivariate.swap G₂ ≠ 0 := (map_ne_zero_iff _ Bivariate.swap.injective).2 hG₂
  have es : Bivariate.swap H = Bivariate.swap G₁ * Bivariate.swap G₂ := by rw [e, map_mul]
  set a := (Bivariate.swap G₁).natDegree
  set c := (Bivariate.swap G₂).natDegree
  have hN' : (Bivariate.swap H).natDegree = a + c := by rw [es, natDegree_mul hs₁ hs₂]
  set T₁ := (Bivariate.swap G₁).leadingCoeff
  set T₂ := (Bivariate.swap G₂).leadingCoeff
  have hT' : (Bivariate.swap H).leadingCoeff = T₁ * T₂ := by rw [es, leadingCoeff_mul]
  have hco : IsCoprime T₁ T₂ :=
    ((squarefree_mul_iff.1 (hT' ▸ hT)).1).isCoprime
  have hle : ∀ G : K[X][X], (Bivariate.swap G).leadingCoeff.natDegree ≤ G.natDegree := fun G =>
    natDegree_le_iff_coeff_eq_zero.2 fun j hj => by
      rw [leadingCoeff, coeff_coeff_swap, coeff_eq_zero_of_natDegree_lt hj, coeff_zero]
  have hT₁ : T₁ ≠ 0 := leadingCoeff_ne_zero.2 hs₁
  have hT₂ : T₂ ≠ 0 := leadingCoeff_ne_zero.2 hs₂
  have hres : resultant T₁ T₂ G₁.natDegree G₂.natDegree ≠ 0 := by
    rw [hT', natDegree_mul hT₁ hT₂, hM'] at hdeg
    rcases (hle G₁).eq_or_lt with h | h
    · exact resultant_ne_zero_of_natDegree_eq hco (hle G₂) h (h ▸ leadingCoeff_ne_zero.2 hT₁)
    · have h' : T₂.natDegree = G₂.natDegree :=
        le_antisymm (hle G₂) (by change T₁.natDegree < _ at h; omega)
      rw [resultant_comm]
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
        (resultant_ne_zero_of_natDegree_eq hco.symm (hle G₁) h'
          (h' ▸ leadingCoeff_ne_zero.2 hT₂))
  set Res := resultant G₁ G₂ G₁.natDegree G₂.natDegree
  have hcoeff : Res.coeff (G₁.natDegree * c + G₂.natDegree * a) ≠ 0 := by
    rw [coeff_resultant_swap G₁ G₂ _ _ a c le_rfl le_rfl]
    exact hres
  have hw : G₁.natDegree * c + G₂.natDegree * a ≠ 0 := by
    intro h0
    simp only [Nat.add_eq_zero_iff, mul_eq_zero, hb, hd, false_or] at h0
    omega
  have hdeg' : Res.degree ≠ 0 := fun h0 =>
    hw (Nat.le_zero.1 ((le_natDegree_of_ne_zero hcoeff).trans
      (natDegree_eq_zero_iff_degree_le_zero.2 h0.le).le))
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root Res hdeg'
  set g₁ := G₁.map (evalRingHom x)
  set g₂ := G₂.map (evalRingHom x)
  have hzero : resultant g₁ g₂ G₁.natDegree G₂.natDegree = 0 := by
    rw [resultant_map_map]
    exact hx
  have hroot : ∃ y, g₁.eval y = 0 ∧ g₂.eval y = 0 := by
    by_contra hno
    have hcop : IsCoprime g₁ g₂ :=
      (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K g₁ g₂).2 fun y =>
        not_and_or.1 fun h => hno ⟨y, by simpa [coe_aeval_eq_eval] using h⟩
    by_cases h₁ : g₁.coeff G₁.natDegree = 0
    · by_cases h₂ : g₂.coeff G₂.natDegree = 0
      · rw [e, leadingCoeff_mul] at hL
        rw [coeff_map, coe_evalRingHom, ← leadingCoeff] at h₁ h₂
        exact not_isUnit_X_sub_C x (hL _ (mul_dvd_mul (dvd_iff_isRoot.2 h₁) (dvd_iff_isRoot.2 h₂)))
      · have hdeg₂ : g₂.natDegree = G₂.natDegree :=
          natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le h₂
        rw [resultant_comm, mul_eq_zero] at hzero
        exact resultant_ne_zero_of_natDegree_eq hcop.symm natDegree_map_le hdeg₂ h₂
          (hzero.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)))
    · exact resultant_ne_zero_of_natDegree_eq hcop natDegree_map_le
        (natDegree_eq_of_le_of_coeff_ne_zero natDegree_map_le h₁) h₁ hzero
  obtain ⟨y, hy₁, hy₂⟩ := hroot
  rw [map_evalRingHom_eval] at hy₁ hy₂
  refine hsing x y ?_ ?_ ?_
  · rw [e, evalEval_mul, hy₁, zero_mul]
  · rw [e, derivative_mul, evalEval_add, evalEval_mul, evalEval_mul, hy₁, hy₂, mul_zero, zero_mul,
      add_zero]
  · have hswap : ∀ G : K[X][X], (Bivariate.swap G).evalEval y x = G.evalEval x y := fun G => by
      rw [← coe_aevalAeval_eq_evalEval, ← coe_aevalAeval_eq_evalEval, aevalAeval_swap]
    rw [es, derivative_mul, evalEval_add, evalEval_mul, evalEval_mul, hswap, hswap, hy₁, hy₂,
      mul_zero, zero_mul, add_zero]

end Canon
