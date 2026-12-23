import Canon.Other.Proofs.FiniteType.Associator.KZ
import Canon.Other.Proofs.FiniteType.FreeSeries
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Regularisation of group-like series in two variables

A group-like series `Φ(A, B)` without linear terms satisfies `Φ(A - α, B - β) = Φ(A, B)` for
central variables `α`, `β`. Writing `β` as `B` on the left and `α` as `A` on the right, this
expresses every coefficient of `Φ` through the coefficients of the words that begin with `A` and
end with `B`, by the regularisation of Le and Murakami.
-/

noncomputable section

namespace Canon.FiniteType.KZ

open FreeSeries MvPolynomial TensorProduct

variable {R : Type*} [CommRing R]

/-- The expansion of a product of sums `a i + ι (b i)` with central second summands. -/
theorem prod_ofFn_add_eq_sum {B P : Type*} [Semiring B] [CommSemiring P] (ι : P →+* B)
    (hι : ∀ p x, Commute (ι p) x) {n : ℕ} (a : Fin n → B) (b : Fin n → P) :
    (List.ofFn fun i => a i + ι (b i)).prod =
      ∑ S : Finset (Fin n), (((List.finRange n).filter (· ∉ S)).map a).prod * ι (∏ i ∈ S, b i) := by
  induction n with
  | zero => simp [Finset.univ_unique, Finset.eq_empty_of_isEmpty]
  | succ n ih =>
    let e : Bool × Finset (Fin n) ≃ Finset (Fin (n + 1)) :=
      { toFun := fun p => (if p.1 then {0} else ∅) ∪ p.2.map (Fin.succEmb _)
        invFun := fun S => (decide (0 ∈ S), Finset.univ.filter fun i => i.succ ∈ S)
        left_inv := fun p => by
          obtain ⟨c, T⟩ := p
          cases c <;> simp [Fin.succ_ne_zero]
        right_inv := fun S => by
          ext i
          induction i using Fin.cases with
          | zero => by_cases h : (0 : Fin (n + 1)) ∈ S <;> simp [h, Fin.succ_ne_zero]
          | succ i => by_cases h : (0 : Fin (n + 1)) ∈ S <;> simp [h, Fin.succ_ne_zero] }
    rw [List.ofFn_succ, List.prod_cons, ih (fun i => a i.succ), Finset.mul_sum, ← e.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T _ => ?_
    have h0 : (0 : Fin (n + 1)) ∉ T.map (Fin.succEmb _) := by simp [Fin.succ_ne_zero]
    have hf : ∀ c : Bool, (List.finRange (n + 1)).filter (· ∉ e (c, T)) =
        (if c then [] else [0]) ++ ((List.finRange n).filter (· ∉ T)).map Fin.succ := by
      intro c
      rw [List.finRange_succ, List.filter_cons, List.filter_map]
      cases c <;> simp [e, h0, Function.comp_def, Fin.succ_ne_zero]
    have ht : ∏ i ∈ e (true, T), b i = b 0 * ∏ i ∈ T, b i.succ := by
      simp [e, Finset.prod_map, Fin.succ_ne_zero]
    have hb : ∏ i ∈ e (false, T), b i = ∏ i ∈ T, b i.succ := by simp [e, Finset.prod_map]
    rw [hf, hf, ht, hb]
    simp only [if_true, Bool.false_eq_true, if_false, List.map_map, Function.comp_def,
      List.map_cons, List.nil_append, List.cons_append, List.prod_cons, map_mul]
    rw [add_mul, add_comm, ← mul_assoc (ι (b 0)), (hι (b 0) _).eq, mul_assoc, mul_assoc]

variable [Algebra ℚ R]

/-- A homomorphism to a commutative algebra sends the homogeneous parts of positive degree of a
group-like series without linear terms to `0`. -/
theorem map_component_eq_zero {X : Type*} [Fintype X] {P : Type*} [CommRing P] [Algebra R P]
    (ρ : FreeAlgebra R X →ₐ[R] P) {Φ : FreeSeries R X} (h : IsGroupLike Φ)
    (h1 : ∀ x, FreeSeries.coeff [x] Φ = 0) :
    ∀ k, k ≠ 0 → ρ (GradedCompletion.component k Φ) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases eq_or_ne k 1 with rfl | hk1
    · rw [component_eq_sum, map_sum]
      refine Finset.sum_eq_zero fun f _ => ?_
      have : List.ofFn f = [f 0] := by simp
      rw [this, h1, zero_smul, map_zero]
    have e := congrArg (Algebra.TensorProduct.lift ρ ρ fun _ _ => Commute.all _ _) (h.2 k)
    have hΔ : Algebra.TensorProduct.lift ρ ρ (fun _ _ => Commute.all _ _)
        (freeCoproduct (GradedCompletion.component k Φ)) =
          2 ^ k * ρ (GradedCompletion.component k Φ) := by
      rw [component_eq_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [map_smul, wordProd, map_list_prod, List.map_map, mul_smul_comm]
      congr 1
      have hc : ∀ x, Algebra.TensorProduct.lift ρ ρ (fun _ _ => Commute.all _ _)
          (freeCoproduct (FreeAlgebra.ι R x)) = 2 * ρ (FreeAlgebra.ι R x) := fun x => by
        simp [freeCoproduct, two_mul]
      simp only [Function.comp_def, hc, List.map_ofFn, List.prod_ofFn, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hΔ, map_sum] at e
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
      Finset.sum_eq_zero fun p hp => ?_] at e
    swap
    · rw [Finset.mem_antidiagonal] at hp
      rw [Algebra.TensorProduct.lift_tmul, ih (p.1 + 1) (by omega) (by omega), zero_mul]
    simp only [Algebra.TensorProduct.lift_tmul, h.1, map_one, one_mul, mul_one, add_zero] at e
    have hu : IsUnit ((2 : P) ^ (j + 2) - 2) := by
      have hq : (2 : ℚ) ^ (j + 2) - 2 ≠ 0 := by
        have : (1 : ℚ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        rw [pow_add]; linarith
      simpa [map_sub, map_pow, map_ofNat] using
        ((isUnit_iff_ne_zero.2 hq).map (algebraMap ℚ R)).map (algebraMap R P)
    refine hu.mul_right_eq_zero.1 ?_
    linear_combination e

/-- In a group-like series without linear terms every coefficient is the regularisation of the
coefficients of the words beginning with `A` and ending with `B`. -/
theorem coeff_eq_sum_regularised {Φ : FreeSeries R (Fin 2)} (h : IsGroupLike Φ)
    (h1 : ∀ i, FreeSeries.coeff [i] Φ = 0) (v : List (Fin 2)) :
    FreeSeries.coeff v Φ = ∑ u : Fin v.length → Fin 2,
      if IsConvergent (List.ofFn u) then
        FreeSeries.coeff (List.ofFn u) Φ * (regularisedCoeff (List.ofFn u) v : R)
      else 0 := by
  let ρ : FreeAlgebra R (Fin 2) →ₐ[R] MvPolynomial (Fin 2) R := FreeAlgebra.lift R fun c => -X c
  let ψ : FreeAlgebra R (Fin 2) →ₐ[R] FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R :=
      (Algebra.TensorProduct.map (AlgHom.id R (FreeAlgebra R (Fin 2))) ρ).comp freeCoproduct
  let Q : MvPolynomial (Fin 2) R →ₗ[R] Module.End R (FreeAlgebra R (Fin 2)) :=
      (basisMonomials (Fin 2) R).constr R fun s =>
    LinearMap.mulLeft R (FreeAlgebra.ι R (1 : Fin 2) ^ s 1) ∘ₗ
      LinearMap.mulRight R (FreeAlgebra.ι R (0 : Fin 2) ^ s 0)
  let p : FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R →ₗ[R] FreeAlgebra R (Fin 2) :=
      TensorProduct.lift Q.flip
  have hp : ∀ (w : FreeAlgebra R (Fin 2)) s, p (w ⊗ₜ monomial s 1) =
      FreeAlgebra.ι R (1 : Fin 2) ^ s 1 * (w * FreeAlgebra.ι R (0 : Fin 2) ^ s 0) := fun w s => by
    have hQ : Q (monomial s 1) = LinearMap.mulLeft R (FreeAlgebra.ι R (1 : Fin 2) ^ s 1) ∘ₗ
        LinearMap.mulRight R (FreeAlgebra.ι R (0 : Fin 2) ^ s 0) := by
      have := (basisMonomials (Fin 2) R).constr_basis R (fun s : Fin 2 →₀ ℕ =>
        LinearMap.mulLeft R (FreeAlgebra.ι R (1 : Fin 2) ^ s 1) ∘ₗ
          LinearMap.mulRight R (FreeAlgebra.ι R (0 : Fin 2) ^ s 0)) s
      rwa [show (basisMonomials (Fin 2) R) s = monomial s 1 by simp] at this
    simp [p, hQ]
  have hψι : ∀ c, ψ (FreeAlgebra.ι R c) = FreeAlgebra.ι R c ⊗ₜ 1 + 1 ⊗ₜ (-X c) := fun c => by
    simp [ψ, ρ, freeCoproduct]
  have hcomm : ∀ (q : MvPolynomial (Fin 2) R)
      (x : FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R),
      Commute ((Algebra.TensorProduct.includeRight : MvPolynomial (Fin 2) R →ₐ[R]
          FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R) q) x := fun q x => by
    induction x using TensorProduct.induction_on with
    | zero => exact Commute.zero_right _
    | tmul a b => simp [Commute, SemiconjBy, mul_comm]
    | add a b ha hb => exact ha.add_right hb
  -- the two variables moved out at the ends
  have hB : ∀ y : FreeAlgebra R (Fin 2), p (ψ (FreeAlgebra.ι R 1 * y)) = 0 := fun y => by
    rw [map_mul, hψι]
    generalize ψ y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction b using MvPolynomial.induction_on' with
      | monomial s r =>
        rw [show monomial s r = r • monomial s (1 : R) by simp [smul_monomial], tmul_smul,
          mul_smul_comm, map_smul, add_mul, map_add, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, neg_mul, X, monomial_mul,
          tmul_neg, map_neg, mul_one, hp, hp]
        simp [pow_succ', pow_add, ← mul_assoc, pow_mul_comm']
      | add b b' hb hb' => simp [tmul_add, mul_add, hb, hb']
    | add a b ha hb => simp [mul_add, ha, hb]
  have hA : ∀ y : FreeAlgebra R (Fin 2), p (ψ (y * FreeAlgebra.ι R 0)) = 0 := fun y => by
    rw [map_mul, hψι]
    generalize ψ y = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction b using MvPolynomial.induction_on' with
      | monomial s r =>
        rw [show monomial s r = r • monomial s (1 : R) by simp [smul_monomial], tmul_smul,
          smul_mul_assoc, map_smul, mul_add, map_add, Algebra.TensorProduct.tmul_mul_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one, mul_neg, X, monomial_mul,
          tmul_neg, map_neg, mul_one, hp, hp]
        simp [pow_succ', mul_assoc]
      | add b b' hb hb' => simp [tmul_add, add_mul, hb, hb']
    | add a b ha hb => simp [add_mul, ha, hb]
  -- `p ∘ ψ` is the regularisation
  have hreg : ∀ u : List (Fin 2), p (ψ (wordProd u)) =
      ∑ S : Finset (Fin u.length), (-1 : R) ^ S.card • wordProd (moveOut u S) := fun u => by
    rw [wordProd, map_list_prod, List.map_map]
    rw [show u.map (ψ ∘ FreeAlgebra.ι R) = List.ofFn fun i : Fin u.length =>
        (FreeAlgebra.ι R u[i.1] ⊗ₜ 1 : FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R) +
          (Algebra.TensorProduct.includeRight : MvPolynomial (Fin 2) R →ₐ[R]
              FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R).toRingHom (-X u[i.1]) from
      (List.ofFn_getElem_eq_map u (ψ ∘ FreeAlgebra.ι R)).symm.trans
        (congrArg List.ofFn (funext fun i => hψι _)), prod_ofFn_add_eq_sum _ hcomm, map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hprod : ∏ i ∈ S, (-X u[i.1] : MvPolynomial (Fin 2) R) = (-1 : R) ^ S.card •
        monomial (Finsupp.single 0 {i ∈ S | u[i.1] = 0}.card +
          Finsupp.single 1 {i ∈ S | u[i.1] = 1}.card) 1 := by
      rw [Finset.prod_neg, ← Finset.prod_filter_mul_prod_filter_not S (fun i => u[i.1] = 0),
        Finset.filter_congr (s := S) (p := fun i : Fin u.length => ¬u[i.1] = 0)
          (q := fun i => u[i.1] = 1) (fun i _ => by
          generalize u[i.1] = c; revert c; decide),
        Finset.prod_congr (s₁ := S.filter fun i => u[i.1] = 0) rfl (g := fun _ =>
            (X 0 : MvPolynomial (Fin 2) R))
          (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
        Finset.prod_congr (s₁ := S.filter fun i => u[i.1] = 1) rfl (g := fun _ =>
            (X 1 : MvPolynomial (Fin 2) R))
          (fun i hi => by rw [(Finset.mem_filter.1 hi).2]),
        Finset.prod_const, Finset.prod_const, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul,
        one_mul]
      simp [Algebra.smul_def]
    have hl : ∀ l : List (Fin u.length),
        (l.map fun i => (FreeAlgebra.ι R u[i.1] ⊗ₜ[R] 1 :
            FreeAlgebra R (Fin 2) ⊗[R] MvPolynomial (Fin 2) R)).prod =
          (l.map fun i => FreeAlgebra.ι R u[i.1]).prod ⊗ₜ 1 := fun l => by
      induction l with
      | nil => rfl
      | cons i l ih => simp [ih]
    rw [hl, hprod]
    simp only [map_smul, Algebra.TensorProduct.includeRight_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, hp]
    simp [moveOut, wordProd, Function.comp_def]
  have hfix : p (ψ (GradedCompletion.component v.length Φ)) =
      GradedCompletion.component v.length Φ := by
    rw [AlgHom.comp_apply, h.2, map_sum, Finset.sum_eq_single (v.length, 0)]
    · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, h.1, map_one]
      simpa [monomial_zero'] using hp (GradedCompletion.component v.length Φ) 0
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rw [Algebra.TensorProduct.map_tmul,
        map_component_eq_zero ρ h h1 j (by rintro rfl; simp_all), tmul_zero]
    · simp
  have hword : ∀ u : List (Fin 2), ¬IsConvergent u → p (ψ (wordProd u)) = 0 := fun u hu => by
    rcases not_and_or.1 hu with hu | hu
    · obtain ⟨w, rfl⟩ : ∃ w, u = 1 :: w := by
        rcases u with _ | ⟨c, w⟩ <;> simp_all
      simpa [wordProd] using hB (wordProd w)
    · obtain ⟨w, rfl⟩ : ∃ w, u = w ++ [0] :=
        ⟨_, (List.dropLast_append_getLast? 0 (by simpa using hu)).symm⟩
      simpa [wordProd] using hA (wordProd w)
  classical
  let co : FreeAlgebra R (Fin 2) →ₗ[R] R := (Finsupp.lapply (FreeMonoid.ofList v)).comp
    ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap)
  have hco : FreeSeries.coeff v Φ = co (GradedCompletion.component v.length Φ) := rfl
  rw [hco, ← hfix, component_eq_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, map_smul, smul_eq_mul]
  split_ifs with hu
  · rw [hreg, map_sum, regularisedCoeff, Int.cast_sum]
    refine congrArg _ (Finset.sum_congr rfl fun S _ => ?_)
    rw [map_smul]
    simp [co, equiv_wordProd, Finsupp.single_apply, apply_ite (Int.cast : ℤ → R)]
  · rw [hword _ hu, map_zero, mul_zero]

end Canon.FiniteType.KZ

end
