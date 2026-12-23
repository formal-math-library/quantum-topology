import Canon.Other.Proofs.Lemmas.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalPBW
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.EvenMonomials
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.StandardData
import Mathlib.RingTheory.Adjoin.Basic

/-!
# Independence of the even monomials

At `ℏ = 0` the monomial `F^(m) K_m Q^ev(κ) E^(n)` is the PBW monomial of the same index plus PBW
monomials of smaller exponents of the `H`, up to non-zero scalars, so the family is independent.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Proposition 5.9.

## Main results

* `Canon.FormalQuantumGroup.linearIndependent_rootLeg_evenMonomial`: linear independence.
* `Canon.FormalQuantumGroup.linearIndependent_prod_evenMonomial`: the same for tensors.
-/

open PowerSeries
open scoped IsMulCommutative

noncomputable section

namespace Canon.FormalQuantumGroup

/-- A family is independent when functionals have an invertible triangular matrix on it
modulo `X`. -/
theorem linearIndependent_of_triangular_constantCoeff {R M ι : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module (PowerSeries R) M] {e : ι → M} (deg : ι → ℕ)
    (ψ : ι → M →ₗ[PowerSeries R] PowerSeries R)
    (hdiag : ∀ i, constantCoeff (ψ i (e i)) ≠ 0)
    (hoff : ∀ i j, i ≠ j → deg j ≤ deg i → constantCoeff (ψ i (e j)) = 0) :
    LinearIndependent (PowerSeries R) e := by
  classical
  rw [linearIndependent_iff']
  intro s g hg
  by_contra! hne
  have key : ∀ N, ∀ i ∈ s, (X : PowerSeries R) ^ N ∣ g i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      choose! c hc using ih
      by_contra! hN
      obtain ⟨i₁, hi₁s, hi₁⟩ := hN
      obtain ⟨i₀, hi₀, hmax⟩ := (s.filter fun i ↦ constantCoeff (c i) ≠ 0).exists_max_image deg
        ⟨i₁, Finset.mem_filter.2 ⟨hi₁s, fun h0 ↦ hi₁ (by
          rw [hc i₁ hi₁s, pow_succ]
          exact mul_dvd_mul_left _ (X_dvd_iff.2 h0))⟩⟩
      rw [Finset.mem_filter] at hi₀
      have h : (X : PowerSeries R) ^ N * ∑ i ∈ s, c i * ψ i₀ (e i) = 0 := by
        rw [Finset.mul_sum, ← map_zero (ψ i₀), ← hg, map_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [map_smul, smul_eq_mul, hc i hi, mul_assoc]
      have h' := congrArg constantCoeff
        ((mul_eq_zero.1 h).resolve_left (pow_ne_zero _ X_ne_zero))
      rw [map_sum, Finset.sum_eq_single i₀, map_zero, map_mul, mul_eq_zero] at h'
      · exact h'.elim hi₀.2 (hdiag i₀)
      · intro i hi hne'
        rw [map_mul]
        by_cases h0 : constantCoeff (c i) = 0
        · rw [h0, zero_mul]
        · rw [hoff i₀ i hne'.symm (hmax i (Finset.mem_filter.2 ⟨hi, h0⟩)), mul_zero]
      · exact fun hn ↦ absurd hi₀.1 hn
  obtain ⟨i, hi, hgi⟩ := hne
  refine hgi (PowerSeries.ext fun m ↦ ?_)
  obtain ⟨z, hz⟩ := key (m + 1) i hi
  rw [hz, coeff_X_pow_mul', if_neg (by omega), map_zero]

section Independence

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

omit [Fintype I] [DecidableEq I] in
/-- At `ℏ = 0` the binomial of `d_i H_i` is a polynomial of degree `n` in it. -/
theorem exists_classicalHom_evenCartanSeries (a : I → I → ℤ) (d : I → kˣ) (i : I) (n : ℕ) :
    ∃ c : ℕ → k, c n ≠ 0 ∧
      classicalHom a d (mk a d (evenCartanSeries (d i : k) ((d i : k) • freeH i) n)) =
        ∑ l ∈ Finset.range (n + 1), c l • classicalHom a d ((d i : k) • H a d i) ^ l := by
  let e : ℕ → k := fun j ↦ (d i : k) * ((j : k) - ((n - 1) / 2 : ℕ))
  let P : Polynomial k := Polynomial.C (constantCoeff (pochhammerQuotient (d i : k) n))⁻¹ *
    ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (e j))
  have hdeg : P.natDegree ≤ n := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
    simp
  refine ⟨P.coeff, ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul]
    refine mul_ne_zero (inv_ne_zero
      (constantCoeff_pochhammerQuotient_ne_zero (d i).ne_zero n)) ?_
    have := Polynomial.coeff_prod_of_natDegree_le (s := Finset.range n)
      (f := fun j : ℕ ↦ Polynomial.X + Polynomial.C (e j)) (n := 1)
      fun j _ ↦ by simp
    rw [Finset.card_range, mul_one] at this
    simp [this]
  · rw [classicalHom_mk, evenCartanSeries, map_mul, map_mul, map_mul, map_mul,
      ← Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg), map_mul, Polynomial.aeval_C]
    have hE : ∀ x : Free I k, constantCoeff (expSeries (k := k) x) = 1 := fun x ↦ by
      simp [expSeries, ← coeff_zero_eq_constantCoeff_apply]
    have hC : ∀ u : PowerSeries k, Classical.mk a k (constantCoeff (scalarSeries u)) =
        algebraMap k (Classical a k) (constantCoeff u) := fun u ↦ by
      rw [scalarSeries, ← coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        AlgHom.commutes, coeff_zero_eq_constantCoeff_apply]
    rw [hE, map_one, mul_one, hC, PowerSeries.constantCoeff_inv]
    congr 1
    rw [show ∏ j ∈ Finset.range n, (Polynomial.X + Polynomial.C (e j)) =
      ((List.range n).map fun j ↦ Polynomial.X + Polynomial.C (e j)).prod from rfl,
      map_list_prod, map_list_prod, map_list_prod, List.map_map, List.map_map,
      List.ofFn_eq_map, List.map_map, ← List.map_coe_finRange_eq_range, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun j _ ↦ ?_)
    simp [divX, expSeries, H, e, Algebra.smul_def]

variable {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- Functionals whose matrix on the even monomials is triangular modulo `ℏ`, for the degree in
the Cartan exponents. -/
theorem exists_triangular_evenMonomial (h : IsStandardData D d w) :
    ∃ χ : PBWIndex w → FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k,
      (∀ J, constantCoeff (χ J (evenMonomial D d w J)) ≠ 0) ∧
        ∀ J J', J ≠ J' → ∑ i, J'.2.1 i ≤ ∑ i, J.2.1 i →
          constantCoeff (χ J (evenMonomial D d w J')) = 0 := by
  classical
  choose χ hχ using fun J : PBWIndex w ↦ h.isTopologicalBasis.exists_coordinate J
  choose c hc using fun i n ↦ exists_classicalHom_evenCartanSeries D.a d i n
  -- the expansion modulo `ℏ` of the Cartan part
  have hexp : ∀ κ : I → ℕ, classicalHom D.a d (evenCartanMonomial D.a d
    (Matrix.diagonal fun i ↦ (d i : k)) κ) =
      ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (κ i + 1)),
        (∏ i, c i (κ i) (x i)) • classicalHom D.a d (cartanMonomial D.a d x) := by
    intro κ
    have hcomm : ∀ x ∈ Set.range fun i ↦ classicalHom D.a d ((d i : k) • H D.a d i),
        ∀ y ∈ Set.range fun i ↦ classicalHom D.a d ((d i : k) • H D.a d i), x * y = y * x := by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rw [← map_mul, ← map_mul,
        (((commute_H D.a d i j).smul_left (d i : k)).smul_right (d j : k)).eq]
    set C := Algebra.adjoin k (Set.range fun i ↦ classicalHom D.a d ((d i : k) • H D.a d i))
    have := Algebra.isMulCommutative_adjoin k hcomm
    let g : I → C := fun i ↦ ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hx : ∀ x : I → ℕ, classicalHom D.a d (cartanMonomial D.a d x) =
        ((∏ i, g i ^ x i : C) : Classical D.a k) := fun x ↦ by
      rw [cartanMonomial, ← Finset.noncommProd_eq_prod]
      refine (Finset.map_noncommProd _ _ _ (classicalHom D.a d)).trans ?_
      refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ C.val).symm
      exact Finset.noncommProd_congr rfl (fun i _ ↦ by simp [g]) _
    calc classicalHom D.a d (evenCartanMonomial D.a d (Matrix.diagonal fun i ↦ (d i : k)) κ)
      _ = C.val (∏ i, ∑ l ∈ Finset.range (κ i + 1), c i (κ i) l • g i ^ l) := by
        rw [evenCartanMonomial, ← Finset.noncommProd_eq_prod]
        refine (Finset.map_noncommProd _ _ _ (classicalHom D.a d)).trans ?_
        refine Eq.trans ?_ (Finset.map_noncommProd _ _ _ C.val).symm
        exact Finset.noncommProd_congr rfl (fun i _ ↦ by
          simp [g, cartanRow, Matrix.diagonal_apply, (hc i (κ i)).2]) _
      _ = _ := by
        rw [Finset.prod_univ_sum, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.prod_smul, map_smul, hx]
        rfl
  have hval : ∀ J₀ J : PBWIndex w, constantCoeff (χ J₀ (evenMonomial D d w J)) =
      if J.1 = J₀.1 ∧ J.2.2 = J₀.2.2 ∧ J₀.2.1 ∈ Fintype.piFinset (fun i ↦ Finset.range
        (J.2.1 i + 1))
      then ∏ i, c i (J.2.1 i) (J₀.2.1 i) else 0 := by
    intro J₀ J
    obtain ⟨y, hy⟩ := exists_eq_X_smul_of_classicalHom_eq_zero d
      (x := evenMonomial D d w J -
        ∑ x ∈ Fintype.piFinset (fun i ↦ Finset.range (J.2.1 i + 1)),
          (PowerSeries.C (∏ i, c i (J.2.1 i) (x i)) : PowerSeries k) •
            pbwMonomial D d w J.1 x J.2.2) (by
        rw [map_sub, sub_eq_zero, evenMonomial, map_mul, map_mul, hexp, Finset.mul_sum,
          Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Algebra.smul_def (PowerSeries.C _ : PowerSeries k), map_mul, classicalHom_algebraMap,
          constantCoeff_C, ← Algebra.smul_def, show pbwMonomial D d w J.1 x J.2.2 =
            pbwMonomial D d w J.1 0 0 *
            cartanMonomial D.a d x * pbwMonomial D d w 0 0 J.2.2 by
              simp [pbwMonomial], map_mul, map_mul,
          mul_smul_comm, smul_mul_assoc])
    rw [sub_eq_iff_eq_add] at hy
    rw [hy, map_add, map_smul, map_sum, map_add, smul_eq_mul, map_mul, constantCoeff_X, zero_mul,
      zero_add, map_sum]
    have hx : ∀ x, χ J₀ (pbwMonomial D d w J.1 x J.2.2) = if (J.1, x, J.2.2) = J₀ then 1 else 0 :=
      fun x ↦ hχ J₀ (J.1, x, J.2.2)
    simp only [map_smul, hx, smul_eq_mul, constantCoeff_C, apply_ite constantCoeff, map_zero,
      mul_ite, mul_one, mul_zero, Prod.ext_iff]
    split_ifs with hJ
    · refine (Finset.sum_eq_single J₀.2.1 (fun x _ hne ↦ ?_)
        fun hh ↦ absurd hJ.2.2 hh).trans (if_pos ⟨hJ.1, rfl, hJ.2.1⟩)
      rw [if_neg]
      exact fun hh ↦ hne hh.2.1
    · refine Finset.sum_eq_zero fun x hx' ↦ ?_
      rw [if_neg]
      exact fun hh ↦ hJ ⟨hh.1, hh.2.2, hh.2.1 ▸ hx'⟩
  refine ⟨χ, fun J ↦ ?_, fun J₀ J hne hle ↦ ?_⟩
  · rw [hval, if_pos ⟨rfl, rfl, Fintype.mem_piFinset.2 fun i ↦ by simp⟩]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hc i _).1
  · rw [hval, if_neg]
    rintro ⟨h1, h2, h3⟩
    have h4 : ∀ i ∈ Finset.univ, J₀.2.1 i ≤ J.2.1 i := fun i _ ↦
      Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 h3 i))
    have h5 := (Finset.sum_eq_sum_iff_of_le h4).1 (le_antisymm (Finset.sum_le_sum h4) hle)
    exact hne (Prod.ext h1.symm (Prod.ext (funext fun i ↦ h5 i (Finset.mem_univ i)) h2.symm))

/-- Tensors of even monomials, multiplied leg by leg by elements congruent to `1` modulo `ℏ`,
are linearly independent. -/
theorem linearIndependent_prod_evenMonomial (h : IsStandardData D d w) {n : ℕ}
    (u : (Fin n → PBWIndex w) → Fin n → FormalQuantumGroup D.a d)
    (hu : ∀ J i, classicalHom D.a d (u J i) = 1) :
    LinearIndependent (PowerSeries k) fun J : Fin n → PBWIndex w ↦
      (List.ofFn fun i ↦ rootLeg D.a d i (evenMonomial D d w (J i) * u J i)).prod := by
  classical
  obtain ⟨χ, hdiag, hoff⟩ := exists_triangular_evenMonomial h
  choose Φ hΦ using fun J : Fin n → PBWIndex w ↦
    exists_rootCoordinate (n := n) (a := D.a) (d := d) fun i ↦ χ (J i)
  have hval : ∀ J J' : Fin n → PBWIndex w, constantCoeff (Φ J
      (List.ofFn fun i ↦ rootLeg D.a d i (evenMonomial D d w (J' i) * u J' i)).prod) =
        ∏ i, constantCoeff (χ (J i) (evenMonomial D d w (J' i))) := fun J J' ↦ by
    rw [hΦ J fun i ↦ evenMonomial D d w (J' i) * u J' i, ← coeff_zero_eq_constantCoeff_apply,
      HAdic.coeff_squareParameter, if_pos Even.zero, Nat.zero_div,
      coeff_zero_eq_constantCoeff_apply, List.prod_ofFn, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    obtain ⟨y, hy⟩ := exists_eq_X_smul_of_classicalHom_eq_zero d
      (x := evenMonomial D d w (J' i) * u J' i - evenMonomial D d w (J' i))
      (by rw [map_sub, map_mul, hu, mul_one, sub_self])
    rw [sub_eq_iff_eq_add] at hy
    simp [hy]
  refine linearIndependent_of_triangular_constantCoeff
    (fun J ↦ ∑ i, ∑ l, (J i).2.1 l) Φ (fun J ↦ ?_) fun J J' hne hle ↦ ?_
  · rw [hval]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdiag _
  · rw [hval, Finset.prod_eq_zero_iff]
    by_contra hcon
    push Not at hcon
    refine hne (funext fun i ↦ Classical.byContradiction fun hi ↦ ?_)
    have hge : ∀ j ∈ Finset.univ, ∑ l, (J j).2.1 l ≤ ∑ l, (J' j).2.1 l := fun j _ ↦ by
      by_contra hj
      refine hcon j (Finset.mem_univ j) (hoff _ _ (fun e ↦ hj (le_of_eq ?_)) (le_of_not_ge hj))
      rw [e]
    have heq := (Finset.sum_eq_sum_iff_of_le hge).1 (le_antisymm (Finset.sum_le_sum hge) hle)
    exact hcon i (Finset.mem_univ i) (hoff _ _ hi (heq i (Finset.mem_univ i)).ge)

/-- The monomials `F^(m) K_m Q(κ) E^(n)` are linearly independent in `U_√ℏ`. -/
theorem linearIndependent_rootLeg_evenMonomial (h : IsStandardData D d w) :
    LinearIndependent (PowerSeries k)
      fun J : PBWIndex w ↦ rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J) := by
  have := (linearIndependent_prod_evenMonomial h (n := 1) (fun _ _ ↦ 1) fun _ _ ↦ map_one _).comp
    (Equiv.funUnique (Fin 1) (PBWIndex w)).symm (Equiv.injective _)
  simpa [Function.comp_def, List.ofFn_succ] using this

end Independence

end Canon.FormalQuantumGroup

end
