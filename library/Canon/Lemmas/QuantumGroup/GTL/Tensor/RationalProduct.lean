/-
The product of two sequences whose exponentials are rational.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Rational
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Products of rational exponentials

If `exp (∑ a m t ^ m)` and `exp (∑ b m t ^ m)` are rational then so is `exp (∑ m a m b m t ^ m)`:
in a finite free extension the first is a quotient of products of factors `1 - α t`, and a factor
`1 - α t` turns the second into the inverse of its rescaling by `α`.

## Main results

* `QuantumGroup.GTL.IsRationalExp.pow_mul`, `IsRationalExp.sum`, `isRationalExp_of_algHom`
* `QuantumGroup.GTL.IsRationalExp.natCast_smul_mul`
-/

noncomputable section

open Finset Polynomial

namespace QuantumGroup.GTL

universe u

variable {R : Type u} [CommRing R] [Algebra ℂ R]

/-- A rational series has a denominator with constant term `1`. -/
theorem IsScalarRational.exists_constant_one {F : PowerSeries R} (h : IsScalarRational F) :
    ∃ G : ℂ[X], G.coeff 0 = 1 ∧ ∃ N : R[X],
      F * ((G.map (algebraMap ℂ R) : R[X]) : PowerSeries R) = (N : PowerSeries R) := by
  obtain ⟨G, hG, N, hN⟩ := h
  obtain ⟨G', hG', hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd G hG 0
  rw [map_zero, sub_zero] at hG' hnd
  have h0 : G'.coeff 0 ≠ 0 := fun h0 => hnd (X_dvd_iff.2 h0)
  set k := G.rootMultiplicity 0
  set P : PowerSeries R := F * (((G'.map (algebraMap ℂ R)) : R[X]) : PowerSeries R)
  have hP : P * PowerSeries.X ^ k = (N : PowerSeries R) := by
    rw [← hN, hG']
    simp only [P, Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_X]
    ring
  have hPN : ∀ n, PowerSeries.coeff n P = N.coeff (n + k) := fun n => by
    rw [← Polynomial.coeff_coe, ← hP, PowerSeries.coeff_mul_X_pow]
  refine ⟨C (G'.coeff 0)⁻¹ * G', by simp [h0],
    C (algebraMap ℂ R (G'.coeff 0)⁻¹) * PowerSeries.trunc (N.natDegree + 1) P, ?_⟩
  have hPt : (PowerSeries.trunc (N.natDegree + 1) P : PowerSeries R) = P := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [hPN, coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [Polynomial.map_mul, map_C, Polynomial.coe_mul, Polynomial.coe_mul, hPt]
  simp only [P]
  ring

omit [Algebra ℂ R] in
/-- Rescaling a polynomial. -/
theorem rescale_coe (α : R) (N : R[X]) :
    PowerSeries.rescale α (N : PowerSeries R) = ((N.comp (C α * X) : R[X]) : PowerSeries R) := by
  ext n
  rw [PowerSeries.coeff_rescale, Polynomial.coeff_coe, Polynomial.coeff_coe, comp_C_mul_X_coeff,
    mul_comm]

/-- Multiplying the `m`-th exponent by `α ^ m` rescales the exponential. -/
theorem expSeries_pow_mul (α : R) (e : ℕ → R) :
    expSeries (fun m => α ^ m * e m) = PowerSeries.rescale α (expSeries e) := by
  ext n
  simp only [coeff_expSeries, PowerSeries.coeff_rescale, QuantumAffine.expCoeff, mul_sum,
    mul_smul_comm]
  refine sum_congr rfl fun l _ => congrArg _ ?_
  rw [← PowerSeries.coeff_rescale, map_pow (PowerSeries.rescale α)]
  congr 2
  ext m
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs <;> simp

/-- A rescaled rational exponential is rational. -/
theorem IsRationalExp.pow_mul [FiniteDimensional ℂ R] {e : ℕ → R} (h : IsRationalExp e) (α : R) :
    IsRationalExp fun m => α ^ m * e m := by
  rw [isRationalExp_iff] at h ⊢
  obtain ⟨G, hG, N, hN⟩ := h.exists_constant_one
  set M : R[X] := (G.map (algebraMap ℂ R)).comp (C α * X)
  have hM : PowerSeries.constantCoeff (M : PowerSeries R) = ((1 : Rˣ) : R) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, comp_C_mul_X_coeff,
      coeff_map, hG]
    simp
  have hMU := PowerSeries.mul_invOfUnit (M : PowerSeries R) 1 hM
  have hN' := congrArg (PowerSeries.rescale α) hN
  rw [map_mul, rescale_coe, rescale_coe] at hN'
  have : expSeries (fun m => α ^ m * e m) = ((N.comp (C α * X) : R[X]) : PowerSeries R) *
      PowerSeries.invOfUnit (M : PowerSeries R) 1 := by
    rw [expSeries_pow_mul, ← hN', mul_assoc, hMU, mul_one]
  rw [this]
  exact (isScalarRational_coe _).mul ((isScalarRational_coe M).inv hMU)

/-- The exponential of a sum of logarithms of `1 - α t` is the product of these factors. -/
theorem expSeries_sum_linearLog (s : Multiset R) :
    expSeries (fun m => (s.map (linearLog · m)).sum) =
      (((s.map fun α => 1 - C α * X).prod : R[X]) : PowerSeries R) := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.sum_zero, Multiset.prod_zero, Polynomial.coe_one]
    exact expSeries_zero
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    rw [Polynomial.coe_mul, ← ih, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, ← expSeries_linearLog, ← expSeries_add]
    rfl

omit [Algebra ℂ R] in
/-- A polynomial with constant term `1` whose reverse splits is a product of factors
`1 - α t`. -/
theorem exists_prod_one_sub_of_splits [Nontrivial R] {N : R[X]} (h0 : N.coeff 0 = 1)
    (hs : (N.reflect N.natDegree).Splits) :
    ∃ s : Multiset R, N = (s.map fun α => 1 - C α * X).prod := by
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset'.1 hs
  set k := N.natDegree
  have hlead : (N.reflect k).Monic := monic_of_natDegree_le_of_coeff_eq_one k
    (natDegree_reflect_le.trans (max_self k).le) (by rw [coeff_reflect, revAt_le le_rfl,
      Nat.sub_self, h0])
  rw [hlead.leadingCoeff, map_one, one_mul] at hm
  have hrev : ∀ s : Multiset R, ((s.map (X + C ·)).prod.natDegree = Multiset.card s) ∧
      (s.map (X + C ·)).prod.reflect (Multiset.card s) =
        ((s.map Neg.neg).map fun α => 1 - C α * X).prod := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      refine ⟨?_, ?_⟩
      · rw [(monic_X_add_C a).natDegree_mul (monic_multiset_prod_of_monic _ _
          fun _ _ => monic_X_add_C _), ih.1, natDegree_X_add_C, add_comm]
      · rw [add_comm (Multiset.card s) 1, reflect_mul _ _ (natDegree_X_add_C a).le ih.1.le, ih.2]
        congr 1
        rw [reflect_add, reflect_C, map_neg, neg_mul, sub_neg_eq_add, pow_one,
          show (X : R[X]).reflect 1 = 1 by simp]
  refine ⟨m.map Neg.neg, ?_⟩
  rw [← (hrev m).2, ← (hrev m).1, ← hm]
  have hdeg : (N.reflect k).natDegree = k := le_antisymm
    (natDegree_reflect_le.trans (max_self k).le)
    (le_natDegree_of_ne_zero (by rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, h0]; simp))
  rw [hdeg, reflect_reflect]

/-- In a finite-dimensional extension a rational exponential is a difference of sums of
`linearLog`. -/
theorem IsRationalExp.exists_linearLog [FiniteDimensional ℂ R] {a : ℕ → R} (h : IsRationalExp a) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra ℂ S) (_ : FiniteDimensional ℂ S) (φ : R →ₐ[ℂ] S),
      Function.Injective φ ∧ ∃ s t : Multiset S, ∀ n, φ (a (n + 1)) =
        (s.map (linearLog · (n + 1))).sum - (t.map (linearLog · (n + 1))).sum := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · exact ⟨R, _, _, ‹_›, AlgHom.id ℂ R, Function.injective_id, 0, 0,
      fun n => Subsingleton.elim _ _⟩
  obtain ⟨G, hG, N, hN⟩ := (isRationalExp_iff.1 h).exists_constant_one
  have hN0 : N.coeff 0 = 1 := by
    rw [← Polynomial.coeff_coe, ← hN, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      constantCoeff_expSeries, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, coeff_map, hG, map_one]
  obtain ⟨S, _, _, _, _, _, hsplit⟩ := (monic_of_natDegree_le_of_coeff_eq_one N.natDegree
    (natDegree_reflect_le.trans (max_self N.natDegree).le) (by
      rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self, hN0]) :
        (N.reflect N.natDegree).Monic).exists_splits_map
  let : Algebra ℂ S := ((algebraMap R S).comp (algebraMap ℂ R)).toAlgebra
  have : IsScalarTower ℂ R S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hfin : FiniteDimensional ℂ S := Module.Finite.trans R S
  set φ : R →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ R S
  have hφ : Function.Injective φ := FaithfulSMul.algebraMap_injective R S
  have hdeg : (N.map (φ : R →+* S)).natDegree = N.natDegree :=
    natDegree_map_eq_of_injective hφ N
  obtain ⟨s, hs⟩ := exists_prod_one_sub_of_splits (N := N.map (φ : R →+* S))
    (by rw [coeff_map, hN0, map_one]) (by rw [hdeg, reflect_map]; exact hsplit)
  obtain ⟨t, ht⟩ := exists_prod_one_sub_of_splits hG (IsAlgClosed.splits _)
  refine ⟨S, _, _, hfin, φ, hφ, s, t.map (algebraMap ℂ S), fun n => ?_⟩
  refine eq_sub_of_add_eq ?_
  refine eq_of_expSeries_eq (a := (fun m => φ (a m)) + fun m =>
    ((t.map (algebraMap ℂ S)).map (linearLog · m)).sum)
    (b := fun m => (s.map (linearLog · m)).sum) ?_ n
  rw [expSeries_add, expSeries_sum_linearLog, expSeries_sum_linearLog, ← hs]
  have hN' := congrArg (PowerSeries.map (φ : R →+* S)) hN
  rw [map_mul, ← polynomial_map_coe, ← polynomial_map_coe, Polynomial.map_map,
    φ.comp_algebraMap] at hN'
  have hG' : ((t.map (algebraMap ℂ S)).map fun α => 1 - C α * X).prod =
      G.map (algebraMap ℂ S) := by
    rw [ht, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp
  rw [hG', ← hN']
  congr 1
  ext m
  simp [QuantumAffine.map_expCoeff]

/-- Finite sums of rational exponentials. -/
theorem IsRationalExp.sum {ι : Type*} {S : Finset ι} {f : ι → ℕ → R}
    (h : ∀ x ∈ S, IsRationalExp (f x)) : IsRationalExp fun m => ∑ x ∈ S, f x m := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact isRationalExp_zero
  | insert x S hx ih =>
    simp only [sum_insert hx]
    exact (h x (mem_insert_self _ _)).add (ih fun y hy => h y (mem_insert_of_mem hy))

/-- A sequence in a commutative algebra is rational when its exponential is rational in an algebra
`A`, both sitting in a bigger algebra. -/
theorem isRationalExp_of_algHom {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
    (ι : R →ₐ[ℂ] B) (hι : Function.Injective ι) (ρ : A →ₐ[ℂ] B) {e : ℕ → A} {e' : ℕ → R}
    (he : ∀ m, ι (e' m) = ρ (e m))
    (h : ∃ g : ℂ[X], g ≠ 0 ∧
      LinearRecurrence.IsGeneratingPoly g fun n => QuantumAffine.expCoeff e (n + 1)) :
    IsRationalExp e' := by
  obtain ⟨g, hg, hgp⟩ := h
  refine ⟨g, hg, isGeneratingPoly_iff.2 fun p => hι ?_⟩
  have h1 := map_evalSeq ρ.toLinearMap (fun n => QuantumAffine.expCoeff e (n + 1)) (p * g)
  rw [isGeneratingPoly_iff.1 hgp p, map_zero] at h1
  rw [map_zero]
  refine (map_evalSeq ι.toLinearMap _ (p * g)).trans (Eq.trans ?_ h1.symm)
  refine congrArg (fun c => evalSeq c (p * g)) (funext fun n => ?_)
  simp only [AlgHom.toLinearMap_apply, QuantumAffine.map_expCoeff, he]

/-- **Products of rational exponentials**: with `exp a` and `exp b` also `exp (m a m b m)` is
rational. -/
theorem IsRationalExp.natCast_smul_mul [FiniteDimensional ℂ R] {a b : ℕ → R}
    (ha : IsRationalExp a) (hb : IsRationalExp b) :
    IsRationalExp fun m => (m : ℂ) • (a m * b m) := by
  obtain ⟨S, _, _, _, φ, hφ, s, t, hst⟩ := ha.exists_linearLog
  refine IsRationalExp.of_map hφ ?_
  have hb' := hb.map φ
  have hsum : ∀ s : Multiset S,
      IsRationalExp fun m => (s.map fun α => -(α ^ m * φ (b m))).sum := fun s => by
    induction s using Multiset.induction_on with
    | empty =>
      simp only [Multiset.map_zero, Multiset.sum_zero]
      exact isRationalExp_zero
    | cons α s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact (hb'.pow_mul α).neg.add ih
  refine ((hsum s).sub (hsum t)).congr fun n => ?_
  have hn : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  simp only [map_smul, map_mul, hst, Pi.sub_apply, Nat.cast_succ, sub_mul, smul_sub,
    Multiset.smul_sum, ← Multiset.sum_map_mul_right, Multiset.map_map, Function.comp_def,
    linearLog, neg_mul, smul_neg, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hn, one_smul]

end QuantumGroup.GTL
