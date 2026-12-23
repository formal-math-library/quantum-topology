/-
The pairing of two logarithms that enters the factors of the meromorphic tensor structure.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LogCommutator
import Canon.Lemmas.QuantumGroup.GTL.Tensor.PairGeom
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The pairing of two logarithms has a rational exponential

`pairCoeff δ t t'` is the bilinear pairing which sends the sequences `α ^ (p + 1) / (p + 1)` and
`β ^ (q + 1) / (q + 1)` to a combination of the logarithms of four linear factors
(`GTL.pairCoeff_geomSeq`).  The pairing of the logarithms of two rational series therefore has a
rational exponential.

## Main results

* `QuantumGroup.GTL.exists_logCoeff_eq_sum`: after a finite extension of the algebra the
  logarithm of a rational series is a difference of sums of geometric sequences.
* `QuantumGroup.GTL.isRationalExp_pairCoeff`
-/

noncomputable section

open Finset Polynomial LinearRecurrence

namespace QuantumGroup.GTL

universe u

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- **The pairing of two sums of geometric sequences has a rational exponential.** -/
theorem isRationalExp_pairCoeff_geomSum [FiniteDimensional ℂ R] (δ : ℂ) (u v : Multiset R) :
    IsRationalExp (pairCoeff δ (geomSum u) (geomSum v)) := by
  have h0 : ∀ t : ℕ → R, IsRationalExp (pairCoeff δ (geomSum 0) t) ∧
      IsRationalExp (pairCoeff δ t (geomSum 0)) := fun t =>
    ⟨isRationalExp_zero.congr fun n => by simp [pairCoeff, geomSum],
      isRationalExp_zero.congr fun n => by simp [pairCoeff, geomSum]⟩
  induction u using Multiset.induction_on with
  | empty => exact (h0 _).1
  | cons α u hu =>
    rw [geomSum_cons, pairCoeff_add_left]
    refine IsRationalExp.add ?_ hu
    clear hu
    induction v using Multiset.induction_on with
    | empty => exact (h0 _).2
    | cons β v hv =>
      rw [geomSum_cons, pairCoeff_add_right, pairCoeff_geomSeq]
      exact (((isRationalExp_linearLog _).add (isRationalExp_linearLog _)).sub
        ((isRationalExp_linearLog _).add (isRationalExp_linearLog _))).add hv

omit [Algebra ℂ R] in
/-- The reversed product of linear factors. -/
private theorem reflect_prod_X_sub_C (s : Multiset R) :
    ((s.map fun a => X - C a).prod).reflect (Multiset.card s) =
      (s.map fun a => 1 - C a * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ((s.map fun a => X - C a).prod).natDegree ≤ Multiset.card s :=
      (natDegree_multiset_prod_le _).trans
        ((Multiset.sum_le_card_nsmul _ 1 fun n hn => by
          obtain ⟨a, -, rfl⟩ := by simpa only [Multiset.map_map, Multiset.mem_map] using hn
          exact natDegree_X_sub_C_le a).trans (by simp))
    have ha : (X - C a).reflect 1 = 1 - C a * X := by
      rw [sub_eq_add_neg, ← C_neg, reflect_add, reflect_one_X, reflect_C, C_neg, pow_one, neg_mul,
        sub_eq_add_neg]
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm,
      reflect_mul _ _ (natDegree_X_sub_C_le a) hs, ha, ih, Multiset.map_cons, Multiset.prod_cons]

/-- The exponential of a sum of geometric sequences, negated. -/
private theorem expSeries_neg_geomSum (s : Multiset R) :
    expSeries (fun m => -geomSum s (m - 1)) =
      (((s.map fun a => 1 - C a * X).prod : R[X]) : PowerSeries R) := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero, Multiset.prod_zero, Polynomial.coe_one,
      ← expSeries_zero (R := R)]
    exact expSeries_congr fun n => by simp [geomSum]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul, ← ih, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
      ← expSeries_linearLog, ← expSeries_add]
    refine expSeries_congr fun n => ?_
    simp [geomSum, linearLog, geomSeq, add_comm]

/-- **The logarithm of a rational series over a finite extension.** -/
theorem exists_logCoeff_eq_sum {R : Type u} [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    {S : ℕ → R} (h0 : S 0 = 1)
    (hS : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => S (n + 1)) :
    ∃ (R' : Type u) (_ : CommRing R') (_ : Algebra ℂ R') (_ : FiniteDimensional ℂ R')
      (φ : R →ₐ[ℂ] R'), Function.Injective φ ∧
      ∃ u v : Multiset R', ∀ p, φ (logCoeff S (p + 1)) = geomSum u p - geomSum v p := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact ⟨R, inferInstance, inferInstance, inferInstance, AlgHom.id ℂ R,
      Function.injective_id, 0, 0, fun p => Subsingleton.elim _ _⟩
  obtain ⟨g, hg0, hg⟩ := hS
  set g₁ : ℂ[X] := g * C g.leadingCoeff⁻¹ with hg₁
  have hm : g₁.Monic := monic_mul_leadingCoeff_inv hg0
  have hgen : ∀ h : ℂ[X], evalSeq (fun n => S (n + 1)) (h * g₁) = 0 := fun h => by
    rw [hg₁, mul_comm g, ← mul_assoc]
    exact isGeneratingPoly_iff.1 hg _
  set k := g₁.natDegree
  set P : PowerSeries R :=
    PowerSeries.mk S * (((g₁.reflect k).map (algebraMap ℂ R) : R[X]) : PowerSeries R) with hP
  set N : R[X] := PowerSeries.trunc (k + 1) P
  have hPN : P = (N : PowerSeries R) := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [show n = n - k - 1 + k + 1 by omega, hP, coeff_mul_reflect _ le_rfl]
      exact hgen _
  have hN0 : N.coeff 0 = 1 := by
    have h := congrArg PowerSeries.constantCoeff hPN
    rw [hP, map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe,
      PowerSeries.constantCoeff_mk, h0, one_mul, Polynomial.coeff_map, coeff_reflect,
      revAt_zero, coeff_natDegree, hm.leadingCoeff, map_one] at h
    exact h.symm
  have hNk : N.natDegree ≤ k := Nat.lt_succ_iff.1 (PowerSeries.natDegree_trunc_lt P k)
  set N' : R[X] := N.reflect k
  have hN'k : N'.natDegree ≤ k :=
    natDegree_reflect_le.trans (max_le le_rfl hNk)
  have hN'c : N'.coeff k = 1 := by simp [N', hN0]
  have hN' : N'.Monic := monic_of_natDegree_le_of_coeff_eq_one k hN'k hN'c
  obtain ⟨R', _, _, _, _, _, hsplit⟩ := hN'.exists_splits_map
  algebraize [(algebraMap R R').comp (algebraMap ℂ R)]
  have : FiniteDimensional ℂ R' := Module.Finite.trans R R'
  refine ⟨R', ‹_›, inferInstance, ‹_›, IsScalarTower.toAlgHom ℂ R R',
    FaithfulSMul.algebraMap_injective R R', ?_⟩
  set φ := IsScalarTower.toAlgHom ℂ R R'
  have hφ : ((φ : R →+* R')) = algebraMap R R' := RingHom.ext fun x => rfl
  -- the roots
  obtain ⟨s, hs⟩ := splits_iff_exists_multiset.1 hsplit
  rw [(hN'.map _).leadingCoeff, map_one, one_mul] at hs
  obtain ⟨r, hr⟩ := splits_iff_exists_multiset.1 (IsAlgClosed.splits g₁)
  rw [hm.leadingCoeff, map_one, one_mul] at hr
  have hcardr : Multiset.card r = k := by
    rw [show k = g₁.natDegree from rfl, hr, natDegree_multiset_prod_X_sub_C_eq_card]
  have hcards : Multiset.card s = k := by
    rw [← natDegree_multiset_prod_X_sub_C_eq_card (R := R') s, ← hs, hN'.natDegree_map]
    exact natDegree_eq_of_le_of_coeff_ne_zero hN'k (by rw [hN'c]; exact one_ne_zero)
  refine ⟨r.map (algebraMap ℂ R'), s, fun p => ?_⟩
  have hser : expSeries (fun m => φ (logCoeff S m)) = PowerSeries.mk fun n => φ (S n) := by
    ext n
    rw [coeff_expSeries, PowerSeries.coeff_mk, ← QuantumAffine.map_expCoeff,
      expCoeff_logCoeff h0]
  have hG : ((g₁.reflect k).map (algebraMap ℂ R)).map (φ : R →+* R') =
      ((r.map (algebraMap ℂ R')).map fun a => 1 - C a * X).prod := by
    rw [Polynomial.map_map, φ.comp_algebraMap, ← reflect_map, hr, Polynomial.map_multiset_prod,
      Multiset.map_map]
    simp only [Function.comp_def, Polynomial.map_sub, map_X, map_C]
    rw [← hcardr, ← Multiset.card_map (algebraMap ℂ R'), ← reflect_prod_X_sub_C, Multiset.map_map]
    rfl
  have hNN : N.map (φ : R →+* R') = (s.map fun a => 1 - C a * X).prod := by
    rw [← reflect_prod_X_sub_C, ← hs, hcards, reflect_map, hφ]
    congr 1
    exact reflect_reflect.symm
  have h := congrArg (PowerSeries.map (φ : R →+* R')) hPN
  rw [hP, map_mul, ← polynomial_map_coe, ← polynomial_map_coe, hG, hNN,
    show PowerSeries.map (φ : R →+* R') (PowerSeries.mk S) = PowerSeries.mk fun n => φ (S n) by
      ext n; simp,
    ← hser, ← expSeries_neg_geomSum, ← expSeries_neg_geomSum, ← expSeries_add] at h
  have := eq_of_expSeries_eq h p
  simp only [Pi.add_apply, Nat.add_sub_cancel] at this
  linear_combination this

/-- **The pairing of the logarithms of two rational series has a rational exponential.** -/
theorem isRationalExp_pairCoeff [FiniteDimensional ℂ R] (δ : ℂ) {S S' : ℕ → R} (h0 : S 0 = 1)
    (h0' : S' 0 = 1) (hS : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => S (n + 1))
    (hS' : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g fun n => S' (n + 1)) :
    IsRationalExp (pairCoeff δ (fun p => logCoeff S (p + 1)) fun q => logCoeff S' (q + 1)) := by
  obtain ⟨R₁, _, _, _, φ, hφ, u, v, huv⟩ := exists_logCoeff_eq_sum h0 hS
  obtain ⟨g, hg0, hg⟩ := hS'
  obtain ⟨R₂, _, _, _, ψ, hψ, u', v', huv'⟩ :=
    exists_logCoeff_eq_sum (S := fun n => φ (S' n)) (by simp [h0']) ⟨g, hg0,
      isGeneratingPoly_iff.2 fun h => by
        have := map_evalSeq φ.toLinearMap (fun n => S' (n + 1)) (h * g)
        rw [isGeneratingPoly_iff.1 hg h, map_zero] at this
        exact this.symm⟩
  refine IsRationalExp.of_map (φ := ψ.comp φ) (hψ.comp hφ) ?_
  refine IsRationalExp.congr (a := pairCoeff δ (geomSum (u.map ψ) - geomSum (v.map ψ))
    (geomSum u' - geomSum v')) ?_ fun n => ?_
  · rw [pairCoeff_sub_sub]
    exact ((isRationalExp_pairCoeff_geomSum δ _ _).sub (isRationalExp_pairCoeff_geomSum δ _ _)).sub
      ((isRationalExp_pairCoeff_geomSum δ _ _).sub (isRationalExp_pairCoeff_geomSum δ _ _))
  · rw [map_pairCoeff]
    congr 1 <;> funext p
    · simp [huv, map_geomSum]
    · rw [AlgHom.comp_apply, map_logCoeff, huv']
      rfl

end QuantumGroup.GTL
