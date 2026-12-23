import Canon.Lemmas.QuantumAffine.DrinfeldMonomial
import Canon.Lemmas.QuantumAffine.Lowering
import Canon.Lemmas.QuantumAffine.OfModule
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Highest ℓ-weight vectors as common eigenvectors

A highest ℓ-weight vector with polynomials `∏ (1 - b u)` is a common eigenvector with the
eigenvalues of the monomial `∏ Y_{i,b}`, and a simple module is simple for its action.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

/-- The series determined by a product of factors `1 - b u`, at zero and at infinity. -/
theorem eq_series_of_highest {K I : Type*} [Field K] {r : I → Kˣ} {i : I} {μ : Multiset Kˣ}
    {P : Polynomial K}
    (hP : P = (μ.map fun b : Kˣ => 1 - Polynomial.C (b : K) * Polynomial.X).prod)
    {Ψ : ℤˣ → PowerSeries K}
    (h1 : Ψ 1 * ((P.comp (Polynomial.C (r i : K) * Polynomial.X) : Polynomial K) : PowerSeries K) =
      ((Polynomial.C ((r i : K) ^ P.natDegree) *
        P.comp (Polynomial.C (((r i)⁻¹ : Kˣ) : K) * Polynomial.X) : Polynomial K) : PowerSeries K))
    (h2 : Ψ (-1) *
        (((P.comp (Polynomial.C (r i : K) * Polynomial.X)).reverse : Polynomial K) : PowerSeries K) =
      ((Polynomial.C ((r i : K) ^ P.natDegree) *
        (P.comp (Polynomial.C (((r i)⁻¹ : Kˣ) : K) * Polynomial.X)).reverse : Polynomial K) :
          PowerSeries K)) :
    Ψ 1 = ((monomialSeries r i (variablesAt i μ)).toMul : (PowerSeries K)ˣ) ∧
      Ψ (-1) = ((monomialSeriesInfty r i (variablesAt i μ)).toMul : (PowerSeries K)ˣ) := by
  classical
  have hser : ∀ (s : I → Kˣ) (ν : Multiset Kˣ),
      (((monomialSeries s i (variablesAt i ν)).toMul : (PowerSeries K)ˣ) : PowerSeries K) =
        (ν.map fun a => (variableSeries (s i) a : PowerSeries K)).prod := by
    intro s ν
    rw [variablesAt, map_multiset_sum, toMul_multiset_sum, Multiset.map_map, Multiset.map_map,
      ← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [monomialSeries_single]
  have hcomp : ∀ c : Kˣ, P.comp (Polynomial.C (c : K) * Polynomial.X) =
      (μ.map fun b : Kˣ => 1 - Polynomial.C ((b * c : Kˣ) : K) * Polynomial.X).prod := by
    intro c
    rw [hP, Polynomial.multiset_prod_comp, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp [mul_assoc]
  have hne : ∀ b : Kˣ, (1 - Polynomial.C (b : K) * Polynomial.X : Polynomial K) ≠ 0 := fun b h => by
    simpa using congrArg (Polynomial.coeff · 0) h
  have hdeg1 : ∀ b : Kˣ,
      (1 - Polynomial.C (b : K) * Polynomial.X : Polynomial K).natDegree = 1 := fun b => by
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt
      (by simp [Polynomial.natDegree_C_mul_X _ b.ne_zero]),
      Polynomial.natDegree_C_mul_X _ b.ne_zero]
  have hdeg : P.natDegree = Multiset.card μ := by
    rw [hP, Polynomial.natDegree_multiset_prod _ (fun h => by
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
      exact hne b hb), Multiset.map_map]
    simp [hdeg1]
  have hrev : ∀ c : Kˣ, ((P.comp (Polynomial.C (c : K) * Polynomial.X)).reverse : Polynomial K) =
      (μ.map fun b : Kˣ => Polynomial.C (-((b * c : Kˣ) : K)) *
        (1 - Polynomial.C (((b * c)⁻¹ : Kˣ) : K) * Polynomial.X)).prod := by
    intro c
    rw [hcomp]
    clear h1 h2 hP hdeg hcomp hser
    induction μ using Multiset.induction_on with
    | empty => simpa using Polynomial.reverse_C (1 : K)
    | cons b μ ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        Polynomial.reverse_mul_of_domain, ih]
      congr 1
      rw [show Polynomial.C (-((b * c : Kˣ) : K)) *
          (1 - Polynomial.C (((b * c)⁻¹ : Kˣ) : K) * Polynomial.X) =
          Polynomial.X - Polynomial.C ((b * c : Kˣ) : K) by
        rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, Units.mul_inv, map_neg,
          map_neg, Polynomial.C_1]
        ring]
      ext n
      rw [Polynomial.reverse, hdeg1, Polynomial.coeff_reflect]
      rcases n with - | - | n
      · simp [show Polynomial.revAt 1 0 = 1 from rfl, Polynomial.coeff_one]
      · simp [show Polynomial.revAt 1 1 = 0 from rfl, Polynomial.coeff_one, Polynomial.coeff_X]
      · simp [Polynomial.revAt_eq_self_of_lt (show 1 < n + 2 by omega), Polynomial.coeff_one,
          Polynomial.coeff_X]
  refine ⟨?_, ?_⟩
  · rw [hser]
    rw [hcomp, hcomp, hdeg] at h1
    refine mul_right_cancel₀ ?_ (h1.trans ?_)
    · rw [Ne, Polynomial.coe_eq_zero_iff, Multiset.prod_eq_zero_iff]
      intro h
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
      exact hne _ hb
    rw [Polynomial.coe_mul, Polynomial.coe_C, ← Multiset.prod_replicate,
      ← Multiset.map_const', ← Polynomial.coeToPowerSeries.ringHom_apply,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, map_multiset_prod,
      map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map,
      ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, variableSeries,
      Units.val_mul, coe_constUnit]
    rw [show ((1 - Polynomial.C ((b : K) * ((r i : Kˣ) : K)) * Polynomial.X : Polynomial K) :
        PowerSeries K) = (linearUnit (b * r i) : PowerSeries K) by simp,
      Units.inv_mul_cancel_right]
    simp
  · rw [monomialSeriesInfty, AddMonoidHom.comp_apply, invertPoints_variablesAt, hser]
    rw [hrev, hrev, hdeg] at h2
    refine mul_right_cancel₀ ?_ (h2.trans ?_)
    · rw [Ne, Polynomial.coe_eq_zero_iff, Multiset.prod_eq_zero_iff]
      intro h
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp h
      exact mul_ne_zero (by simp) (hne _) hb
    rw [Polynomial.coe_mul, Polynomial.coe_C, ← Multiset.prod_replicate,
      ← Multiset.map_const', ← Polynomial.coeToPowerSeries.ringHom_apply,
      ← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, map_multiset_prod,
      map_multiset_prod, Multiset.map_map, Multiset.map_map, Multiset.map_map, Multiset.map_map,
      ← Multiset.prod_map_mul, ← Multiset.prod_map_mul]
    congr 1
    refine Multiset.map_congr rfl fun b _ => ?_
    simp only [Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, variableSeries,
      Units.val_mul, coe_constUnit, Polynomial.coe_mul, Polynomial.coe_C]
    rw [mul_left_comm (PowerSeries.C (((r i)⁻¹ : Kˣ) : K) * _ * _), show
      ((1 - Polynomial.C (((b * r i)⁻¹ : Kˣ) : K) * Polynomial.X : Polynomial K) :
        PowerSeries K) = (linearUnit (b⁻¹ * (r i)⁻¹) : PowerSeries K) by simp [mul_comm],
      Units.inv_mul_cancel_right, coe_linearUnit]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, ← mul_assoc, ← map_mul, inv_inv]
    congr 1
    · congr 1
      simp only [Units.val_inv_eq_inv_val]
      field_simp
    · simp [mul_comm]

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- A highest ℓ-weight vector is a common eigenvector with the eigenvalues of its monomial. -/
theorem cartan_eq_of_isHighestLWeightVector [Fintype I] (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {P : I → Polynomial ℂ}
    {μ : I → Multiset ℂˣ}
    (hP : ∀ i, P i = ((μ i).map fun b : ℂˣ => 1 - Polynomial.C (b : ℂ) * Polynomial.X).prod)
    {v : V} (hv : IsHighestLWeightVector C q V P v) (y : CartanIndex I) :
    (loopAction C q V hc hq).cartan y v =
      monomialEigen C.d q (∑ i, variablesAt i (μ i)) y • v := by
  classical
  rcases y with ⟨i, n⟩ | ⟨i, n⟩
  all_goals
    obtain ⟨-, Ψ, hΨ, h1, h2⟩ := hv.2.2.2 i
    obtain ⟨e1, e2⟩ := eq_series_of_highest (r := qPow C q) (hP i) h1 h2
  · have := hΨ 1 n
    rw [e1] at this
    simp only [loopAction, Sum.elim_inl, phiMode, Algebra.lsmul_apply, monomialEigen, map_sum]
    rw [Finset.sum_eq_single i (fun j _ h => monomialSeries_variablesAt_ne _ h _)
      fun h => absurd (Finset.mem_univ i) h]
    exact this
  · have := hΨ (-1) n
    rw [e2] at this
    simp only [loopAction, Sum.elim_inr, phiMode, Algebra.lsmul_apply, monomialEigen, map_sum]
    rw [Finset.sum_eq_single i (fun j _ h => ?_) fun h => absurd (Finset.mem_univ i) h]
    · exact this
    · rw [monomialSeriesInfty, AddMonoidHom.comp_apply, invertPoints_variablesAt,
        monomialSeries_variablesAt_ne _ h]

/-- A subspace stable under all the operators of the action is stable under the algebra. -/
theorem smul_mem_of_isStable (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) {N : Submodule ℂ V}
    (hN : (loopAction C q V hc hq).IsStable N) (a : QuantumAffine C q) :
    ∀ v ∈ N, a • v ∈ N := by
  obtain ⟨u, rfl⟩ := mk_surjective a
  induction u using FreeAlgebra.induction with
  | grade0 c =>
    intro v hv
    rw [AlgHom.commutes, algebraMap_smul]
    exact N.smul_mem c hv
  | grade1 g =>
    intro v hv
    rcases g with ⟨s, i, r⟩ | ⟨i, r⟩ | ⟨s, i⟩ | s
    · rcases Int.units_eq_one_or s with rfl | rfl
      exacts [hN.xPlus i r hv, hN.xMinus i r hv]
    · have := (slTwoRelations_node (V := V) hc hq i).imag_mem (phiMode_zero_mul 1 i) (hq i)
        (fun n _ h => hN.cartan (.inl (i, n)) h) (fun n _ h => hN.cartan (.inr (i, n)) h) r.2 v hv
      rw [imagMode, dif_neg r.2] at this
      exact this
    · rcases Int.units_eq_one_or s with rfl | rfl
      · have := hN.cartan (.inl (i, 0)) hv
        simpa [loopAction, phiMode, phi_zero, k, freeK] using! this
      · have := hN.cartan (.inr (i, 0)) hv
        simpa [loopAction, phiMode, phi_zero, k, freeK] using! this
    · rcases Int.units_eq_one_or s with rfl | rfl
      · exact (hc v).symm ▸ hv
      · have h := cHalfPow_smul (V := V) hc (-1) v
        have he : cHalfPow C q (-1) = mk C q (freeC (-1)) := by simp [cHalfPow, freeCPow]
        rw [he] at h
        exact h.symm ▸ hv
  | mul a b ha hb =>
    intro v hv
    rw [map_mul, mul_smul]
    exact ha _ (hb v hv)
  | add a b ha hb =>
    intro v hv
    rw [map_add, add_smul]
    exact N.add_mem (ha v hv) (hb v hv)

/-- A simple module is simple for its action. -/
theorem isSimple_loopAction [IsSimpleModule (QuantumAffine C q) V]
    (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) :
    (loopAction C q V hc hq).IsSimple := by
  intro W hp hm hcar
  let W' : Submodule (QuantumAffine C q) V :=
    { carrier := W
      add_mem' := fun h h' => W.add_mem h h'
      zero_mem' := W.zero_mem
      smul_mem' := fun a v hv => smul_mem_of_isStable hc hq ⟨hp, hm, hcar⟩ a v hv }
  rcases eq_bot_or_eq_top W' with h | h
  · refine Or.inl (eq_bot_iff.mpr fun v hv => ?_)
    have hv' : v ∈ W' := hv
    rw [h, Submodule.mem_bot] at hv'
    exact (Submodule.mem_bot ℂ).mpr hv'
  · exact Or.inr (eq_top_iff.mpr fun v _ => (h.symm ▸ Submodule.mem_top : v ∈ W'))

end QuantumGroup.QuantumAffine
