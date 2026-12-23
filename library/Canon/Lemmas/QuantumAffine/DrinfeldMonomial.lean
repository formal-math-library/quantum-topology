import Canon.Lemmas.QuantumAffine.MonomialSeries
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The monomial of a Drinfeld polynomial

A monic polynomial with roots `z` and nonzero constant term gives, through
`q ^ N R (q⁻² u) / R (u)` expanded at zero and at infinity, the series of the monomial with the
variables at the points `(q z)⁻¹` of one node.
-/

open Polynomial

namespace QuantumAffine

variable {K I : Type*} [Field K]

/-- The exponent vector of a product of variables at node `i`. -/
noncomputable def variablesAt (i : I) (μ : Multiset Kˣ) : I × Kˣ →₀ ℤ :=
  (μ.map fun a => Finsupp.single (i, a) 1).sum

/-- A product of variables is dominant. -/
theorem variablesAt_nonneg (i : I) (μ : Multiset Kˣ) : 0 ≤ variablesAt i μ := by
  induction μ using Multiset.induction_on with
  | empty => simp [variablesAt]
  | cons a μ ih =>
    simp only [variablesAt, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    exact add_nonneg (by classical exact fun x => by rw [Finsupp.single_apply]; split_ifs <;> simp) ih

/-- The series of variables at another node is trivial. -/
theorem monomialSeries_variablesAt_ne (r : I → Kˣ) {i j : I} (h : i ≠ j) (μ : Multiset Kˣ) :
    monomialSeries r j (variablesAt i μ) = 0 := by
  classical
  rw [variablesAt, map_multiset_sum, Multiset.map_map]
  refine Multiset.sum_eq_zero fun x hx => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hx
  rw [Function.comp_apply, monomialSeries_single, if_neg h, ofMul_one, smul_zero]

/-- Inverting the points of variables at one node. -/
theorem invertPoints_variablesAt (i : I) (μ : Multiset Kˣ) :
    invertPoints (variablesAt i μ) = variablesAt i (μ.map (·⁻¹)) := by
  simp only [variablesAt, map_multiset_sum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ?_
  simp [invertPoints, Finsupp.mapDomain.addMonoidHom_apply]

/-- A monic polynomial with nonzero constant term is a product of `X - z`, `z ≠ 0`. -/
theorem exists_roots_of_monic [IsAlgClosed K] {R : K[X]} (hR : R.Monic) (h0 : R.coeff 0 ≠ 0) :
    ∃ M : Multiset Kˣ, R = (M.map fun z : Kˣ => X - C (z : K)).prod := by
  have hz : ∀ z ∈ R.roots, z ≠ 0 := fun z hz h => h0 (by
    subst h
    rw [coeff_zero_eq_eval_zero]
    exact isRoot_of_mem_roots hz)
  refine ⟨R.roots.attach.map fun z => Units.mk0 z.1 (hz z.1 z.2), ?_⟩
  rw [Multiset.map_map]
  conv_lhs => rw [(IsAlgClosed.splits R).eq_prod_roots_of_monic hR]
  conv_lhs => rw [← Multiset.attach_map_val R.roots, Multiset.map_map]
  rfl

/-- A factorwise functional equation passes to products. -/
theorem prod_mul_prod_eq {ι R : Type*} [CommRing R] (ρ : R →+* R) (c : R) (f g : ι → R)
    (h : ∀ z, f z * g z = c * ρ (g z)) (M : Multiset ι) :
    (M.map f).prod * (M.map g).prod = c ^ Multiset.card M * ρ (M.map g).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons z M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', map_mul]
    linear_combination ((M.map f).prod * (M.map g).prod) * h z + (c * ρ (g z)) * ih

/-- The functional equation of one variable at zero. -/
theorem variableSeries_mul_X_sub_C (q z : Kˣ) :
    (variableSeries q (z⁻¹ * q⁻¹) : PowerSeries K) * (PowerSeries.X - PowerSeries.C (z : K)) =
      PowerSeries.C (q : K) *
        PowerSeries.rescale ((q : K) ^ 2)⁻¹ (PowerSeries.X - PowerSeries.C (z : K)) := by
  have hX : PowerSeries.X - PowerSeries.C (z : K) =
      (linearUnit (z⁻¹ * q⁻¹ * q) : PowerSeries K) * PowerSeries.C (-(z : K)) := by
    rw [coe_linearUnit, inv_mul_cancel_right, sub_mul, one_mul, mul_right_comm, ← map_mul,
      mul_neg, Units.inv_mul, map_neg, map_neg, map_one]
    ring
  have hc : PowerSeries.rescale ((q : K) ^ 2)⁻¹ (PowerSeries.C (z : K)) =
      PowerSeries.C (z : K) := by
    ext n
    rcases n with - | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  rw [map_sub, PowerSeries.rescale_X, hc]
  conv_lhs => rw [hX]
  rw [variableSeries, Units.val_mul, Units.val_mul, mul_assoc, mul_assoc,
    Units.inv_mul_cancel_left, coe_constUnit, coe_linearUnit]
  have : ((z⁻¹ * q⁻¹ * q⁻¹ : Kˣ) : K) * -(z : K) = -((q : K) ^ 2)⁻¹ := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  rw [sub_mul, one_mul, mul_right_comm, ← map_mul, this, map_neg, map_neg]
  ring

/-- The functional equation of one variable at infinity. -/
theorem variableSeries_inv_mul_one_sub (q z : Kˣ) :
    (variableSeries q⁻¹ (z * q) : PowerSeries K) *
        (1 - PowerSeries.C (z : K) * PowerSeries.X) =
      PowerSeries.C (q : K)⁻¹ *
        PowerSeries.rescale ((q : K) ^ 2) (1 - PowerSeries.C (z : K) * PowerSeries.X) := by
  have hc : PowerSeries.rescale ((q : K) ^ 2) (PowerSeries.C (z : K)) =
      PowerSeries.C (z : K) := by
    ext n
    rcases n with - | n <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  rw [map_sub, map_one, map_mul, PowerSeries.rescale_X, hc]
  rw [variableSeries, Units.val_mul, Units.val_mul, inv_inv,
    show (1 - PowerSeries.C (z : K) * PowerSeries.X) =
      (linearUnit (z * q * q⁻¹) : PowerSeries K) by rw [coe_linearUnit, mul_inv_cancel_right],
    Units.inv_mul_cancel_right, coe_constUnit, coe_linearUnit, Units.val_inv_eq_inv_val,
    ← mul_assoc (PowerSeries.C (z : K)), ← map_mul]
  simp [Units.val_mul, sq, mul_assoc]

/-- The series of the monomial of a monic polynomial with nonzero constant term, at zero and at
infinity. -/
theorem exists_variables_of_drinfeld [IsAlgClosed K] {q : Kˣ} {R : K[X]} (hR : R.Monic)
    (h0 : R.coeff 0 ≠ 0) {Ψ Ψm : PowerSeries K}
    (h1 : Ψ * (R : PowerSeries K) = PowerSeries.C ((q : K) ^ R.natDegree) *
      PowerSeries.rescale ((q : K) ^ 2)⁻¹ (R : PowerSeries K))
    (h2 : Ψm * (R.reflect R.natDegree : PowerSeries K) =
      PowerSeries.C ((q : K) ^ R.natDegree)⁻¹ *
        PowerSeries.rescale ((q : K) ^ 2) (R.reflect R.natDegree : PowerSeries K)) :
    ∃ μ : Multiset Kˣ, ∀ (r : I → Kˣ) (i : I), r i = q →
      Ψ = ((monomialSeries r i (variablesAt i μ)).toMul : (PowerSeries K)ˣ) ∧
      Ψm = ((monomialSeriesInfty r i (variablesAt i μ)).toMul : (PowerSeries K)ˣ) := by
  classical
  obtain ⟨M, rfl⟩ := exists_roots_of_monic hR h0
  refine ⟨M.map fun z => z⁻¹ * q⁻¹, fun r i hri => ?_⟩
  have hser : ∀ (s : I → Kˣ) (ν : Multiset Kˣ),
      (((monomialSeries s i (variablesAt i ν)).toMul : (PowerSeries K)ˣ) : PowerSeries K) =
        (ν.map fun a => (variableSeries (s i) a : PowerSeries K)).prod := by
    intro s ν
    rw [variablesAt, map_multiset_sum, toMul_multiset_sum, Multiset.map_map, Multiset.map_map,
      ← Units.coeHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [monomialSeries_single]
  have hdeg : (M.map fun z : Kˣ => X - C (z : K)).prod.natDegree = Multiset.card M := by
    rw [natDegree_multiset_prod_of_monic, Multiset.map_map]
    · simp
    · simp only [Multiset.mem_map, forall_exists_index, and_imp]
      rintro f z - rfl
      exact monic_X_sub_C _
  have hrev : (M.map fun z : Kˣ => X - C (z : K)).prod.reverse =
      (M.map fun z : Kˣ => 1 - C (z : K) * X).prod := by
    clear hR h0 h1 h2 hdeg
    induction M using Multiset.induction_on with
    | empty => simpa using Polynomial.reverse_C (1 : K)
    | cons z N ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        reverse_mul_of_domain, ih]
      congr 1
      ext n
      rw [reverse, natDegree_X_sub_C, coeff_reflect]
      rcases n with - | - | n
      · simp [show revAt 1 0 = 1 from rfl]
      · simp [show revAt 1 1 = 0 from rfl, coeff_X, coeff_one]
      · simp [revAt_eq_self_of_lt (show 1 < n + 2 by omega), coeff_X, coeff_one]
  have hcoe : (((M.map fun z : Kˣ => X - C (z : K)).prod : K[X]) : PowerSeries K) =
        (M.map fun z : Kˣ => PowerSeries.X - PowerSeries.C (z : K)).prod := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def]
  have hcoe' : (((M.map fun z : Kˣ => 1 - C (z : K) * X).prod : K[X]) : PowerSeries K) =
        (M.map fun z : Kˣ => 1 - PowerSeries.C (z : K) * PowerSeries.X).prod := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def]
  have k1 := prod_mul_prod_eq (PowerSeries.rescale ((q : K) ^ 2)⁻¹) (PowerSeries.C (q : K))
    (fun z => (variableSeries q (z⁻¹ * q⁻¹) : PowerSeries K))
    (fun z : Kˣ => PowerSeries.X - PowerSeries.C (z : K)) (variableSeries_mul_X_sub_C q) M
  have k2 := prod_mul_prod_eq (PowerSeries.rescale ((q : K) ^ 2)) (PowerSeries.C (q : K)⁻¹)
    (fun z => (variableSeries q⁻¹ (z * q) : PowerSeries K))
    (fun z : Kˣ => 1 - PowerSeries.C (z : K) * PowerSeries.X) (variableSeries_inv_mul_one_sub q) M
  rw [hdeg, map_pow, hcoe, ← k1, ← hcoe] at h1
  have hrefl : reflect (M.map fun z : Kˣ => X - C (z : K)).prod.natDegree
      (M.map fun z : Kˣ => X - C (z : K)).prod = (M.map fun z : Kˣ => 1 - C (z : K) * X).prod :=
    hrev
  rw [hrefl, hdeg, ← inv_pow, map_pow, hcoe', ← k2] at h2
  refine ⟨?_, ?_⟩
  · rw [hser, hri, Multiset.map_map]
    exact mul_right_cancel₀ (fun h => hR.ne_zero (Polynomial.coe_eq_zero_iff.mp h)) h1
  · rw [monomialSeriesInfty, AddMonoidHom.comp_apply, invertPoints_variablesAt, hser, hri,
      Multiset.map_map, Multiset.map_map]
    refine (mul_right_cancel₀ ?_ h2).trans ?_
    · refine Multiset.prod_ne_zero fun h => ?_
      obtain ⟨z, -, hz⟩ := Multiset.mem_map.mp h
      exact one_ne_zero (α := K) (by simpa using congrArg PowerSeries.constantCoeff hz)
    · congr 1
      exact Multiset.map_congr rfl fun z _ => by simp [Function.comp, mul_comm]

end QuantumAffine
