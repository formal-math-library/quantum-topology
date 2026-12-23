import Canon.Other.Proofs.Lemmas.Algebra.TopologicalBasis
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.GramMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.PBWSimple
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootCoordinates
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TopologicalPBW
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.CoreSubalgebra
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Uniqueness of coordinates in the core subalgebra

For a word of the longest element of a datum of finite type the rescaled monomials and the dual
family of the clasp element have unique coefficients, so the clasp form is a function.

## Main results

* `Canon.FormalQuantumGroup.coreTensorBasis_coeff_unique`: the coefficients of the rescaled basis.
* `Canon.FormalQuantumGroup.claspDual_coeff_unique`: the coefficients of the dual family.
* `Canon.FormalQuantumGroup.IsClaspValue.unique`: the clasp form is a function.
-/

open PowerSeries Finset

noncomputable section

namespace Canon

variable {k : Type*} [CommRing k]

/-- A functional that isolates one member of a family reads the coefficient of that member off a
sum. -/
theorem HasAdicSum.apply_eq {M : Type*} [AddCommGroup M] [Module (PowerSeries k) M] {ι : Type*}
    [DecidableEq ι] (Φ : M →ₗ[PowerSeries k] PowerSeries k) {f : ι → M} {σ : ι}
    {v : PowerSeries k} (hv : ∀ τ, Φ (f τ) = if τ = σ then v else 0) {c : ι → PowerSeries k}
    {x : M} (h : HasAdicSum (X : PowerSeries k) (fun τ ↦ c τ • f τ) x) : Φ x = c σ * v := by
  ext m
  obtain ⟨s, hs⟩ := h (m + 1)
  obtain ⟨y, hy⟩ := hs (insert σ s) (subset_insert _ _)
  have h' := congrArg Φ hy
  simp only [map_sub, map_sum, map_smul, smul_eq_mul, hv, mul_ite, mul_zero,
    sum_ite_eq', mem_insert_self, if_true] at h'
  rw [← sub_eq_zero, ← map_sub, h', coeff_X_pow_mul', if_neg (by omega)]

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I]

section Ring

variable [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}

omit [DecidableEq I] in
/-- Cartan monomials multiply by adding exponents. -/
theorem cartanMonomial_add (m l : I → ℕ) :
    cartanMonomial a d (m + l) = cartanMonomial a d m * cartanMonomial a d l := by
  simp only [cartanMonomial]
  refine (Finset.noncommProd_congr rfl (g := (fun j ↦ ((d j : k) • H a d j) ^ m j) *
      fun j ↦ ((d j : k) • H a d j) ^ l j) (fun i _ ↦ ?_) _).trans
    (Finset.noncommProd_mul_distrib (fun j ↦ ((d j : k) • H a d j) ^ m j)
      (fun j ↦ ((d j : k) • H a d j) ^ l j) _ _ fun i _ j _ _ ↦ ?_)
  · simp only [Pi.add_apply, Pi.mul_apply, pow_add]
  · exact (((commute_H a d i j).smul_left (d i : k)).smul_right (d j : k)).pow_pow _ _

variable (a d) in
/-- Polynomials evaluated at the Cartan elements `d_j H_j`. -/
private def cartanPolynomial : MvPolynomial I k →ₐ[k] FormalQuantumGroup a d :=
  AddMonoidAlgebra.lift k (FormalQuantumGroup a d) (I →₀ ℕ)
    { toFun := fun e ↦ cartanMonomial a d ⇑e.toAdd
      map_one' := cartanMonomial_zero a
      map_mul' := fun e e' ↦ by rw [toAdd_mul, Finsupp.coe_add, cartanMonomial_add] }

omit [DecidableEq I] in
private theorem cartanPolynomial_monomial (e : I →₀ ℕ) (c : k) :
    cartanPolynomial a d (MvPolynomial.monomial e c) = c • cartanMonomial a d ⇑e :=
  AddMonoidAlgebra.lift_single _ _ _

private theorem cartanPolynomial_X (i : I) :
    cartanPolynomial a d (MvPolynomial.X i) = (d i : k) • H a d i := by
  rw [MvPolynomial.X, cartanPolynomial_monomial, one_smul, cartanMonomial]
  refine (Finset.mul_noncommProd_erase univ (mem_univ i) _ _).symm.trans ?_
  refine (congrArg _ (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ ?_)).trans ?_
  · simp [Finsupp.single_eq_of_ne (mem_erase.1 hj).1]
  · simp

end Ring

variable [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ} {w : List I}

/-- The substitution expressing the elements of the fundamental weights in the Cartan elements. -/
private def weightSubstitution (D : CartanDatum I) (d : I → kˣ) :
    MvPolynomial I k →ₐ[k] MvPolynomial I k :=
  MvPolynomial.aeval fun i ↦
    ∑ j, ((gramMatrix D.a d)⁻¹ i j * ↑(d j)⁻¹) • MvPolynomial.X j

/-- The substitution inverse to `weightSubstitution`. -/
private def rootSubstitution (D : CartanDatum I) (d : I → kˣ) :
    MvPolynomial I k →ₐ[k] MvPolynomial I k :=
  MvPolynomial.aeval fun j ↦
    ∑ i, ((d j : k) * gramMatrix D.a d j i) • MvPolynomial.X i

omit [Algebra ℚ k] in
private theorem rootSubstitution_weightSubstitution (h : IsUnit (gramMatrix D.a d).det)
    (p : MvPolynomial I k) : rootSubstitution D d (weightSubstitution D d p) = p := by
  suffices e : (rootSubstitution D d).comp (weightSubstitution D d) = AlgHom.id k _ from
    AlgHom.congr_fun e p
  refine MvPolynomial.algHom_ext fun i ↦ ?_
  simp only [rootSubstitution, weightSubstitution, AlgHom.comp_apply, MvPolynomial.aeval_X,
    map_sum, map_smul, smul_sum, smul_smul, AlgHom.id_apply]
  rw [sum_comm]
  simp_rw [← sum_smul, mul_assoc, Units.inv_mul_cancel_left, ← Matrix.mul_apply,
    Matrix.nonsing_inv_mul _ h, Matrix.one_apply, ite_smul, one_smul, zero_smul]
  simp

omit [DecidableEq I] [Algebra ℚ k] in
private theorem isHomogeneous_rootSubstitution (e : I →₀ ℕ) :
    (rootSubstitution D d (MvPolynomial.monomial e 1)).IsHomogeneous (∑ i, e i) := by
  rw [rootSubstitution, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
  refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
  have h1 : (∑ l, ((d i : k) * gramMatrix D.a d i l) •
      (MvPolynomial.X l : MvPolynomial I k)).IsHomogeneous 1 :=
    MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦ by
      rw [MvPolynomial.smul_eq_C_mul]
      exact (MvPolynomial.isHomogeneous_X k l).C_mul _
  simpa using h1.pow (e i)

private theorem cartanPolynomial_weightSubstitution (κ : I → ℕ) :
    cartanPolynomial D.a d (weightSubstitution D d
      (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ) 1)) = fundamentalMonomial D d κ := by
  have hX : ∀ i, cartanPolynomial D.a d (weightSubstitution D d (MvPolynomial.X i)) =
      fundamentalH D d i := fun i ↦ by
    simp [weightSubstitution, fundamentalH, cartanPolynomial_X, smul_smul, mul_assoc]
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _,
    ← Finset.noncommProd_eq_prod, fundamentalMonomial, ← AlgHom.comp_apply]
  refine (Finset.map_noncommProd _ _ _ _).trans
    (Finset.noncommProd_congr rfl (fun i _ ↦ ?_) _)
  simp [hX]

/-- The monomial `F^(n) K_n H̆^κ E^(m)` in the PBW monomials. -/
private theorem pbw_fundamental_eq_sum (n m : Fin w.length → ℕ) (κ : I → ℕ) :
    pbwMonomial D d w n 0 0 * fundamentalMonomial D d κ * pbwMonomial D d w 0 0 m =
      ∑ e ∈ (weightSubstitution D d
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ) 1)).support,
        MvPolynomial.coeff e (weightSubstitution D d
          (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ) 1)) •
            pbwMonomial D d w n e m := by
  rw [← cartanPolynomial_weightSubstitution]
  conv_lhs => rw [MvPolynomial.as_sum (weightSubstitution D d _)]
  rw [map_sum, mul_sum, sum_mul]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [cartanPolynomial_monomial, mul_smul_comm, smul_mul_assoc]
  congr 1
  simp [pbwMonomial, mul_assoc]

/-- When the PBW monomials are a topological basis and the Gram matrix is invertible, a functional
isolates each of the monomials in the elements of the fundamental weights. -/
private theorem exists_fundamentalCoordinate
    (hb : IsTopologicalBasis (k := k)
      fun p : PBWIndex w ↦ pbwMonomial D d w p.1 p.2.1 p.2.2)
    (hg : IsUnit (gramMatrix D.a d).det) (J : PBWIndex w) :
    ∃ ψ : FormalQuantumGroup D.a d →ₗ[PowerSeries k] PowerSeries k, ∀ J' : PBWIndex w,
      ψ (pbwMonomial D d w J'.2.2 0 0 * fundamentalMonomial D d J'.2.1 *
        pbwMonomial D d w 0 0 J'.1) = if J' = J then 1 else 0 := by
  classical
  choose χ hχ using IsTopologicalBasis.exists_coordinate hb
  obtain ⟨m, κ, n⟩ := J
  set κf := Finsupp.equivFunOnFinite.symm κ with hκf
  set T : (I →₀ ℕ) → k := fun e ↦
    MvPolynomial.coeff κf (rootSubstitution D d (MvPolynomial.monomial e 1)) with hT
  set S := Finset.finsuppAntidiag (univ : Finset I) (∑ i, κ i) with hS
  refine ⟨∑ e ∈ S, PowerSeries.C (T e) • χ (n, ⇑e, m), fun ⟨m', κ', n'⟩ ↦ ?_⟩
  set P := weightSubstitution D d (MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ') 1)
    with hP
  rw [pbw_fundamental_eq_sum, LinearMap.sum_apply]
  have hχ' : ∀ e f : I →₀ ℕ, χ (n, ⇑e, m) (pbwMonomial D d w n' ⇑f m') =
      if (n', ⇑f, m') = (n, ⇑e, m) then 1 else 0 := fun e f ↦ hχ _ (n', ⇑f, m')
  simp only [LinearMap.smul_apply, map_sum, LinearMap.map_smul_of_tower, smul_eq_mul, ← hP]
  simp only [hχ', Prod.mk.injEq, DFunLike.coe_fn_eq]
  by_cases hnm : n' = n ∧ m' = m
  · obtain ⟨rfl, rfl⟩ := hnm
    simp only [true_and, and_true, smul_ite, smul_zero, mul_ite, mul_zero]
    have hswap : ∀ (a : PowerSeries k) e, ∑ f ∈ P.support,
        (if f = e then a * MvPolynomial.coeff f P • (1 : PowerSeries k) else 0) =
          a * MvPolynomial.coeff e P • (1 : PowerSeries k) := fun a e ↦ by
      rw [sum_ite_eq']
      split_ifs with h
      · rfl
      · simp [MvPolynomial.notMem_support_iff.1 h]
    simp only [hswap]
    have hsum : ∑ e ∈ S, PowerSeries.C (T e) * (MvPolynomial.coeff e P • (1 : PowerSeries k)) =
        PowerSeries.C (∑ e ∈ S, MvPolynomial.coeff e P * T e) := by
      rw [map_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [PowerSeries.smul_eq_C_mul, mul_one, map_mul, mul_comm]
    have hout : ∀ e, e ∉ S → T e = 0 := fun e he ↦ by
      refine (isHomogeneous_rootSubstitution (D := D) (d := d) e).coeff_eq_zero fun h ↦ he ?_
      simp only [hS, Finset.mem_finsuppAntidiag, subset_univ, and_true]
      rw [← h, hκf]
      simp [Finsupp.degree_eq_sum]
    rw [hsum, ← Finset.sum_subset (inter_subset_left (s₂ := P.support))
      fun e heS he ↦ by simp [MvPolynomial.notMem_support_iff.1 fun h ↦ he (mem_inter.2 ⟨heS, h⟩)],
      Finset.sum_subset (inter_subset_right (s₁ := S))
        fun e heP he ↦ by simp [hout e fun h ↦ he (mem_inter.2 ⟨h, heP⟩)]]
    have key : ∑ e ∈ P.support, MvPolynomial.coeff e P * T e =
        MvPolynomial.coeff κf (rootSubstitution D d P) := by
      conv_rhs => rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
      refine sum_congr rfl fun e _ ↦ ?_
      simp only [hT]
      rw [← smul_eq_mul, ← MvPolynomial.coeff_smul, ← map_smul, MvPolynomial.smul_monomial,
        smul_eq_mul, mul_one]
    rw [key, hP, rootSubstitution_weightSubstitution hg, MvPolynomial.coeff_monomial, hκf]
    rcases eq_or_ne κ' κ with rfl | h <;> simp [*]
  · rw [sum_eq_zero fun e _ ↦ ?_, if_neg fun h ↦ hnm ⟨h.2.2, h.1⟩]
    refine sum_eq_zero fun f _ ↦ ?_
    rw [if_neg fun h ↦ hnm ⟨h.1, h.2.2⟩, smul_zero, mul_zero]

variable {h : IsStandardData D d w} (hb : IsTopologicalBasis (k := k)
  fun p : PBWIndex w ↦ pbwMonomial D d w p.1 p.2.1 p.2.2)

include hb in
/-- A functional isolates each rescaled monomial. -/
private theorem exists_coreCoordinate {n : ℕ} (P : Fin n → PBWIndex w) :
    ∃ Φ : RootPower D.a d n →ₗ[PowerSeries k] PowerSeries k, ∀ J : Fin n → PBWIndex w,
      Φ (coreTensorBasis D d w h J) = if J = P then X ^ ∑ i, (P i).degree else 0 := by
  classical
  choose χ hχ using IsTopologicalBasis.exists_coordinate hb
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate fun i ↦ χ (P i)
  refine ⟨Φ, fun J ↦ ?_⟩
  rw [coreTensorBasis, map_smul, hΦ, smul_eq_mul]
  simp only [hχ, List.prod_ofFn]
  by_cases h : J = P
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ i) (if_neg hi), map_zero, mul_zero, if_neg h]

include hb in
/-- The coefficients of an expansion in the rescaled monomials are unique. -/
theorem coreTensorBasis_coeff_unique [IsDomain k] {n : ℕ}
    {c e : (Fin n → PBWIndex w) → PowerSeries k} {x : RootPower D.a d n}
    (hc : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h J) x)
    (he : HasAdicSum (X : PowerSeries k) (fun J ↦ e J • coreTensorBasis D d w h J) x) : c = e := by
  classical
  funext P
  obtain ⟨Φ, hΦ⟩ := exists_coreCoordinate hb P
  exact mul_right_cancel₀ (pow_ne_zero _ X_ne_zero)
    ((hc.apply_eq Φ hΦ).symm.trans (he.apply_eq Φ hΦ))

omit [Fintype I] [DecidableEq I] in
/-- The factors of the clasp element have non-zero constant term. -/
theorem constantCoeff_claspFactor_ne_zero [IsDomain k] [CharZero k] (m : Fin w.length → ℕ) :
    constantCoeff (claspFactor d w m) ≠ 0 := by
  rw [claspFactor, map_prod]
  refine prod_ne_zero_iff.2 fun r _ ↦ ?_
  rw [map_mul, map_prod]
  refine mul_ne_zero ((Units.isUnit _).map _).ne_zero (prod_ne_zero_iff.2 fun j _ h ↦ ?_)
  rw [← coeff_zero_eq_constantCoeff_apply, divX, coeff_mk, zero_add, map_sub, coeff_one, if_neg
    (by omega), zero_sub, neg_eq_zero, Units.val_pow_eq_pow_val, coeff_one_pow,
    constantCoeff_q_eq_one, one_pow, mul_one, mul_eq_zero] at h
  rcases h with h | h
  · exact Nat.cast_ne_zero.2 (by omega) h
  · simp [q, QuantumGroup.formalExp, coeff_rescale, half] at h

omit [DecidableEq I] in
/-- The scalars of the dual family have non-zero constant term. -/
theorem constantCoeff_claspUnit_ne_zero [IsDomain k] [CharZero k] (J : PBWIndex w) :
    constantCoeff (claspUnit D d w J) ≠ 0 := by
  rw [claspUnit, map_mul, map_mul, map_mul, constantCoeff_C]
  refine mul_ne_zero ((Units.isUnit _).map _).ne_zero (mul_ne_zero (mul_ne_zero
    (constantCoeff_claspFactor_ne_zero _) (prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero ?_
      (Units.ne_zero _))) (constantCoeff_claspFactor_ne_zero _))
  exact (IsUnit.map (algebraMap ℚ k) (isUnit_iff_ne_zero.2
    (div_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    ).ne_zero

include hb in
/-- A functional isolates each member of the dual family. -/
theorem exists_claspCoordinate (hg : IsUnit (gramMatrix D.a d).det) [DecidableEq (PBWIndex w)]
    (J : PBWIndex w) :
    ∃ Φ : RootPower D.a d 1 →ₗ[PowerSeries k] PowerSeries k, ∀ J', Φ (claspDual D d w h J') =
      if J' = J then HAdic.squareParameter (k := k) (claspUnit D d w J) * X ^ J.degree else 0 := by
  obtain ⟨ψ, hψ⟩ := exists_fundamentalCoordinate hb hg J
  obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate fun _ : Fin 1 ↦ ψ
  refine ⟨Φ, fun J' ↦ ?_⟩
  have := hΦ fun _ ↦ pbwMonomial D d w J'.2.2 0 0 * fundamentalMonomial D d J'.2.1 *
    pbwMonomial D d w 0 0 J'.1
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_singleton, hψ] at this
  rw [claspDual, map_smul, this, apply_ite (HAdic.squareParameter (k := k)), map_one, map_zero,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with h
  · rw [h]
  · rfl

include hb in
/-- The coefficients of an expansion in the dual family are unique. -/
theorem claspDual_coeff_unique [IsDomain k] [CharZero k] (hg : IsUnit (gramMatrix D.a d).det)
    {c e : PBWIndex w → PowerSeries k} {x : RootPower D.a d 1}
    (hc : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • claspDual D d w h J) x)
    (he : HasAdicSum (X : PowerSeries k) (fun J ↦ e J • claspDual D d w h J) x) : c = e := by
  classical
  funext J
  obtain ⟨Φ, hΦ⟩ := exists_claspCoordinate hb hg J
  have hinj : Function.Injective (HAdic.squareParameter (k := k) (A := k)) := fun u u' h ↦ by
    simpa [HAdic.evenPart_squareParameter] using congrArg HAdic.evenPart h
  exact mul_right_cancel₀ (mul_ne_zero ((map_ne_zero_iff _ hinj).2 fun h ↦
      constantCoeff_claspUnit_ne_zero J (by rw [h, map_zero]))
    (pow_ne_zero _ X_ne_zero)) ((hc.apply_eq Φ hΦ).symm.trans (he.apply_eq Φ hΦ))

omit [Algebra ℚ k] in
/-- A series divisible by every power of the parameter vanishes. -/
theorem series_eq_zero (z : PowerSeries k)
    (h : ∀ N : ℕ, ∃ y, z = (X : PowerSeries k) ^ N • y) : z = 0 := by
  ext m
  obtain ⟨y, rfl⟩ := h (m + 1)
  rw [smul_eq_mul, coeff_X_pow_mul', if_neg (by omega), map_zero]

include hb in
/-- The clasp form is a function. -/
theorem IsClaspValue.unique [IsDomain k] [CharZero k] (hg : IsUnit (gramMatrix D.a d).det)
    {x y : RootPower D.a d 1} {z z' : PowerSeries k} (h : IsClaspValue D d w x y z)
    (h' : IsClaspValue D d w x y z') : z = z' := by
  obtain ⟨hs, e, c, he, -, hc, hz⟩ := h
  obtain ⟨hs', e', c', he', -, hc', hz'⟩ := h'
  obtain rfl := claspDual_coeff_unique hb hg he he'
  have ext1 : ∀ c : PBWIndex w → PowerSeries k,
      HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w hs fun _ ↦ J) y →
      HasAdicSum (X : PowerSeries k)
        (fun J : Fin 1 → PBWIndex w ↦ c (J 0) • coreTensorBasis D d w hs J) y := fun c hc ↦ by
    convert hc.comp_equiv (Equiv.funUnique (Fin 1) (PBWIndex w)) using 2 with J
    simp [Function.comp, Equiv.funUnique, show (fun _ ↦ J 0) = J from
      funext fun i ↦ congrArg J (Subsingleton.elim _ _)]
  have hce : c = c' := funext fun J ↦
    congrFun (coreTensorBasis_coeff_unique hb (ext1 c hc) (ext1 c' hc')) fun _ ↦ J
  subst hce
  exact hz.unique series_eq_zero hz'

end FormalQuantumGroup

end Canon

end
