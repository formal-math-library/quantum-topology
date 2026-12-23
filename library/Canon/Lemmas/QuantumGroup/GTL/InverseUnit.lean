/-
Where the inverse of a rational series is regular.
-/
import Canon.Lemmas.QuantumGroup.GTL.InversePoles
import Canon.Lemmas.QuantumGroup.GTL.Tensor.LoopTensor
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MatrixPolynomialAlgebra
import Mathlib.RingTheory.AlgebraTower
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Regular points of an inverse series

Where a rational series with commuting coefficients is regular, its inverse is regular exactly when
the value of the series is invertible.  So off the poles of `ξ_i(u)` the poles of `ξ_i(u)⁻¹` are the
points where `ξ_i(u)` is not invertible.

## Main statements

* `QuantumGroup.GTL.isUnit_value_iff_notMem_poles`
* `QuantumGroup.GTL.isUnit_xiField_iff_notMem_poles`
-/

noncomputable section

open Polynomial LinearRecurrence Finset

namespace QuantumGroup.GTL

section Commutative

variable {R : Type*} [CommRing R] [Algebra ℂ R] {S : ℕ → R} {g : ℂ[X]}

/-- The polynomial `g(u) S(u)` of a series with the generating polynomial `g`, in reverse order the
product of the series with the reversed polynomial; its values are those of the series times `g`. -/
theorem exists_numerator (hgen : IsGeneratingPoly g fun n => S (n + 1)) :
    ∃ N : R[X], N.natDegree ≤ g.natDegree ∧
      PowerSeries.mk S * (((g.reflect g.natDegree).map (algebraMap ℂ R) : R[X]) : PowerSeries R) =
        ((N.reflect g.natDegree : R[X]) : PowerSeries R) ∧
      ∀ u, N.eval (algebraMap ℂ R u) =
        g.eval u • S 0 + RationalSeries.numerator (fun n => S (n + 1)) g u := by
  set d := g.natDegree
  set P := PowerSeries.mk S * (((g.reflect d).map (algebraMap ℂ R) : R[X]) : PowerSeries R)
  set N : R[X] := ∑ k ∈ range (d + 1), g.coeff k • ∑ r ∈ range (k + 1), C (S r) * X ^ (k - r)
  have hd : N.natDegree ≤ d := natDegree_sum_le_of_forall_le _ _ fun k hk =>
    (natDegree_smul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun r _ =>
      (natDegree_C_mul_X_pow_le _ _).trans (by rw [mem_range] at hk; omega))
  refine ⟨N, hd, ?_, fun u => ?_⟩
  · ext n
    rw [Polynomial.coeff_coe, coeff_reflect]
    rcases le_or_gt n d with hn | hn
    · rw [revAt_le hn, PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [N, finsetSum_coeff, Polynomial.coeff_smul, coeff_C_mul_X_pow, smul_sum]
      rw [← sum_subset (Finset.subset_range.2 fun k hk => ?_ :
        (range (n + 1)).image (fun a => d - n + a) ⊆ range (d + 1)) fun k hk hk' => ?_]
      rotate_left
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hk
        rw [mem_range] at ha
        omega
      · refine sum_eq_zero fun r hr => ?_
        rw [if_neg, smul_zero]
        intro e
        refine hk' (mem_image.2 ⟨k - (d - n), ?_, ?_⟩)
        all_goals simp only [mem_range] at hk hr ⊢; omega
      rw [sum_image fun a _ b _ (h : d - n + a = d - n + b) => by omega]
      refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      rw [sum_eq_single a (fun r hr hra => by
        rw [mem_range] at hr; rw [if_neg (by omega), smul_zero]) (fun h =>
            absurd (mem_range.2 (by omega)) h),
        if_pos (by omega), PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_map, coeff_reflect,
        revAt_le (by omega), Algebra.smul_def, mul_comm]
      congr 3
      omega
    · have : revAt d n = n := by
        change (if n ≤ d then d - n else n) = n
        rw [if_neg (by omega)]
      rw [this, coeff_eq_zero_of_natDegree_lt (by omega),
        show n = n - d - 1 + d + 1 by omega, coeff_mul_reflect _ le_rfl]
      exact isGeneratingPoly_iff.1 hgen _
  · simp only [N, eval_finsetSum, eval_smul, eval_mul, eval_C, eval_pow, eval_X, ← map_pow]
    rw [RationalSeries.numerator, g.sum_over_range' (fun n => by simp) (d + 1) (by omega),
      g.eval_eq_sum_range, sum_smul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_range_succ', smul_add, add_comm, ← smul_smul]
    refine congrArg₂ (· + ·) (congrArg _ ?_) (congrArg _ (sum_congr rfl fun r hr => ?_))
    · rw [Nat.sub_zero, mul_comm, Algebra.smul_def]
    · rw [Nat.sub_add_eq, Nat.sub_right_comm, mul_comm, Algebra.smul_def]

/-- A polynomial invertible at `u` divides a scalar polynomial without the root `u`. -/
theorem exists_scalar_multiple [FiniteDimensional ℂ R] (N : R[X]) {u : ℂ}
    (hu : IsUnit (N.eval (algebraMap ℂ R u))) :
    ∃ h : ℂ[X], h.eval u ≠ 0 ∧ ∃ M : R[X], N * M = h.map (algebraMap ℂ R) := by
  set b := Module.finBasis ℂ R
  set L := Algebra.leftMulMatrix b
  set Nm := matPolyEquiv.symm (N.map L.toRingHom)
  refine ⟨Nm.det, ?_, ?_⟩
  · have he : Nm.map (eval u) = L (N.eval (algebraMap ℂ R u)) := by
      have : matPolyEquiv Nm = N.map L.toRingHom := AlgEquiv.apply_symm_apply _ _
      ext i j
      rw [Matrix.map_apply, ← matPolyEquiv_eval, this,
        show Matrix.scalar _ u = L.toRingHom (algebraMap ℂ R u) by
          simp [Matrix.algebraMap_eq_diagonal, Matrix.scalar],
        eval_map, eval₂_hom]
      rfl
    have h : IsUnit (Nm.map (eval u)).det :=
      (Matrix.isUnit_iff_isUnit_det _).1 (he ▸ hu.map L)
    rw [← coe_evalRingHom, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h
    exact h.ne_zero
  · let φ : Matrix _ _ ℂ →ₗ[ℂ] R :=
      b.equivFun.symm.toLinearMap ∘ₗ LinearMap.applyₗ (b.equivFun 1) ∘ₗ Matrix.toLin'.toLinearMap
    have hφ : ∀ z A, φ (L z * A) = z * φ A := fun z A => b.equivFun.injective <| by
      change b.equivFun (b.equivFun.symm ((L z * A).mulVec (b.equivFun 1))) =
        b.equivFun (z * b.equivFun.symm (A.mulVec (b.equivFun 1)))
      rw [b.equivFun.apply_symm_apply, ← Matrix.mulVec_mulVec]
      refine Eq.trans ?_ (Algebra.leftMulMatrix_mulVec_repr b z _)
      exact congrArg _ (b.equivFun.apply_symm_apply _).symm
    set A := matPolyEquiv Nm.adjugate
    refine ⟨∑ n ∈ A.support, monomial n (φ (A.coeff n)), Polynomial.ext fun n => ?_⟩
    have h := congrArg (fun P => φ (P.coeff n))
      ((map_mul matPolyEquiv Nm Nm.adjugate).symm.trans (congrArg matPolyEquiv Nm.mul_adjugate))
    have hM : ∀ m, (∑ n ∈ A.support, monomial n (φ (A.coeff n))).coeff m = φ (A.coeff m) :=
        fun m => by
      simp only [finsetSum_coeff, coeff_monomial]
      rw [sum_ite_eq' A.support m]
      split_ifs with hm
      · rfl
      · rw [notMem_support_iff.1 hm, map_zero]
    have hN' : matPolyEquiv Nm = N.map L.toRingHom := AlgEquiv.apply_symm_apply _ _
    have hL : ∀ z, L.toRingHom z = L z := fun _ => rfl
    simp only [hN', coeff_mul, map_sum, coeff_map, hL] at h
    simp only [coeff_mul, hM, coeff_map]
    refine ((sum_congr rfl fun x _ => (hφ _ _).symm).trans h).trans ?_
    rw [matPolyEquiv_smul_one, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul,
      Algebra.algebraMap_eq_smul_one]
    simp [φ]

variable [FiniteDimensional ℂ R] {U : PowerSeries R}

/-- Where a series is regular, its inverse is regular exactly when the value of the series is
invertible. -/
theorem isUnit_value_iff_notMem_poles_comm (hSU : PowerSeries.mk S * U = 1) {u : ℂ}
    (hu : u ∉ RationalSeries.poles fun n => S (n + 1)) :
    IsUnit (S 0 + RationalSeries.value (fun n => S (n + 1)) u) ↔
      u ∉ RationalSeries.poles fun n => PowerSeries.coeff (n + 1) U := by
  have hex : ∃ g : ℂ[X], IsGeneratingPoly g (fun n => S (n + 1)) ∧ g.eval u ≠ 0 := by
    simpa [RationalSeries.poles] using hu
  rw [RationalSeries.value, dif_pos hex]
  obtain ⟨hgen, hgu⟩ := hex.choose_spec
  set g := hex.choose
  set d := g.natDegree
  obtain ⟨N, hNd, hN, hNu⟩ := exists_numerator hgen
  have hval : N.eval (algebraMap ℂ R u) = algebraMap ℂ R (g.eval u) *
      (S 0 + (g.eval u)⁻¹ • RationalSeries.numerator (fun n => S (n + 1)) g u) := by
    rw [hNu, ← Algebra.smul_def, smul_add, smul_inv_smul₀ hgu]
  have hgunit : IsUnit (algebraMap ℂ R (g.eval u)) := (isUnit_iff_ne_zero.2 hgu).map _
  rw [show IsUnit (S 0 + (g.eval u)⁻¹ • RationalSeries.numerator (fun n => S (n + 1)) g u) ↔
    IsUnit (N.eval (algebraMap ℂ R u)) by rw [hval, IsUnit.mul_iff, and_iff_right hgunit]]
  have hU : PowerSeries.mk (fun n => PowerSeries.coeff n U) = U := by ext n; simp
  constructor
  · intro hN' hpole
    obtain ⟨h, hh, M, hM⟩ := exists_scalar_multiple N hN'
    refine hh (hpole h fun i => ?_)
    set m := max M.natDegree h.natDegree
    have hhd : h.natDegree ≤ d + m := (le_max_right _ _).trans (Nat.le_add_left _ _)
    rw [← evalSeq_apply, ← coeff_mul_reflect (fun n => PowerSeries.coeff n U) hhd, hU,
        ← reflect_map,
      ← hM, reflect_mul _ _ hNd (le_max_left _ h.natDegree), Polynomial.coe_mul, ← mul_assoc, ← hN,
      mul_comm U, mul_right_comm _ _ U, hSU, one_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe,
      coeff_eq_zero_of_natDegree_lt]
    calc _ ≤ _ + _ := natDegree_mul_le
      _ ≤ d + m := add_le_add (natDegree_map_le.trans (natDegree_reflect_le.trans
          (max_self d).le)) (natDegree_reflect_le.trans (max_le le_rfl (le_max_left _ _)))
      _ < i + (d + m) + 1 := by omega
  · intro hpole
    obtain ⟨h, hh, hhu⟩ : ∃ h : ℂ[X],
        IsGeneratingPoly h (fun n => PowerSeries.coeff (n + 1) U) ∧ h.eval u ≠ 0 := by
      simpa [RationalSeries.poles] using hpole
    obtain ⟨N', hN'd, hN', -⟩ := exists_numerator (S := fun n => PowerSeries.coeff n U) hh
    have hp : N * N' = (g * h).map (algebraMap ℂ R) := by
      have e := congrArg₂ (· * ·) hN hN'
      simp only [hU, mul_mul_mul_comm _ _ U, hSU, one_mul, ← Polynomial.coe_mul,
        Polynomial.coe_inj, ← reflect_mul _ _ hNd hN'd, ← reflect_map] at e
      rw [← reflect_mul _ _ natDegree_map_le natDegree_map_le, ← Polynomial.map_mul] at e
      exact reflect_reflect.symm.trans ((congrArg (reflect _) e.symm).trans reflect_reflect)
    refine isUnit_of_mul_isUnit_left (y := N'.eval (algebraMap ℂ R u)) ?_
    rw [← eval_mul, hp, eval_map, eval₂_at_apply, eval_mul]
    exact (isUnit_iff_ne_zero.2 (mul_ne_zero hgu hhu)).map _

end Commutative

/-- **Where a series with commuting coefficients is regular, its inverse is regular exactly when its
value is invertible.** -/
theorem isUnit_value_iff_notMem_poles {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {S : ℕ → A} (v : Aˣ) (hv : S 0 = v) (hcomm : ∀ i j, Commute (S i) (S j)) {u : ℂ}
    (hu : u ∉ RationalSeries.poles fun n => S (n + 1)) :
    IsUnit (S 0 + RationalSeries.value (fun n => S (n + 1)) u) ↔ u ∉ RationalSeries.poles
      fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit (PowerSeries.mk S) v) := by
  set Z := Algebra.adjoin ℂ (Set.range S)
  let : CommRing Z :=
    { (inferInstance : Ring Z) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        (by
          rintro _ ⟨j, rfl⟩
          exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
            (by rintro _ ⟨i, rfl⟩; exact hcomm j i)).symm)) }
  have : IsArtinianRing Z := IsArtinianRing.of_finite ℂ Z
  have hunit : ∀ z : Z, IsUnit (z : A) ↔ IsUnit z := fun z => by
    refine ⟨fun hz => IsArtinianRing.isUnit_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_right.2 fun x hx => ?_), fun hz => hz.map Z.val⟩
    exact Subtype.ext (hz.mul_left_eq_zero.1 (by simpa using congrArg Z.val hx))
  set S' : ℕ → Z := fun n => ⟨S n, Algebra.subset_adjoin ⟨n, rfl⟩⟩
  obtain ⟨v', hv'⟩ := (hunit (S' 0)).1 (by simp [S', hv])
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk S') = v' := by simp [hv']
  have hL : Function.Injective Z.val.toLinearMap := Subtype.val_injective
  have hS : (fun n => S (n + 1)) = fun n => Z.val.toLinearMap (S' (n + 1)) := rfl
  have hmap : PowerSeries.invOfUnit (PowerSeries.mk S) v =
      PowerSeries.map (Z.val : Z →+* A) (PowerSeries.invOfUnit (PowerSeries.mk S') v') := by
    have hS : PowerSeries.mk S = PowerSeries.map (Z.val : Z →+* A) (PowerSeries.mk S') := by
      ext n; simp [S']
    have hS0 : PowerSeries.constantCoeff (PowerSeries.mk S) = v := by simp [hv]
    refine left_inv_eq_right_inv (PowerSeries.invOfUnit_mul _ v hS0) ?_
    rw [hS, ← map_mul, PowerSeries.mul_invOfUnit _ v' h0, map_one]
  have hinv : (fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit (PowerSeries.mk S) v)) =
      fun n => Z.val.toLinearMap
        (PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit (PowerSeries.mk S') v')) := by
    funext n; simp [hmap]
  rw [hS, poles_map hL] at hu
  rw [hS, hinv, poles_map hL, value_map hL,
    show S 0 + Z.val.toLinearMap (RationalSeries.value (fun n => S' (n + 1)) u) =
      ((S' 0 + RationalSeries.value (fun n => S' (n + 1)) u : Z) : A) from rfl, hunit]
  exact isUnit_value_iff_notMem_poles_comm (PowerSeries.mul_invOfUnit _ v' h0) hu

open Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- **Where `ξ_i(u)` is regular, `ξ_i(u)⁻¹` is regular exactly when `ξ_i(u)` is invertible.** -/
theorem isUnit_xiField_iff_notMem_poles (hħ : ħ ≠ 0) (i : I) {u : ℂ}
    (hu : u ∉ xiPoles C ħ V i) :
    IsUnit (xiField C ħ V i u) ↔ u ∉ RationalSeries.poles (xiInvOp C ħ V i) := by
  have hinj : Function.Injective (ħ • LinearMap.id : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V) :=
    fun a b hab => smul_right_injective _ hħ (by simpa using hab)
  set S : ℕ → Module.End ℂ V := fun n => if n = 0 then 1 else ħ • xiOp C ħ V i (n - 1)
  have hS : (fun n => S (n + 1)) = fun r => ħ • xiOp C ħ V i r := by funext r; simp [S]
  have key := isUnit_value_iff_notMem_poles (S := S) 1 rfl (fun a b => ?_) (u := u)
    (by rw [hS]; exact hu)
  · have hval : RationalSeries.value (fun r => ħ • xiOp C ħ V i r) u =
        ħ • RationalSeries.value (xiOp C ħ V i) u := by
      simpa using value_map hinj (xiOp C ħ V i) u
    rw [hS, hval] at key
    exact key
  · have := (xiSeq_commute (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) i i (a - 1) (b - 1))
    by_cases ha : a = 0
    · simp [S, ha]
    by_cases hb : b = 0
    · simp [S, hb]
    simp only [S, if_neg ha, if_neg hb]
    exact (this.smul_left ħ).smul_right ħ

end QuantumGroup.GTL

end
