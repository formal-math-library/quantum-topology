/-
The poles of the inverse of a rational series, and the poles of a Yangian module.
-/
import Canon.Lemmas.QuantumGroup.GTL.Representation
import Canon.Lemmas.QuantumGroup.GTL.Tensor.RationalProduct
import Canon.QuantumGroup.Yangian.Poles
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Topology.DiscreteSubset

/-!
# Poles of inverse series

The inverse of a rational series with commuting coefficients in a finite-dimensional algebra is
rational.  So a finite-dimensional module over the Yangian has finitely many poles, and a translate
of the poles of one misses those of another off a discrete set.

## Main statements

* `QuantumGroup.GTL.exists_isGeneratingPoly_invOfUnit`
* `QuantumGroup.GTL.finite_poleSet`, `QuantumGroup.GTL.eventually_disjoint_poleSet`
-/

noncomputable section

open Polynomial LinearRecurrence Filter Finset

namespace QuantumGroup.GTL

/-- A linearly recurrent sequence has finitely many poles. -/
theorem finite_poles {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    (h : ∃ g : ℂ[X], g ≠ 0 ∧ IsGeneratingPoly g c) : (RationalSeries.poles c).Finite := by
  obtain ⟨g, hg, hgen⟩ := h
  exact (finite_setOfPred_isRoot hg).subset fun a ha => ha g hgen

/-- In a commutative algebra: the inverse of a series with recurrent coefficients has recurrent
coefficients, with a recurrence without root `0` if the given one has none and its value on the
series is a unit. -/
theorem exists_isGeneratingPoly_inv {R : Type*} [CommRing R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    {S : ℕ → R} {U : PowerSeries R} (hSU : PowerSeries.mk S * U = 1) {g : ℂ[X]} (hg : g ≠ 0)
    (hgen : IsGeneratingPoly g fun n => S (n + 1)) :
    ∃ h : ℂ[X], h ≠ 0 ∧ IsGeneratingPoly h (fun n => PowerSeries.coeff (n + 1) U) ∧
      (g.coeff 0 ≠ 0 → IsUnit (evalSeq S g) → h.coeff 0 ≠ 0) := by
  have hU : PowerSeries.mk (fun n => PowerSeries.coeff n U) = U := by ext n; simp
  by_cases hcase : g.coeff 0 ≠ 0 ∧ IsUnit (evalSeq S g)
  swap
  · obtain ⟨h, hh, hhgen⟩ := isScalarRational_mk_iff.1 (hU.symm ▸
      (isScalarRational_mk_iff.2 ⟨g, hg, hgen⟩).inv hSU)
    exact ⟨h, hh, hhgen, fun h₁ h₂ => absurd ⟨h₁, h₂⟩ hcase⟩
  obtain ⟨-, u, hu⟩ := hcase
  set d := g.natDegree
  set G₀ : R[X] := (g.reflect d).map (algebraMap ℂ R)
  set N : R[X] := PowerSeries.trunc (d + 1) (PowerSeries.mk S * (G₀ : PowerSeries R))
  have hN : PowerSeries.mk S * (G₀ : PowerSeries R) = N := by
    ext n
    rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with hn
    · rfl
    · rw [show n = n - d - 1 + d + 1 by omega, coeff_mul_reflect _ le_rfl]
      exact isGeneratingPoly_iff.1 hgen _
  have hNd : N.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [PowerSeries.coeff_trunc, if_neg (by omega)]
  have hu' : PowerSeries.constantCoeff ((N.reflect d : R[X]) : PowerSeries R) = u := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_reflect,
      revAt_le d.zero_le, Nat.sub_zero, ← Polynomial.coeff_coe, ← hN, PowerSeries.coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk, hu]
    conv_rhs => rw [g.as_sum_range' (d + 1) (by omega)]
    rw [map_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [PowerSeries.coeff_mk, Polynomial.coeff_coe, coeff_map, coeff_reflect, revAt_le (by omega),
      Nat.sub_sub_self (by simpa [Nat.lt_succ_iff] using hk), ← C_mul_X_pow_eq_monomial,
      ← smul_eq_C_mul, map_smul, evalSeq_X_pow, Algebra.smul_def, mul_comm]
  obtain ⟨G₂, hG₂, N₂, hN₂⟩ := ((isScalarRational_coe (N.reflect d)).inv
    (PowerSeries.mul_invOfUnit _ u hu')).exists_constant_one
  have hprod : N.reflect d * N₂ = G₂.map (algebraMap ℂ R) := by
    apply Polynomial.coe_inj.1
    rw [Polynomial.coe_mul, ← hN₂, ← mul_assoc, PowerSeries.mul_invOfUnit _ u hu', one_mul]
  refine ⟨G₂, fun h => by simp [h] at hG₂, fun i => ?_, fun _ _ => by simp [hG₂]⟩
  set e := max N₂.natDegree G₂.natDegree
  have hk : G₂.natDegree ≤ d + e := by omega
  rw [← evalSeq_apply, ← coeff_mul_reflect (fun n => PowerSeries.coeff n U) hk, hU, ← reflect_map,
    ← hprod, reflect_mul _ _ (natDegree_reflect_le.trans (max_le le_rfl hNd)) (le_max_left _ _),
    reflect_reflect, Polynomial.coe_mul, ← mul_assoc, mul_comm U, ← hN, mul_right_comm _ _ U, hSU,
    one_mul, ← Polynomial.coe_mul, Polynomial.coeff_coe, coeff_eq_zero_of_natDegree_lt]
  calc (G₀ * N₂.reflect e).natDegree ≤ G₀.natDegree + (N₂.reflect e).natDegree := natDegree_mul_le
    _ ≤ d + e := add_le_add (natDegree_map_le.trans (natDegree_reflect_le.trans (max_self d).le))
        (natDegree_reflect_le.trans (max_le le_rfl (le_max_left _ _)))
    _ < i + (d + e) + 1 := by omega

/-- **The inverse of a rational series with commuting coefficients is rational**; it is regular at
`0` when the series is regular and invertible there. -/
theorem exists_isGeneratingPoly_invOfUnit {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] {S : ℕ → A} (u : Aˣ) (hu : S 0 = u)
    (hcomm : ∀ i j, Commute (S i) (S j)) {g : ℂ[X]} (hg : g ≠ 0)
    (hgen : IsGeneratingPoly g fun n => S (n + 1)) :
    ∃ h : ℂ[X], h ≠ 0 ∧ IsGeneratingPoly h
        (fun n => PowerSeries.coeff (n + 1) (PowerSeries.invOfUnit (PowerSeries.mk S) u)) ∧
      (g.coeff 0 ≠ 0 → IsUnit (evalSeq S g) → h.coeff 0 ≠ 0) := by
  set Z := Algebra.adjoin ℂ (Set.range S)
  let : CommRing Z :=
    { (inferInstance : Ring Z) with
      mul_comm := fun x y => Subtype.ext (Algebra.commute_of_mem_adjoin_of_forall_mem_commute y.2
        (by
          rintro _ ⟨j, rfl⟩
          exact (Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
            (by rintro _ ⟨i, rfl⟩; exact hcomm j i)).symm)) }
  have : IsArtinianRing Z := IsArtinianRing.of_finite ℂ Z
  have hunit : ∀ z : Z, IsUnit (z : A) → IsUnit z := fun z hz => by
    refine IsArtinianRing.isUnit_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_iff_right.2 fun x hx => ?_)
    exact Subtype.ext (hz.mul_left_eq_zero.1 (by simpa using congrArg Z.val hx))
  set S' : ℕ → Z := fun n => ⟨S n, Algebra.subset_adjoin ⟨n, rfl⟩⟩
  obtain ⟨u', hu'⟩ := hunit (S' 0) (by simp [S', hu])
  have h0 : PowerSeries.constantCoeff (PowerSeries.mk S') = u' := by simp [hu']
  obtain ⟨h, hh, hhgen, hh0⟩ := exists_isGeneratingPoly_inv
    (PowerSeries.mul_invOfUnit (PowerSeries.mk S') u' h0) hg
    (isGeneratingPoly_iff.2 fun p => Subtype.val_injective
      ((map_evalSeq Z.val.toLinearMap (fun n => S' (n + 1)) (p * g)).trans
        (isGeneratingPoly_iff.1 hgen p)))
  refine ⟨h, hh, ?_, fun h₁ h₂ => hh0 h₁ (hunit _ ?_)⟩
  · have hmap : PowerSeries.invOfUnit (PowerSeries.mk S) u =
        PowerSeries.map (Z.val : Z →+* A) (PowerSeries.invOfUnit (PowerSeries.mk S') u') := by
      have hS : PowerSeries.mk S = PowerSeries.map (Z.val : Z →+* A) (PowerSeries.mk S') := by
        ext n; simp [S']
      have hS0 : PowerSeries.constantCoeff (PowerSeries.mk S) = u := by simp [hu]
      refine left_inv_eq_right_inv (PowerSeries.invOfUnit_mul _ u hS0) ?_
      rw [hS, ← map_mul, PowerSeries.mul_invOfUnit _ u' h0, map_one]
    refine isGeneratingPoly_iff.2 fun p => ?_
    have := map_evalSeq Z.val.toLinearMap (fun n => PowerSeries.coeff (n + 1)
      (PowerSeries.invOfUnit (PowerSeries.mk S') u')) (p * h)
    rw [isGeneratingPoly_iff.1 hhgen p, map_zero] at this
    simpa [hmap] using this.symm
  · rwa [show ((evalSeq S' g : Z) : A) = evalSeq S g from
      map_evalSeq Z.val.toLinearMap S' g]

open Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- **A finite-dimensional module over the Yangian has finitely many poles.** -/
theorem finite_poleSet [Finite I] : (poleSet C ħ V).Finite := by
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  have hsmul : ∀ {a : ℕ → Module.End ℂ V} {g : ℂ[X]}, IsGeneratingPoly g a →
      IsGeneratingPoly g fun r => ħ • a r := fun {a g} hg => isGeneratingPoly_iff.2 fun p => by
    have := map_evalSeq (ħ • LinearMap.id : Module.End ℂ V →ₗ[ℂ] Module.End ℂ V) a (p * g)
    rw [isGeneratingPoly_iff.1 hg p, map_zero] at this
    simpa using this.symm
  refine Set.finite_iUnion fun i => ?_
  obtain ⟨g, hg, hgen⟩ := exists_generating ρ true i
  have hxi : IsGeneratingPoly g (xiOp C ħ V i) := isGeneratingPoly_iff.2 fun p => by
    have := map_evalSeq (LinearMap.mulRight ℂ (xSeq ρ false i 0) -
      LinearMap.mulLeft ℂ (xSeq ρ false i 0)) (xSeq ρ true i) (p * g)
    rw [isGeneratingPoly_iff.1 hgen p, map_zero] at this
    refine Eq.trans (congrArg (fun c => evalSeq c (p * g)) (funext fun r => ?_)) this.symm
    rw [LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, xSeq_commutator,
      if_pos rfl, add_zero]
    rfl
  refine ((finite_poles ⟨g, hg, hsmul hxi⟩).union ?_).union (Set.finite_iUnion fun s => ?_)
  · obtain ⟨h, hh, hhgen, -⟩ := exists_isGeneratingPoly_invOfUnit
      (S := fun n => if n = 0 then 1 else ħ • xiOp C ħ V i (n - 1)) 1 (by simp)
      (fun a b => by
        split_ifs <;> simp [Commute.smul_left, Commute.smul_right,
          show Commute (xiOp C ħ V i (a - 1)) (xiOp C ħ V i (b - 1)) from xiSeq_commute ρ i i _ _])
      hg (by simpa using hsmul hxi)
    exact finite_poles ⟨h, hh, hhgen⟩
  · obtain ⟨g', hg', hgen'⟩ := exists_generating ρ s i
    exact finite_poles ⟨g', hg', hsmul hgen'⟩

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W] [FiniteDimensional ℂ W]

/-- Off a discrete set a translate of the poles of one module misses those of the other. -/
theorem eventually_disjoint_poleSet [Finite I] :
    ∀ᶠ s in codiscrete ℂ, Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W) := by
  filter_upwards [((finite_poleSet (C := C) (ħ := ħ) (V := V)).image2 (fun a b => b - a)
    (finite_poleSet (C := C) (ħ := ħ) (V := W))).compl_mem_codiscrete] with s hs
  rw [Set.disjoint_left]
  rintro _ ⟨a, ha, rfl⟩ hb
  exact hs ⟨a, ha, a + s, hb, add_sub_cancel_left a s⟩

end QuantumGroup.GTL

end
