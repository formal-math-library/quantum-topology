import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.QuantumAffine.LoweringSimple
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.Reducibility.Semisimple
import Canon.Lemmas.QuantumGroup.TypeOne
import Canon.QuantumGroup.QuantumAffineRepGroup
import Canon.QuantumGroup.QuantumAffineRestriction

/-!
# Restrictions detect elements of the finite quantum group

Every dominant weight is the highest weight of a simple type one module over the quantum affine
algebra, so an element of `U_q(𝔤)` that kills all restrictions of these modules kills every
finite-dimensional type one module.

## Main statements

* `QuantumGroup.QuantumAffine.exists_typeOne_family`.
-/

open Polynomial

namespace QuantumGroup.QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- Every dominant weight is that of the highest vector of a type one module. -/
theorem exists_typeOne_highest (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ (M : TypeOneModule C q) (v : M), v ≠ 0 ∧ (∀ i r, QuantumAffine.x C q 1 i r • v = 0) ∧
      ∀ i, k C q 1 i • v = ((qPow C q i ^ x i : ℂˣ) : ℂ) • v := by
  obtain ⟨W, _, _, _, _, _, -, h1, v, hv⟩ := exists_simple_typeOne_of_points.{0} (C := C) hC hq
    (N := fun i => (x i).toNat) (fun _ _ => 1) fun _ _ => one_ne_zero
  refine ⟨⟨W, h1⟩, v, hv.1, fun i r => hv.2.2.1 i r, fun i => ?_⟩
  obtain ⟨hP, Ψ, hΨ, h, -⟩ := hv.2.2.2 i
  have h0 := hΨ 1 0
  rw [Nat.cast_zero, mul_zero, phi_zero] at h0
  rw [h0, PowerSeries.coeff_zero_eq_constantCoeff]
  congr 1
  have h' := congrArg PowerSeries.constantCoeff h
  rw [map_mul, Polynomial.constantCoeff_coe, Polynomial.constantCoeff_coe] at h'
  simp only [coeff_C_mul, comp_C_mul_X_coeff, pow_zero, mul_one, hP] at h'
  rw [h', (LoweringWord.pointPolynomial_natDegree (qPow C q i) (x := fun _ : Fin (x i).toNat =>
      (1 : ℂ))
    fun _ => one_ne_zero).1, Fintype.card_fin, ← Units.val_pow_eq_pow_val, ← zpow_natCast,
    Int.toNat_of_nonneg (hx i)]

/-- Every dominant simple module is detected by the restriction of one type one module. -/
theorem exists_typeOne_detect (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {x : I → ℤ} (hx : C.IsDominant x) :
    ∃ M : TypeOneModule C q, ∀ u : Uq ℂ q (RootDatum.rootLattice C),
      (∀ m : M, ofFinite C q u • m = 0) →
        ∀ y : SimpleModule q (RootDatum.rootLattice C) (C.weight x), u • y = 0 := by
  obtain ⟨M, v, hv0, hve, hk⟩ := exists_typeOne_highest (q := q) hC hq hx
  refine ⟨M, fun u hu y => ?_⟩
  let ρ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ M :=
    (Algebra.lsmul ℂ ℂ M).comp (ofFinite C q)
  let w : RepModule ρ := RepModule.of ρ v
  have hK : ∀ μ : I →₀ ℤ, Uq.K ℂ q (RootDatum.rootLattice C) μ • w =
      ((q ^ C.weight x μ : ℂˣ) : ℂ) • w := by
    have h : ∀ μ : I →₀ ℤ, (kMonomial C q μ : QuantumAffine C q) • v =
        ((q ^ C.weight x μ : ℂˣ) : ℂ) • v := fun μ => by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add μ ν hμ hν =>
        rw [kMonomial_add, Units.val_mul, mul_smul, hν, smul_comm, hμ, smul_smul, ← Units.val_mul,
          ← zpow_add, map_add, add_comm]
      | single i n =>
        have hone : ((kUnit C q i : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v =
            ((qPow C q i ^ x i : ℂˣ) : ℂ) • v := hk i
        rw [kMonomial_single, show q ^ C.weight x (Finsupp.single i n) = (qPow C q i ^ x i) ^ n by
          rw [CartanDatum.weight_single, mul_comm, zpow_mul, zpow_mul, zpow_natCast]; rfl]
        generalize qPow C q i ^ x i = c at hone ⊢
        induction n with
        | zero => simp
        | succ m ih =>
          rw [zpow_add_one, Units.val_mul, mul_smul, hone, smul_comm, ih, smul_smul,
            ← Units.val_mul, ← zpow_one_add, add_comm]
        | pred m ih =>
          have hinv : (((kUnit C q i)⁻¹ : (QuantumAffine C q)ˣ) : QuantumAffine C q) • v =
              ((c⁻¹ : ℂˣ) : ℂ) • v := by
            rw [← smul_right_injective M c.ne_zero |>.eq_iff, smul_smul, Units.mul_inv, one_smul,
              smul_comm, ← hone, ← mul_smul, Units.inv_mul, one_smul]
          rw [zpow_sub_one, Units.val_mul, mul_smul, hinv, smul_comm, ih, smul_smul,
            ← Units.val_mul, mul_comm, ← zpow_sub_one]
    intro μ
    have hKk : ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) = kMonomial C q μ :=
      Uq.lift_K ..
    show RepModule.of ρ (ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) • v) = _
    rw [hKk, h μ, map_smul]
  have hw : IsHighestWeightVector q (RootDatum.rootLattice C) (RepModule ρ) (C.weight x) w := by
    refine ⟨fun h => hv0 ((RepModule.of ρ).map_eq_zero_iff.1 h), hK, fun i => ?_⟩
    have hE : ofFinite C q (Uq.E ℂ q (RootDatum.rootLattice C) i) = QuantumAffine.x C q 1 i 0 :=
      Uq.lift_E ..
    show RepModule.of ρ (ofFinite C q (Uq.E ℂ q (RootDatum.rootLattice C) i) • v) = 0
    rw [hE, hve i 0, map_zero]
  have hne : LinearMap.ker (vermaDesc hw) ≠ ⊤ := fun h => hw.1 <| by
    rw [← vermaDesc_vermaVac hw, ← LinearMap.mem_ker, h]
    exact Submodule.mem_top
  obtain ⟨m, rfl⟩ := SimpleModule.mk_surjective q (RootDatum.rootLattice C) (C.weight x) y
  rw [← map_smul, SimpleModule.mk_eq_zero
    (Uq.serreDatum_wt_ne_one (k := ℂ) hq (LatticeDatum.separates_rootLattice C hC))]
  refine (le_sSup (a := LinearMap.ker (vermaDesc hw)) hne : _ ≤ sSup {N | N ≠ ⊤}) ?_
  rw [LinearMap.mem_ker, map_smul]
  obtain ⟨t, ht⟩ := (RepModule.of ρ).surjective (vermaDesc hw m)
  rw [← ht]
  show RepModule.of ρ (ofFinite C q u • t) = 0
  rw [show ofFinite C q u • t = 0 from hu t, map_zero]

/-- **Restrictions of type one modules detect elements of the finite quantum group**: for a
finite-dimensional type one representation finitely many of them suffice. -/
theorem exists_typeOne_family (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {T : Type*} [AddCommGroup T] [Module ℂ T] [FiniteDimensional ℂ T]
    (σ : Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] Module.End ℂ T)
    (hT : QuantumGroup.IsTypeOne q (RootDatum.rootLattice C) (RepModule σ)) :
    ∃ (n : ℕ) (M : Fin n → TypeOneModule C q), ∀ u : Uq ℂ q (RootDatum.rootLattice C),
      (∀ p, ∀ m : M p, ofFinite C q u • m = 0) → σ u = 0 := by
  classical
  have : FiniteDimensional ℂ (RepModule σ) := inferInstanceAs (FiniteDimensional ℂ T)
  have : IsSemisimpleModule (Uq ℂ q (RootDatum.rootLattice C)) (RepModule σ) :=
    Uq.isSemisimpleModule_of_finiteDimensional (k := ℂ) (R := RootDatum.rootLattice C) two_ne_zero
      hC hq (addSubgroup_closure_range_single_one I)
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hC hq hT
  choose M hM using fun p => exists_typeOne_detect hC hq (hz p)
  refine ⟨n, M, fun u hu => LinearMap.ext fun t => ?_⟩
  have h : u • RepModule.of σ t = 0 := e.injective (funext fun p => by
    rw [map_smul, map_zero, Pi.smul_apply, hM p u (hu p), Pi.zero_apply])
  exact h

end QuantumGroup.QuantumAffine
