import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.ClaspExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Borromean.TwistedMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.RMatrixFields

/-!
# Conjugation of one leg by the two factors of a clasp

The clasp is `R₂₁ D⁻¹ · D² · D⁻¹ R` for the Cartan part `D` of the R-matrix. On the even monomials
each of the outer factors conjugates an element of weight `γ` in either leg to a sum of images of it
times factors in the other leg: the images come from the adjoint action of the integral form, in two
of the four cases carried through the antipode, and the factors are the integral ones of the
quasi-R-matrix and do not depend on `γ`. On weight zero the images are given in closed form.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.11.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_isSecondLegConjugation_upperClaspFactor`,
  `exists_isFirstLegConjugation_upperClaspFactor`: the factor `R₂₁ D⁻¹`.
* `Canon.FormalQuantumGroup.IsStandardData.exists_isSecondLegConjugation_lowerClaspFactor`,
  `exists_isFirstLegConjugation_lowerClaspFactor`: the factor `D⁻¹ R`.
-/

open scoped LaurentPolynomial TensorProduct
open LaurentPolynomial (T)
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}
  {γ : I →₀ ℤ} {z : RootPower D.a d 1} (h : IsStandardData D d w)

namespace IsStandardData

variable {P : Type*} {ν : P → I →₀ ℤ} {u c a B : P → FormalQuantumGroup D.a d}

/-- The R-matrix conjugates a second leg of weight `γ` to the antipodes of the adjoint actions of
the second factors of an expansion of `Θ`. -/
theorem hasAdicSum_conj_second_antipode
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (a p * K D.a d (-ν p)) * rootLeg D.a d 1 (B p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))))
    (hz : IsRootWeight D d γ z) :
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
          (rootLeg D.a d 0 (K D.a d (ν p + γ)) * rootAntipode h (rootLeg D.a d 0 (a p))) *
        rootPlace D.a d (singleLeg (1 : Fin 2))
          (rootAntipode h (rootExtend (h.adjoint (B p)) (rootAntipodeInv h z))))
      ((rootRMatrix h : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) z *
        ↑(rootRMatrix h)⁻¹) := by
  have e := (h.hasAdicSum_conj_second (μ := ν) hsum (hz.rootAntipodeInv h)).map
    (rootAntipodeBoth h)
  convert e using 1
  · funext p
    rw [rootAntipodeBoth_pair, sandwichLeg_rootComul_rootLeg, mul_assoc (a p), K_mul_K,
      neg_add_cancel, K_zero_eq_one, mul_one, rootAntipode_mul, rootAntipode_K,
      show -(-ν p - γ) = ν p + γ by abel]
  · rw [rootAntipodeBoth_mul, rootAntipodeBoth_mul, rootAntipodeBoth_rootRMatrix,
      rootAntipodeBoth_inv h (rootAntipodeBoth_rootRMatrix h), ← mul_assoc]
    congr 2
    have e' := rootAntipodeBoth_pair h 1 (rootAntipodeInv h z)
    simp only [map_one, one_mul, rootAntipode_one, rootAntipode_rootAntipodeInv] at e'
    exact e'.symm

/-- The factor `R₂₁ D⁻¹` conjugates a second leg. -/
theorem hasAdicSum_conj_upper_second
    (hu : ∀ p, IsRootWeight D d (-ν p) (rootLeg D.a d 0 (u p)))
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (u p) * rootLeg D.a d 1 (c p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))))
    (hz : IsRootWeight D d γ z) :
    let U := upperClaspFactor h
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
          (rootLeg D.a d 0 (K D.a d (-ν p)) * rootLeg D.a d 0 (c p)) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-γ)) *
          rootExtend (h.adjoint (u p)) (rootLeg D.a d 0 (K D.a d γ) * z)))
      ((U : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) z * ↑U⁻¹) := by
  intro U
  set k : RootPower D.a d 1 := rootLeg D.a d 0 (K D.a d (-γ))
  set x := rootLeg D.a d 0 (K D.a d γ) * z with hxd
  have hk : ∀ (α : I →₀ ℤ) (y : RootPower D.a d 1), k * (rootLeg D.a d 0 (K D.a d α) * y) =
      rootLeg D.a d 0 (K D.a d (-γ + α)) * y := fun α y ↦ by
    simp only [k, ← mul_assoc, ← map_mul, K_mul_K]
  have hx : IsRootWeight D d γ x := by simpa using (isRootWeight_rootLeg_K γ).mul hz
  have e := (h.hasAdicSum_conj_first hu hsum hx).map
    ((rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 2)) k *
        rootPlace D.a d (singleLeg 1) k))
  convert e using 1
  · funext p
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      FormalQuantumGroup.pair_mul_pair,
      map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one,
      sandwichLeg_rootComul_rootLeg, hk, show -γ + (γ - ν p) = -ν p by abel]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq.symm
  · have hD := h.cartanUnit_inv_conj (IsRootWeight.one (D := D) (d := d)) hz
    rw [map_one, one_mul, neg_zero, K_zero_eq_one, map_one, one_mul, one_mul] at hD
    have hs : rootPlace D.a d (singleLeg (0 : Fin 2)) k * rootPlace D.a d (singleLeg 1) z =
        rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootPlace D.a d (singleLeg (0 : Fin 2)) k * rootPlace D.a d (singleLeg 1) k *
            rootPlace D.a d (singleLeg (0 : Fin 2)) x) := by
      have hp := FormalQuantumGroup.pair_mul_pair k k x (1 : RootPower D.a d 1)
      rw [map_one, mul_one, mul_one] at hp
      rw [hp, map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one,
        hxd, hk, neg_add_cancel, K_zero_eq_one, map_one, one_mul]
      exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq
    simp only [U, upperClaspFactor, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, mul_inv_rev, inv_inv, Units.val_mul, Units.coe_map,
      Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, MonoidHom.coe_coe,
      RingHom.coe_coe]
    calc _ = rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
            (rootRMatrix h : RootPower D.a d 2) *
          ((↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) *
            rootPlace D.a d (singleLeg 1) z * (cartanUnit D d : RootPower D.a d 2)) *
          rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
            (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) := by simp only [mul_assoc]
      _ = _ := by
        rw [hD, hs, ← map_mul, ← map_mul, ← mul_assoc (rootRMatrix h : RootPower D.a d 2),
          (commute_rootRMatrix_K h (-γ)).eq]
        simp only [mul_assoc]
        rfl

/-- The factor `D⁻¹ R` conjugates a first leg. -/
theorem hasAdicSum_conj_lower_first
    (hu : ∀ p, IsRootWeight D d (-ν p) (rootLeg D.a d 0 (u p)))
    (hc : ∀ p, IsRootWeight D d (ν p) (rootLeg D.a d 0 (c p)))
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (u p) * rootLeg D.a d 1 (c p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ)
        (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1))))
    (hz : IsRootWeight D d γ z) :
    let U := lowerClaspFactor h
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2))
          (rootExtend (h.adjoint (u p)) z * rootLeg D.a d 0 (K D.a d (-ν p))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (rootLeg D.a d 0 (c p)))
      ((U : RootPower D.a d 2) * rootPlace D.a d (singleLeg (0 : Fin 2)) z * ↑U⁻¹) := by
  intro U
  have e := (h.hasAdicSum_conj_first hu hsum hz).map
    (LinearMap.mulLeft (PowerSeries ℂ) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) (cartanUnit D d : RootPower D.a d 2))
  convert e using 1
  · funext p
    have hy : IsRootWeight D d (ν p)
        (rootLeg D.a d 0 (K D.a d (γ - ν p)) * rootLeg D.a d 0 (c p)) := by
      simpa using (isRootWeight_rootLeg_K (γ - ν p)).mul (hc p)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      sandwichLeg_rootComul_rootLeg, ← mul_assoc,
      h.cartanUnit_inv_conj ((hu p).rootExtend_adjoint h hz) hy, ← mul_assoc, ← map_mul, K_mul_K,
      show -(-ν p + γ) + (γ - ν p) = 0 by abel, K_zero_eq_one, map_one, one_mul]
  · simp [U, lowerClaspFactor, mul_assoc]

/-- The factor `D⁻¹ R` conjugates a second leg. -/
theorem hasAdicSum_conj_lower_second
    (ha : ∀ p, IsRootWeight D d (-ν p) (rootLeg D.a d 0 (a p)))
    (hB : ∀ p, IsRootWeight D d (ν p) (rootLeg D.a d 0 (B p)))
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (a p * K D.a d (-ν p)) * rootLeg D.a d 1 (B p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))))
    (hz : IsRootWeight D d γ z) :
    let U := lowerClaspFactor h
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (rootAntipode h (rootLeg D.a d 0 (a p))) *
        rootPlace D.a d (singleLeg (1 : Fin 2)) (parameterHom (T (D.form (ν p + γ) (-ν p))) •
          (rootLeg D.a d 0 (K D.a d (ν p)) *
            rootAntipode h (rootExtend (h.adjoint (B p)) (rootAntipodeInv h z)))))
      ((U : RootPower D.a d 2) * rootPlace D.a d (singleLeg (1 : Fin 2)) z * ↑U⁻¹) := by
  intro U
  have e := (h.hasAdicSum_conj_second_antipode hsum hz).map
    (LinearMap.mulLeft (PowerSeries ℂ) (↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) ∘ₗ
      LinearMap.mulRight (PowerSeries ℂ) (cartanUnit D d : RootPower D.a d 2))
  convert e using 1
  · funext p
    have hx : IsRootWeight D d (-ν p)
        (rootLeg D.a d 0 (K D.a d (ν p + γ)) * rootAntipode h (rootLeg D.a d 0 (a p))) := by
      simpa using (isRootWeight_rootLeg_K (ν p + γ)).mul ((ha p).rootAntipode h)
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, ← mul_assoc,
      h.cartanUnit_inv_conj hx
        (((hB p).rootExtend_adjoint h (hz.rootAntipodeInv h)).rootAntipode h),
      ((ha p).rootAntipode h).K_mul_mul_K h.coe_scaling, add_neg_cancel, K_zero_eq_one, map_one,
      mul_one, neg_neg, map_smul, map_smul, smul_mul_assoc, mul_smul_comm]
  · simp [U, lowerClaspFactor, mul_assoc]

/-- The factor `R₂₁ D⁻¹` conjugates a first leg. -/
theorem hasAdicSum_conj_upper_first
    (hsum : HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootLeg D.a d (0 : Fin 2) (a p * K D.a d (-ν p)) * rootLeg D.a d 1 (B p))
      (rootMk D.a d 2 (HAdic.squareParameter (k := ℂ) (quasiRMatrix D.a d w))))
    (hz : IsRootWeight D d γ z) :
    let U := upperClaspFactor h
    HasAdicSum (X : PowerSeries ℂ)
      (fun p ↦ rootPlace D.a d (singleLeg (0 : Fin 2)) (rootLeg D.a d 0 (K D.a d (-γ)) *
          rootAntipode h (rootExtend (h.adjoint (B p))
            (rootAntipodeInv h (rootLeg D.a d 0 (K D.a d γ) * z)))) *
        rootPlace D.a d (singleLeg (1 : Fin 2))
          (rootLeg D.a d 0 (K D.a d (ν p)) * rootAntipode h (rootLeg D.a d 0 (a p))))
      ((U : RootPower D.a d 2) * rootPlace D.a d (singleLeg (0 : Fin 2)) z * ↑U⁻¹) := by
  intro U
  set k : RootPower D.a d 1 := rootLeg D.a d 0 (K D.a d (-γ))
  set x := rootLeg D.a d 0 (K D.a d γ) * z with hxd
  have hk : ∀ (α : I →₀ ℤ) (y : RootPower D.a d 1), k * (rootLeg D.a d 0 (K D.a d α) * y) =
      rootLeg D.a d 0 (K D.a d (-γ + α)) * y := fun α y ↦ by
    simp only [k, ← mul_assoc, ← map_mul, K_mul_K]
  have hx : IsRootWeight D d γ x := by simpa using (isRootWeight_rootLeg_K γ).mul hz
  have e := (h.hasAdicSum_conj_second_antipode hsum hx).map
    ((rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      LinearMap.mulLeft (PowerSeries ℂ) (rootPlace D.a d (singleLeg (0 : Fin 2)) k *
        rootPlace D.a d (singleLeg 1) k))
  convert e using 1
  · funext p
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply,
      FormalQuantumGroup.pair_mul_pair,
      map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one,
      hk, show -γ + (ν p + γ) = ν p by abel]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq.symm
  · have hD := h.cartanUnit_inv_conj hz (IsRootWeight.one (D := D) (d := d))
    rw [map_one, mul_one, neg_zero, K_zero_eq_one, map_one, mul_one, mul_one] at hD
    have hs : rootPlace D.a d (singleLeg (0 : Fin 2)) z * rootPlace D.a d (singleLeg 1) k =
        rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootPlace D.a d (singleLeg (0 : Fin 2)) k * rootPlace D.a d (singleLeg 1) k *
            rootPlace D.a d (singleLeg (1 : Fin 2)) x) := by
      have hp := FormalQuantumGroup.pair_mul_pair k k (1 : RootPower D.a d 1) x
      rw [map_one, one_mul, mul_one] at hp
      rw [hp, map_mul (rootPlace D.a d (pairLeg _)), rootPlace_swap_zero, rootPlace_swap_one,
        hxd, hk, neg_add_cancel, K_zero_eq_one, map_one, one_mul]
      exact (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) _ _).eq
    simp only [U, upperClaspFactor, LinearMap.comp_apply, LinearMap.mulLeft_apply,
      AlgHom.toLinearMap_apply, mul_inv_rev, inv_inv, Units.val_mul, Units.coe_map,
      Units.coe_map_inv, RingHom.toMonoidHom_eq_coe, AlgHom.toRingHom_eq_coe, MonoidHom.coe_coe,
      RingHom.coe_coe]
    calc _ = rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
            (rootRMatrix h : RootPower D.a d 2) *
          ((↑(cartanUnit D d)⁻¹ : RootPower D.a d 2) *
            rootPlace D.a d (singleLeg 0) z * (cartanUnit D d : RootPower D.a d 2)) *
          rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
            (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) := by simp only [mul_assoc]
      _ = _ := by
        rw [hD, hs, ← map_mul, ← map_mul, ← mul_assoc (rootRMatrix h : RootPower D.a d 2),
          (commute_rootRMatrix_K h (-γ)).eq]
        simp only [mul_assoc]
        rfl

omit [DecidableEq I] in
include h in
/-- Finitely many exponent vectors have a given weight, of either sign. -/
theorem finite_sum_smul_wordRoot (g : I →₀ ℤ) :
    {n : Fin w.length → ℕ | ∑ r, n r • D.wordRoot w r = g}.Finite ∧
      {n : Fin w.length → ℕ | -∑ r, n r • D.wordRoot w r = g}.Finite := by
  have key : ∀ g, {n : Fin w.length → ℕ | ∑ r, n r • D.wordRoot w r = g}.Finite := fun g ↦
    ((h.finite_sum_smul_wordRoot_add g).preimage (f := fun n ↦ (n, (0 : Fin w.length → ℕ)))
      fun a _ b _ e ↦ congrArg Prod.fst e).subset fun n hn ↦ by simpa using hn
  exact ⟨key g, (key (-g)).subset fun n hn ↦ neg_eq_iff_eq_neg.1 hn⟩

include h in
/-- Conjugation of the second leg by `R₂₁ D⁻¹`. -/
theorem exists_isSecondLegConjugation_upperClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (φ : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ
        (upperClaspFactor h) ∧
      ∀ n, ∃ u ∈ integralForm D.a d, IsRootWeight D d (-g n) (rootLeg D.a d 0 u) ∧
        ∀ z, δ n 0 z = rootExtend (h.adjoint u) z := by
  obtain ⟨A, b, hAb, -, hsum⟩ := h.exists_quasiRMatrix_inv_crossing_factors
  choose hA hAw hb hby using hAb
  set μ : (Fin w.length → ℕ) → I →₀ ℤ := fun n ↦ ∑ r, n r • D.wordRoot w r
  refine ⟨termIndex D w, μ, fun n ↦ rootLeg D.a d 0 (K D.a d (-μ n)) * rootLeg D.a d 0 (b n),
    fun n γ ↦ LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d (-γ))) ∘ₗ
      rootExtend (h.adjoint (A n)) ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d γ)),
    ⟨finite_termIndex_le, fun g ↦ (h.finite_sum_smul_wordRoot g).1, fun n ↦ ?_, fun n ↦ ?_,
      fun n γ z hz ↦ ?_, fun n γ z hz ↦ ?_, fun γ z hz ↦ ?_⟩,
    fun n ↦ ⟨A n, hA n, hAw n, fun z ↦ ?_⟩⟩
  · rw [(isRootWeight_of_mem_weightSpan (isRootWeight_evenMonomial h) (hb n)).K_mul_mul_K
      h.coe_scaling, neg_add_cancel, K_zero_eq_one, map_one, mul_one]
    exact (isTwistStable_weightSpan h).smul_mem _ _ _ (hb n)
  · obtain ⟨y, hy, ey⟩ := hby n
    refine ⟨rootLeg D.a d 0 (K D.a d (-μ n)) * y, ?_, by rw [ey, mul_smul_comm]⟩
    rw [((isTwistStable_weightLattice h).isRootWeight _ _ hy).K_mul_mul_K h.coe_scaling,
      neg_add_cancel, K_zero_eq_one, map_one, mul_one]
    exact (isTwistStable_weightLattice h).smul_mem _ _ _ hy
  · have := (isTwistStable_weightSpan h).K_mul_map_mem (μ := -μ n)
      (A := rootExtend (h.adjoint (A n))) (fun γ u hu ↦ add_comm γ (-μ n) ▸
        h.rootExtend_adjoint_mem_weightSpan (hA n) (hAw n) hu) hz
    rwa [← sub_eq_add_neg] at this
  · have := (isTwistStable_weightLattice h).K_mul_map_mem (μ := -μ n)
      (A := rootExtend (h.adjoint (A n))) (fun γ u hu ↦ add_comm γ (-μ n) ▸
        h.rootExtend_adjoint_mem_weightLattice (hA n) (hAw n) hu) hz
    rwa [← sub_eq_add_neg] at this
  · exact h.hasAdicSum_conj_upper_second hAw hsum hz
  · simp [K_zero_eq_one]

include h in
/-- Conjugation of the first leg by `R₂₁ D⁻¹`. -/
theorem exists_isFirstLegConjugation_upperClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (η : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ
        (upperClaspFactor h) ∧
      ∀ n, ∃ u ∈ integralForm D.a d, IsRootWeight D d (-g n) (rootLeg D.a d 0 u) ∧
        ∀ x, δ n 0 (rootAntipode h x) = rootAntipode h (rootExtend (h.adjoint u) x) := by
  obtain ⟨a, B, haB, -, hsum⟩ := h.exists_quasiRMatrix_crossing_factors
  choose hB hBw ha hay using haB
  set μ : (Fin w.length → ℕ) → I →₀ ℤ := fun n ↦ ∑ r, n r • D.wordRoot w r
  refine ⟨termIndex D w, fun n ↦ -μ n,
    fun n ↦ rootLeg D.a d 0 (K D.a d (μ n)) * rootAntipode h (rootLeg D.a d 0 (a n)),
    fun n γ ↦ LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d (-γ))) ∘ₗ
      rootAntipode h ∘ₗ rootExtend (h.adjoint (B n)) ∘ₗ rootAntipodeInv h ∘ₗ
        LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d γ)),
    ⟨finite_termIndex_le, fun g ↦ (h.finite_sum_smul_wordRoot g).2, fun n ↦ ?_, fun n ↦ ?_,
      fun n γ z hz ↦ ?_, fun n γ z hz ↦ ?_, fun γ z hz ↦ ?_⟩,
    fun n ↦ ⟨B n, hB n, by rw [neg_neg]; exact hBw n, fun x ↦ ?_⟩⟩
  · exact (isTwistStable_weightSpan h).K_mul_antipode_mem (ha n)
  · obtain ⟨y, hy, ey⟩ := hay n
    refine ⟨rootLeg D.a d 0 (K D.a d (μ n)) * rootAntipode h y,
      (isTwistStable_weightLattice h).K_mul_antipode_mem hy, ?_⟩
    rw [ey, map_smul, mul_smul_comm]
  · have := (isTwistStable_weightSpan h).antipode_map_K_mul_mem (μ := μ n)
      (A := rootExtend (h.adjoint (B n))) (fun γ u hu ↦ add_comm γ (μ n) ▸
        h.rootExtend_adjoint_mem_weightSpan (hB n) (hBw n) hu) hz
    simpa only [neg_neg, sub_neg_eq_add, SetLike.mem_coe, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] using this
  · have := (isTwistStable_weightLattice h).antipode_map_K_mul_mem (μ := μ n)
      (A := rootExtend (h.adjoint (B n))) (fun γ u hu ↦ add_comm γ (μ n) ▸
        h.rootExtend_adjoint_mem_weightLattice (hB n) (hBw n) hu) hz
    simpa only [neg_neg, sub_neg_eq_add, SetLike.mem_coe, LinearMap.comp_apply,
      LinearMap.mulLeft_apply] using this
  · exact h.hasAdicSum_conj_upper_first hsum hz
  · simp [K_zero_eq_one, rootAntipodeInv_rootAntipode]

include h in
/-- Conjugation of the second leg by `D⁻¹ R`. -/
theorem exists_isSecondLegConjugation_lowerClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (φ : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsSecondLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g φ δ
        (lowerClaspFactor h) ∧
      ∀ n, ∃ u ∈ integralForm D.a d, IsRootWeight D d (-g n) (rootLeg D.a d 0 u) ∧
        ∀ x, δ n 0 (rootAntipode h x) = parameterHom (T (D.form (-g n) (g n))) •
          (rootLeg D.a d 0 (K D.a d (-g n)) * rootAntipode h (rootExtend (h.adjoint u) x)) := by
  obtain ⟨a, B, haB, -, hsum⟩ := h.exists_quasiRMatrix_crossing_factors
  choose hB hBw ha hay using haB
  set μ : (Fin w.length → ℕ) → I →₀ ℤ := fun n ↦ ∑ r, n r • D.wordRoot w r
  refine ⟨termIndex D w, fun n ↦ -μ n, fun n ↦ rootAntipode h (rootLeg D.a d 0 (a n)),
    fun n γ ↦ parameterHom (T (D.form (μ n + γ) (-μ n))) •
      (LinearMap.mulLeft (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d (μ n))) ∘ₗ
        rootAntipode h ∘ₗ rootExtend (h.adjoint (B n)) ∘ₗ rootAntipodeInv h),
    ⟨finite_termIndex_le, fun g ↦ (h.finite_sum_smul_wordRoot g).2,
      fun n ↦ rootAntipode_mul_K_mem_weightSpan h _ (ha n), fun n ↦ ?_,
      fun n γ z hz ↦ ?_, fun n γ z hz ↦ ?_, fun γ z hz ↦ ?_⟩,
    fun n ↦ ⟨B n, hB n, by rw [neg_neg]; exact hBw n, fun x ↦ ?_⟩⟩
  · obtain ⟨y, hy, ey⟩ := hay n
    exact ⟨rootAntipode h y, rootAntipode_mul_K_mem_weightLattice h _ hy, by rw [ey, map_smul]⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc,
      sub_neg_eq_add]
    exact (isTwistStable_weightSpan h).smul_mem _ _ _
      ((isTwistStable_weightSpan h).K_mul_antipode_map_mem (fun γ u hu ↦ add_comm γ (μ n) ▸
        h.rootExtend_adjoint_mem_weightSpan (hB n) (hBw n) hu) hz)
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, smul_mul_assoc,
      sub_neg_eq_add]
    exact (isTwistStable_weightLattice h).smul_mem _ _ _
      ((isTwistStable_weightLattice h).K_mul_antipode_map_mem (fun γ u hu ↦ add_comm γ (μ n) ▸
        h.rootExtend_adjoint_mem_weightLattice (hB n) (hBw n) hu) hz)
  · exact h.hasAdicSum_conj_lower_second
      (fun n ↦ isRootWeight_of_mem_weightSpan (isRootWeight_evenMonomial h) (ha n)) hBw hsum hz
  · simp [rootAntipodeInv_rootAntipode]

include h in
/-- Conjugation of the first leg by `D⁻¹ R`. -/
theorem exists_isFirstLegConjugation_lowerClaspFactor :
    ∃ (ν : (Fin w.length → ℕ) → ℕ) (g : (Fin w.length → ℕ) → I →₀ ℤ)
      (η : (Fin w.length → ℕ) → RootPower D.a d 1)
      (δ : (Fin w.length → ℕ) → (I →₀ ℤ) →
        RootPower D.a d 1 →ₗ[PowerSeries ℂ] RootPower D.a d 1),
      IsFirstLegConjugation (evenMonomial D d w) (pbwWeight D) (pbwScaleRoot D) ν g η δ
        (lowerClaspFactor h) ∧
      ∀ n, ∃ u ∈ integralForm D.a d, IsRootWeight D d (-g n) (rootLeg D.a d 0 u) ∧
        ∀ z, δ n 0 z = rootExtend (h.adjoint u) z * rootLeg D.a d 0 (K D.a d (-g n)) := by
  obtain ⟨A, b, hAb, -, hsum⟩ := h.exists_quasiRMatrix_inv_crossing_factors
  choose hA hAw hb hby using hAb
  set μ : (Fin w.length → ℕ) → I →₀ ℤ := fun n ↦ ∑ r, n r • D.wordRoot w r
  refine ⟨termIndex D w, μ, fun n ↦ rootLeg D.a d 0 (b n),
    fun n _ ↦ LinearMap.mulRight (PowerSeries ℂ) (rootLeg D.a d 0 (K D.a d (-μ n))) ∘ₗ
      rootExtend (h.adjoint (A n)),
    ⟨finite_termIndex_le, fun g ↦ (h.finite_sum_smul_wordRoot g).1, hb, hby,
      fun n γ z hz ↦ ?_, fun n γ z hz ↦ ?_,
      fun γ z hz ↦ h.hasAdicSum_conj_lower_first hAw
        (fun n ↦ isRootWeight_of_mem_weightSpan (isRootWeight_evenMonomial h) (hb n)) hsum hz⟩,
    fun n ↦ ⟨A n, hA n, hAw n, fun z ↦ rfl⟩⟩
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, ← map_mul, K_mul_K, ← neg_add_eq_sub]
    exact (isTwistStable_weightSpan h).mul_K_mem _ _ _
      (h.rootExtend_adjoint_mem_weightSpan (hA n) (hAw n) hz)
  · simp only [LinearMap.comp_apply, LinearMap.mulRight_apply]
    rw [mul_assoc, ← map_mul, K_mul_K, ← neg_add_eq_sub]
    exact (isTwistStable_weightLattice h).mul_K_mem _ _ _
      (h.rootExtend_adjoint_mem_weightLattice (hA n) (hAw n) hz)

end IsStandardData

end Canon.FormalQuantumGroup

end
