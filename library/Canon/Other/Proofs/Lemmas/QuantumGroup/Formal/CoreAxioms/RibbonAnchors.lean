import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RibbonSum
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootExtend
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Evaluation
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Invariant
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonElement

/-!
# The ribbon element of `U_√ℏ` is central

Modulo every power of `ℏ` the sandwiches by the R-matrix and its flip are those of the truncated
quantum group, so the ribbon element reads there as `S u g`, which is central and fixed by the
antipode.

## Main definitions

* `Canon.FormalQuantumGroup.IsTruncClass`: an element of `U_√ℏ` reading as one of the truncation.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.ribbonUnit_commute`: the ribbon element is central.
* `Canon.FormalQuantumGroup.IsStandardData.sandwichLeg_rMatrix_one`,
  `sandwichLeg_flipRMatrix_balanced`: the two sandwiches giving it.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

section Class

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} {a : I → I → ℤ} {d : I → kˣ}

/-- Modulo `(√ℏ) ^ (2 K)` the element `x` of `U_√ℏ` is an element of `U_ℏ` whose class in the
truncation is `t`. -/
def IsTruncClass (K : ℕ) (x : RootPower a d 1) (t : Truncation a d K) : Prop :=
  ∃ y, x - rootLeg a d 0 y ∈ powerMultiples a d 1 (2 * K) ∧ truncProj a d K y = t

theorem isTruncClass_rootLeg (K : ℕ) (y : FormalQuantumGroup a d) :
    IsTruncClass K (rootLeg a d 0 y) (truncProj a d K y) :=
  ⟨y, by simp, rfl⟩

theorem IsTruncClass.mul {K : ℕ} {x x' : RootPower a d 1} {t t' : Truncation a d K}
    (h : IsTruncClass K x t) (h' : IsTruncClass K x' t') : IsTruncClass K (x * x') (t * t') := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', rfl⟩ := h'
  refine ⟨y * y', ?_, map_mul (truncProj a d K) y y'⟩
  rw [map_mul (rootLeg a d (0 : Fin 1))]
  rw [show x * x' - rootLeg a d 0 y * rootLeg a d 0 y' =
      (x - rootLeg a d 0 y) * x' + rootLeg a d 0 y * (x' - rootLeg a d 0 y') by
    rw [sub_mul, mul_sub]; abel]
  exact add_mem (mul_mem_powerMultiples _ hy).2 (mul_mem_powerMultiples _ hy').1

/-- Elements reading alike in every truncation are equal. -/
theorem eq_of_isTruncClass {x x' : RootPower a d 1}
    (h : ∀ K, ∃ t, IsTruncClass K x t ∧ IsTruncClass K x' t) : x = x' := by
  refine sub_eq_zero.1 (rootPower_eq_zero _ fun K ↦ ?_)
  obtain ⟨t, ⟨y, hy, rfl⟩, y', hy', e⟩ := h K
  obtain ⟨z, hz⟩ : ∃ z, y - y' = (X : PowerSeries k) ^ K • z := by
    obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y
    obtain ⟨u', rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal a d).ringCon) y'
    obtain ⟨z, hz⟩ := exists_smul_eq_of_mem_truncIdeal (truncMk_eq_iff.1 e.symm)
    exact ⟨z, (map_sub (mk a d) u u').symm.trans hz⟩
  have hm : rootLeg a d 0 y - rootLeg a d 0 y' ∈ powerMultiples a d 1 (2 * K) :=
    ⟨rootLeg a d 0 z, by
      rw [← map_sub, hz, rootLeg_smul, HAdic.squareParameter_X_pow]
      rfl⟩
  obtain ⟨v, hv⟩ := mem_powerMultiples.1 (sub_mem (add_mem hy hm) hy')
  refine ⟨(X : PowerSeries k) ^ K • v, ?_⟩
  rw [smul_smul, ← pow_add, ← two_mul, hv]
  abel

end Class

section Sandwich

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} [IsSymmetrisedCartan D.a d]

/-- The sandwich `a ⊗ b ↦ a c S (b)` in the truncation. -/
def truncSandwich {K : ℕ} (c : Truncation D.a d K) :
    Truncation D.a d K ⊗[TruncScalar k K] Truncation D.a d K →ₗ[TruncScalar k K]
      Truncation D.a d K :=
  LinearMap.mul' _ _ ∘ₗ TensorProduct.map (LinearMap.mulRight _ c) (HopfAlgebra.antipode _)

omit [Fintype I] [DecidableEq I] in
@[simp]
theorem truncSandwich_tmul {K : ℕ} (c a b : Truncation D.a d K) :
    truncSandwich c (a ⊗ₜ b) = a * c * HopfAlgebra.antipode (TruncScalar k K) b := rfl

variable (h : IsStandardData D d w)

omit [IsSymmetrisedCartan D.a d] in
/-- The sandwich by a pair of legs of `U_ℏ`. -/
theorem sandwichLeg_legs (x : FormalQuantumGroup D.a d) (u : PowerSeries (Free I k))
    (z : RootPower D.a d 1) :
    sandwichLeg h (0 : Fin 1) (rootLeg D.a d 0 x * rootLeg D.a d 1 (mk D.a d u)) z =
      rootLeg D.a d 0 x * (z * rootLeg D.a d 0 (mk D.a d (antipodeSeries d u).unop)) := by
  rw [map_mul, Module.End.mul_apply, sandwichLeg,
    legAction_rootLeg_left h (sandwich_injective (0 : Fin 1)) (i := 0) rfl,
    legAction_rootLeg_right h (sandwich_injective (0 : Fin 1)) (i := 1) rfl]

/-- The sandwich by a series in `ℏ` reads in the truncation as the sandwich there. -/
theorem isTruncClass_sandwichLeg (K : ℕ) (y₀ : FormalQuantumGroup D.a d)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    IsTruncClass K (sandwichLeg h (0 : Fin 1) (rootMk D.a d 2 (HAdic.squareParameter (k := k) u))
        (rootLeg D.a d 0 y₀))
      (truncSandwich (truncProj D.a d K y₀) (truncSquare D.a d K u)) := by
  set P := fun u : PowerSeries (⨂[k] _ : Fin 2, Free I k) ↦
    IsTruncClass K (sandwichLeg h (0 : Fin 1) (rootMk D.a d 2 (HAdic.squareParameter (k := k) u))
        (rootLeg D.a d 0 y₀))
      (truncSandwich (truncProj D.a d K y₀) (truncSquare D.a d K u)) with hP
  have hadd : ∀ u v, P u → P v → P (u + v) := by
    rintro u v ⟨y, hy, e⟩ ⟨y', hy', e'⟩
    refine ⟨y + y', ?_, ?_⟩
    · simp only [map_add, LinearMap.add_apply]
      convert add_mem hy hy' using 1
      abel
    · simp only [map_add, e, e']
  have hX : ∀ (m : ℕ) u, P u → P (X ^ m * u) := by
    rintro m u ⟨y, hy, e⟩
    refine ⟨mk D.a d (X ^ m) * y, ?_, ?_⟩
    · obtain ⟨v, hv⟩ := mem_powerMultiples.1 hy
      refine mem_powerMultiples.2 ⟨(X : PowerSeries k) ^ (2 * m) • v, ?_⟩
      rw [map_mul, HAdic.squareParameter_X_pow, ← X_pow_smul_rootMk, map_smul, LinearMap.smul_apply,
        smul_comm, hv, smul_sub]
      congr 1
      rw [show mk D.a d (X ^ m) * y = (X : PowerSeries k) ^ m • y by
          rw [Algebra.smul_def]
          change _ = mk D.a d (scalarSeries (X ^ m : PowerSeries k)) * y
          simp [scalarSeries], rootLeg_smul, HAdic.squareParameter_X_pow]
    · rw [map_mul, map_mul, truncProj_mk, e, truncSquare, map_pow, map_pow, truncEval_X,
        truncMk_X, ← map_pow, ← map_pow, ← Algebra.smul_def, ← Algebra.smul_def, map_smul]
  have hC : ∀ b, P (C b) := fun b ↦ by
    induction b using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
    | smul_tprod c f =>
      refine ⟨c • (mk D.a d (C (f 0)) * y₀ *
        mk D.a d (antipodeSeries d (C (f 1))).unop), ?_, ?_⟩
      · simp only [C_smul, map_smul]
        rw [← algebraMap_smul (PowerSeries k) c (rootMk D.a d 2 _), map_smul, LinearMap.smul_apply,
          algebraMap_smul, ← smul_sub]
        refine Submodule.smul_of_tower_mem _ c ?_
        rw [C_tprod_two, map_mul, map_mul, ← rootLeg_mk, ← rootLeg_mk, sandwichLeg_legs h,
          map_mul (rootLeg D.a d (0 : Fin 1)), map_mul (rootLeg D.a d (0 : Fin 1)), mul_assoc,
          sub_self]
        exact Submodule.zero_mem _
      · simp only [C_smul, map_smul, LinearMap.map_smul_of_tower]
        congr 1
        rw [C_tprod_two, map_mul (truncSquare D.a d K), truncSquare_legSeries_zero,
          truncSquare_legSeries_one,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, truncSandwich_tmul,
          antipode_truncMk, map_mul, map_mul, truncProj_mk, truncProj_mk]
  obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq u K
  rw [sub_eq_iff_eq_add] at hv
  rw [hv]
  refine hadd _ _ ⟨0, ?_, ?_⟩ ?_
  · rw [map_zero, sub_zero, map_mul, HAdic.squareParameter_X_pow, ← X_pow_smul_rootMk, map_smul]
    exact mem_powerMultiples.2 ⟨_, rfl⟩
  · rw [map_mul, truncSquare, truncEval_X_pow, zero_mul, map_zero, map_zero]
  · refine Finset.sum_induction _ P hadd ?_ fun m _ ↦ hX m _ (hC _)
    exact ⟨0, by simp, by simp⟩

omit [Fintype I] [DecidableEq I] in
/-- The antipode of the Drinfeld element of `z` is the sandwich by `(S ⊗ S) z`. -/
theorem antipode_drinfeldElement_eq {K : ℕ}
    (z : Truncation D.a d K ⊗[TruncScalar k K] Truncation D.a d K) :
    HopfAlgebra.antipode (TruncScalar k K) (drinfeldElement z) =
      truncSandwich 1 (TensorProduct.map (HopfAlgebra.antipode (TruncScalar k K))
        (HopfAlgebra.antipode (TruncScalar k K)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp [drinfeldElement]
  | tmul x y => simp [drinfeldElement, HopfAlgebra.antipode_mul_antidistrib]
  | add x y hx hy => simp only [drinfeldElement, map_add] at hx hy ⊢; rw [hx, hy]

include h in
omit [IsSymmetrisedCartan D.a d] in
/-- The flipped sandwich of `g⁻¹` is the antipode of the sandwich times `g`. -/
theorem truncSandwich_flip [IsSymmetrisedCartan D.a d] {K : ℕ}
    (z : Truncation D.a d K ⊗[TruncScalar k K] Truncation D.a d K) :
    truncSandwich (truncBalanced D d w K (-1)) (tensorFlip (TruncScalar k K) z) =
      HopfAlgebra.antipode (TruncScalar k K) (truncSandwich 1 z * truncBalanced D d w K 1) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [tensorFlip, Algebra.TensorProduct.comm_tmul, truncSandwich_tmul, mul_one,
      HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, antipode_antipode_truncation h]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, truncBalanced_neg_mul, one_mul]
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]

end Sandwich

namespace IsStandardData

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)
include h

/-- The sandwich of `1` by the R-matrix is the ribbon element times the inverse balanced
element. -/
theorem sandwichLeg_rMatrix_one :
    sandwichLeg h (0 : Fin 1) (rootRMatrix h : RootPower D.a d 2) 1 =
      (ribbonUnit h : RootPower D.a d 1) * rootBalanced D d w (-1) := by
  have e := h.rootMerge_rMatrix_inv_balanced
  have h2 := rootMerge_rMatrix_inv h (zero_ne_one : (0 : Fin 2) ≠ 1) (rootBalanced D d w 1)
  rw [rootBalanced_mul_neg, show rootPlace D.a d (pairLeg (zero_ne_one : (0 : Fin 2) ≠ 1))
      (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) = ↑(rootRMatrix h)⁻¹ from
    DFunLike.congr_fun (rootPower_algHom_ext
      (φ := rootPlace D.a d (pairLeg (zero_ne_one : (0 : Fin 2) ≠ 1))) (ψ := AlgHom.id _ _)
      fun i y ↦ by
        rw [rootPlace_rootLeg, AlgHom.id_apply]
        fin_cases i <;> rfl) _, e] at h2
  have h3 := congrArg (rootProject D.a d (singleLeg (0 : Fin 2))) h2
  rw [rootProject_rootPlace, rootProject_rootPlace] at h3
  rw [h3, mul_assoc, rootBalanced_mul_neg, mul_one]

/-- The ribbon element reads as `S u g` in every truncation. -/
theorem isTruncClass_ribbonUnit (K : ℕ) [IsSymmetrisedCartan D.a d] :
    IsTruncClass K (ribbonUnit h : RootPower D.a d 1)
      (HopfAlgebra.antipode (TruncScalar k K) (truncDrinfeld K h) * truncBalanced D d w K 1) := by
  have e := h.sandwichLeg_rMatrix_one
  have hg : rootBalanced D d w (-1) * rootBalanced D d w 1 = 1 := by
    simpa using rootBalanced_mul_neg (D := D) (d := d) (w := w) (-1)
  have hr : (ribbonUnit h : RootPower D.a d 1) =
      sandwichLeg h (0 : Fin 1) (rootRMatrix h : RootPower D.a d 2) 1 * rootBalanced D d w 1 := by
    rw [e, mul_assoc, hg, mul_one]
  rw [hr]
  refine IsTruncClass.mul ?_ (isTruncClass_rootLeg K _)
  have := isTruncClass_sandwichLeg h K 1 (rMatrixSeries D d w h)
  rw [show rootLeg D.a d (0 : Fin 1) (1 : FormalQuantumGroup D.a d) = 1 from map_one _,
    show truncProj D.a d K (1 : FormalQuantumGroup D.a d) = 1 from map_one _] at this
  rw [truncDrinfeld, antipode_drinfeldElement_eq,
    (isUniversalRMatrix_truncR K h).map_antipode_antipode]
  exact this

/-- The ribbon element is central. -/
theorem ribbonUnit_commute (z : RootPower D.a d 1) :
    Commute (ribbonUnit h : RootPower D.a d 1) z := by
  have := h.isSymmetrisedCartan
  have hleg : ∀ y, Commute (ribbonUnit h : RootPower D.a d 1) (rootLeg D.a d 0 y) := fun y ↦
    eq_of_isTruncClass fun K ↦ ⟨_,
      (h.isTruncClass_ribbonUnit K).mul (isTruncClass_rootLeg K y),
      (commute_antipode_drinfeld_mul_balanced h _).eq ▸
        (isTruncClass_rootLeg K y).mul (h.isTruncClass_ribbonUnit K)⟩
  rw [← rootLeg_evenValue_add z]
  exact (hleg _).add_right ((hleg _).smul_right _)

/-- The flipped R-matrix sandwiches the inverse balanced element to the ribbon element. -/
theorem sandwichLeg_flipRMatrix_balanced :
    sandwichLeg h (0 : Fin 1) (flipRMatrix h : RootPower D.a d 2) (rootBalanced D d w (-1)) =
      ribbonUnit h := by
  have := h.isSymmetrisedCartan
  refine eq_of_isTruncClass fun K ↦ ⟨_, ?_, h.isTruncClass_ribbonUnit K⟩
  have e := isTruncClass_sandwichLeg h K
    (FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)))
    (HAdic.flip (k := k) (rMatrixSeries D d w h))
  rw [← rootPlace_pairLeg_one_zero_rootMk, truncProj_mk, truncSquare_flip,
    show truncMk D.a d K (balancedSeries D d w (-1)) = truncBalanced D d w K (-1) from rfl,
    truncSandwich_flip h] at e
  have hS : HopfAlgebra.antipode (TruncScalar k K) (truncRibbon K h) =
      HopfAlgebra.antipode (TruncScalar k K) (truncDrinfeld K h) * truncBalanced D d w K 1 := by
    rw [truncRibbon, HopfAlgebra.antipode_mul_antidistrib, antipode_truncBalanced, neg_neg]
  have hu : truncSandwich 1 (truncSquare D.a d K (rMatrixSeries D d w h)) =
      HopfAlgebra.antipode (TruncScalar k K) (truncDrinfeld K h) := by
    rw [truncDrinfeld, antipode_drinfeldElement_eq,
      (isUniversalRMatrix_truncR K h).map_antipode_antipode]
    rfl
  rw [hu, ← hS, antipode_truncRibbon, hS] at e
  exact e

end IsStandardData

end Canon.FormalQuantumGroup

end
