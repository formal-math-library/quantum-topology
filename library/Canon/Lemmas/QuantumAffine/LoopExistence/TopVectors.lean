import Canon.Lemmas.QuantumAffine.LoopExistence.Adjoint
import Canon.Lemmas.QuantumAffine.LoopExistence.RootTriples
import Canon.Lemmas.QuantumAffine.TensorCoproduct
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.QuantumGroup.QuantumAffineRestriction
import Canon.Hopf.Representation

/-!
# The extreme vectors of the two adjoint modules of degree one

Along a path to the highest root `θ` the elements `Z = π(e₀ k_θ)` and `B = π(k_θ⁻¹ f₀)` have
weights `∓θ` and are killed by the lowering operators of the two adjoint actions.  On a tensor
product with the Drinfeld–Jimbo coproduct of the finite quantum group the same holds of
`Z₁ ⊗ 1 + k_θ ⊗ Z₂` and `B₁ ⊗ k_θ⁻¹ + 1 ⊗ B₂`, and their commutator is the sum of those of the
factors.

## Main statements

* `QuantumGroup.QuantumAffine.top_lowering`, `top_raising`.
* `QuantumGroup.QuantumAffine.tensor_top_lowering`, `tensor_top_raising`,
  `tensor_top_commutator`.
-/

open Module QuantumGroup TensorProduct

namespace QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {v : I → ℂˣ} {A : Type*} [Ring A]
  [Algebra ℂ A] {k : I → Aˣ} {μ : I → ℤ} {y : A}

/-- An inverse unit past a weight vector. -/
theorem inv_mul_of_mem_adWeight (hy : y ∈ adWeight C v k μ) (i : I) :
    (((k i)⁻¹ : Aˣ) : A) * y =
      ((v i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) • (y * ((k i)⁻¹ : Aˣ)) := by
  rw [inv_mul_smul (mem_adWeight.1 hy i), zpow_neg]

/-- A weight vector killed by a lowering operator commutes with it up to its scalar. -/
theorem adLower_eq_zero_iff (hy : y ∈ adWeight C v k μ) (i : I) (f : A) :
    adLower f (k i) y = 0 ↔ f * y = ((v i ^ (-C.toWeight μ i) : ℂˣ) : ℂ) • (y * f) := by
  rw [adLower_apply, sub_eq_zero, inv_mul_of_mem_adWeight hy, smul_mul_assoc, mul_assoc,
    Units.inv_mul_cancel_left]

/-- The same for the inverse unit. -/
theorem adLower_inv_eq_zero_iff (hy : y ∈ adWeight C v k μ) (i : I) (f : A) :
    adLower f (k i)⁻¹ y = 0 ↔ f * y = ((v i ^ C.toWeight μ i : ℂˣ) : ℂ) • (y * f) := by
  rw [adLower_apply, sub_eq_zero, inv_inv, mem_adWeight.1 hy i, smul_mul_assoc, mul_assoc,
    Units.mul_inv_cancel_left]

end QuantumAffine

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A]
  [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The monomials of the inverse weights are inverse. -/
theorem kWeight_neg_mul (μ : I → ℤ) :
    (kWeight C q (-μ) : QuantumAffine C q) * (kWeight C q μ : QuantumAffine C q) = 1 := by
  rw [← Units.val_mul, ← kWeight_add, neg_add_cancel, kWeight_zero, Units.val_one]

/-- The monomial of a weight and its inverse. -/
theorem kWeight_mul_neg (μ : I → ℤ) :
    (kWeight C q μ : QuantumAffine C q) * (kWeight C q (-μ) : QuantumAffine C q) = 1 := by
  rw [← Units.val_mul, ← kWeight_add, add_neg_cancel, kWeight_zero, Units.val_one]

/-- `k_θ` as the monomial of `θ`. -/
theorem kTheta_one (l : List I) (j : I) [DecidableEq I] :
    kTheta C q l j 1 = (kWeight C q (pathSum l j) : QuantumAffine C q) := by
  simp [kTheta, kWeight]

/-- `k_θ⁻¹` as the monomial of `-θ`. -/
theorem kTheta_neg_one (l : List I) (j : I) [DecidableEq I] :
    kTheta C q l j (-1) = (kWeight C q (-pathSum l j) : QuantumAffine C q) := by
  simp [kTheta, kWeight]
  rfl

/-- A monomial past a weight vector. -/
theorem map_kWeight_mul_of_mem {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C (qPow C q) (kImage π) μ) (ν : I → ℤ) :
    π (kWeight C q ν : QuantumAffine C q) * y =
      ((∏ i, (qPow C q i ^ C.toWeight μ i) ^ ν i : ℂˣ) : ℂ) •
        (y * π (kWeight C q ν : QuantumAffine C q)) := by
  suffices h : ∀ ν : I →₀ ℤ, π (kMonomial C q ν : QuantumAffine C q) * y =
      ((∏ i, (qPow C q i ^ C.toWeight μ i) ^ ν i : ℂˣ) : ℂ) •
        (y * π (kMonomial C q ν : QuantumAffine C q)) from
    h (Finsupp.equivFunOnFinite.symm ν)
  intro ν
  induction ν using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [kMonomial_add, Units.val_mul, map_mul, mul_assoc, hb, mul_smul_comm, ← mul_assoc, ha,
      smul_mul_assoc, smul_smul, mul_assoc, ← Units.val_mul, ← Finset.prod_mul_distrib]
    simp only [Finsupp.add_apply, zpow_add, mul_comm]
  | single i n =>
    have h : ((Units.map (π : QuantumAffine C q →* A) (kUnit C q i ^ n) : Aˣ) : A) * y =
        ((((qPow C q i ^ C.toWeight μ i) ^ n : ℂˣ)) : ℂ) •
          (y * ((Units.map (π : QuantumAffine C q →* A) (kUnit C q i ^ n) : Aˣ) : A)) := by
      rw [map_zpow]
      exact units_zpow_mul (mem_adWeight.1 hy i) n
    rw [kMonomial_single, Finset.prod_eq_single i (fun b _ hb => by
      rw [Finsupp.single_eq_of_ne hb, zpow_zero]) (fun hi => absurd (Finset.mem_univ i) hi),
      Finsupp.single_eq_same]
    exact h

variable [DecidableEq I]

/-- A monomial past a current of degree zero. -/
theorem map_kWeight_mul_x (ν : I → ℤ) (s : ℤˣ) (i : I) :
    π (kWeight C q ν : QuantumAffine C q) * π (x C q s i 0) =
      ((qPow C q i ^ ((s : ℤ) * C.toWeight ν i) : ℂˣ) : ℂ) •
        (π (x C q s i 0) * π (kWeight C q ν : QuantumAffine C q)) := by
  rw [← map_mul, kWeight_mul_x, map_smul, map_mul]

/-- Lowering along a path to the highest root ends at a vector killed by all lowering. -/
theorem F_foldr_eq_zero {v : I → ℂˣ} {W : (I → ℤ) → Submodule ℂ A}
    {E F : I → End ℂ A} {X : I → A} (D : DegreeOne C v W E F X) (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {l : List I} {j : I} (hpath : IsHighestRootPath C l j) (i : I) :
    F i (l.foldr (fun i => ⇑(F i)) (X j)) = 0 := by
  have h := (D.string_part i).lower_mem _ _ (foldr_mem_part D j l)
  rw [← neg_add'] at h
  by_contra hne
  have hθ : ∀ x, 0 ≤ pathSum l j x := fun x => by
    simp only [pathSum]
    split_ifs <;> positivity
  have hne0 : pathSum l j + Pi.single i 1 ≠ 0 := fun h0 => by
    have := congrFun h0 i
    have := hθ i
    simp at *
    omega
  obtain ⟨hr, -⟩ := D.finrank_part_le_one hC (add_nonneg hθ (Pi.single_nonneg.2 zero_le_one)) hne0
    fun h0 => hne ((Submodule.eq_bot_iff _).1 h0 _ h)
  have := (hC.isGreatest_highestRoot hind).2 hr i
  rw [← hpath.2] at this
  simp at this

section Top

variable {π} (hπ : π (cHalf C q 1) = 1) (hC : C.IsFiniteType)
  (hind : C.IsIndecomposable) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l : List I} {j : I}
  (hpath : IsHighestRootPath C l j)
include hπ hC hind hq hpath

/-- **The lowest vector of the degree one module.** -/
theorem top_lowering :
    π (eZero C q l j * kTheta C q l j 1) =
        l.foldr (fun i => ⇑(adLower (π (x C q (-1) i 0)) (kImage π i))) (π (x C q (-1) j 1)) ∧
      π (eZero C q l j * kTheta C q l j 1) ∈
        adWeight C (qPow C q) (kImage π) (-pathSum l j) ∧
      ∀ i, adLower (π (x C q (-1) i 0)) (kImage π i) (π (eZero C q l j * kTheta C q l j 1)) = 0 := by
  have h1 : π (eZero C q l j * kTheta C q l j 1) =
      l.foldr (fun i => ⇑(adLower (π (x C q (-1) i 0)) (kImage π i))) (π (x C q (-1) j 1)) := by
    rw [eZero, kTheta_neg_one, kTheta_one, mul_assoc, kWeight_neg_mul, mul_one, map_foldr_lowering]
  have D := degreeOne_lowering hπ hC hq
  exact ⟨h1, h1 ▸ adIntegrable_le _ (D.part_le _ (foldr_mem_part D j l)),
    fun i => h1 ▸ F_foldr_eq_zero D hC hind hpath i⟩

/-- **The lowest vector of the mirrored degree one module.** -/
theorem top_raising :
    π (kTheta C q l j (-1) * fZero C q l j) =
        l.foldr (fun i => ⇑(adLower (π (x C q 1 i 0)) (kImage π i)⁻¹)) (π (x C q 1 j (-1))) ∧
      π (kTheta C q l j (-1) * fZero C q l j) ∈
        adWeight C (qPow C q) (kImage π) (pathSum l j) ∧
      ∀ i, adLower (π (x C q 1 i 0)) (kImage π i)⁻¹
        (π (kTheta C q l j (-1) * fZero C q l j)) = 0 := by
  have h1 : π (kTheta C q l j (-1) * fZero C q l j) =
      l.foldr (fun i => ⇑(adLower (π (x C q 1 i 0)) (kImage π i)⁻¹)) (π (x C q 1 j (-1))) := by
    rw [fZero, kTheta_neg_one, kTheta_one, ← mul_assoc, kWeight_neg_mul, one_mul, map_foldr_raising]
  have D := degreeOne_raising hπ hC hq
  refine ⟨h1, ?_, fun i => h1 ▸ F_foldr_eq_zero D hC hind hpath i⟩
  have hmem := mem_adWeight_inv (μ := pathSum l j)
    (adIntegrable_le _ (D.part_le _ (foldr_mem_part D j l)))
  simp only [inv_inv] at hmem
  exact h1 ▸ hmem

/-- The commutator of the two lowest vectors from that of `e₀` and `f₀`. -/
theorem top_commutator {c : ℂ} (h : π (eZero C q l j) * π (fZero C q l j) -
      π (fZero C q l j) * π (eZero C q l j) =
      c • (π (kTheta C q l j (-1)) - π (kTheta C q l j 1))) :
    π (eZero C q l j * kTheta C q l j 1) * π (kTheta C q l j (-1) * fZero C q l j) -
        π (kTheta C q l j (-1) * fZero C q l j) * π (eZero C q l j * kTheta C q l j 1) =
      c • (π (kTheta C q l j (-1)) - π (kTheta C q l j 1)) := by
  obtain ⟨-, hZ, -⟩ := top_lowering hπ hC hind hq hpath
  obtain ⟨-, hB, -⟩ := top_raising hπ hC hind hq hpath
  set Z := π (eZero C q l j * kTheta C q l j 1) with hZd
  set B := π (kTheta C q l j (-1) * fZero C q l j) with hBd
  have hinv : π (kTheta C q l j 1) * π (kTheta C q l j (-1)) = 1 := by
    rw [← map_mul, kTheta_one, kTheta_neg_one, kWeight_mul_neg, map_one]
  have he : π (eZero C q l j) = Z * π (kTheta C q l j (-1)) := by
    rw [hZd, map_mul, mul_assoc, hinv, mul_one]
  have hf : π (fZero C q l j) = π (kTheta C q l j 1) * B := by
    rw [hBd, map_mul, ← mul_assoc, hinv, one_mul]
  have h0 : B * Z ∈ adWeight C (qPow C q) (kImage π) 0 := by
    simpa using mul_mem_adWeight hB hZ
  have hinv' : π (kTheta C q l j (-1)) * π (kTheta C q l j 1) = 1 := by
    rw [← map_mul, kTheta_one, kTheta_neg_one, kWeight_neg_mul, map_one]
  have hc : Commute (π (kTheta C q l j 1)) (B * Z) := by
    rw [kTheta_one]
    show _ = _
    rw [map_kWeight_mul_of_mem π h0, C.toWeight_zero]
    simp
  rw [← h, he, hf]
  congr 1
  · rw [mul_assoc, ← mul_assoc (π (kTheta C q l j (-1))), hinv', one_mul]
  · rw [mul_assoc, ← mul_assoc B, ← mul_assoc, hc.eq, mul_assoc, hinv, mul_one]

end Top

section Tensor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (π₁ : QuantumAffine C q →ₐ[ℂ] End ℂ V) (π₂ : QuantumAffine C q →ₐ[ℂ] End ℂ W)

/-- The tensor product of the restrictions to the finite quantum group. -/
noncomputable abbrev tensorRestrict :
    Uq ℂ q (RootDatum.rootLattice C) →ₐ[ℂ] End ℂ (V ⊗[ℂ] W) :=
  Hopf.tensorRep (π₁.comp (ofFinite C q)) (π₂.comp (ofFinite C q))

omit [Fintype I] [DecidableEq I] in
/-- The value of the restriction at `E_i`. -/
theorem ofFinite_E_eq (i : I) :
    ofFinite C q (Uq.E ℂ q (RootDatum.rootLattice C) i) = x C q 1 i 0 := by
  unfold ofFinite
  exact Uq.lift_E ..

omit [Fintype I] [DecidableEq I] in
/-- The value of the restriction at `F_i`. -/
theorem ofFinite_F_eq (i : I) :
    ofFinite C q (Uq.F ℂ q (RootDatum.rootLattice C) i) = x C q (-1) i 0 := by
  unfold ofFinite
  exact Uq.lift_F ..

omit [Fintype I] [DecidableEq I] in
/-- The value of the restriction at `K_μ`. -/
theorem ofFinite_K_eq (μ : I →₀ ℤ) :
    ofFinite C q (Uq.K ℂ q (RootDatum.rootLattice C) μ) =
      (kMonomial C q μ : QuantumAffine C q) := by
  unfold ofFinite
  exact Uq.lift_K ..

omit [Fintype I] [DecidableEq I] in
/-- The tensor product of the restrictions, through the coproduct. -/
theorem tensorRestrict_apply (u : Uq ℂ q (RootDatum.rootLattice C)) :
    tensorRestrict π₁ π₂ u = Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ) (M := V) (N := W)
      (Algebra.TensorProduct.map (π₁.comp (ofFinite C q)) (π₂.comp (ofFinite C q))
        (Uq.comul ℂ q (RootDatum.rootLattice C) u)) := rfl

omit [Fintype I] [DecidableEq I] in
/-- The image of `E_i` on the tensor product. -/
theorem tensorRestrict_E (i : I) :
    tensorRestrict π₁ π₂ (Uq.E ℂ q (RootDatum.rootLattice C) i) =
      endTensor ℂ V W (π₁ (x C q 1 i 0)) (kImage π₂ i) +
        endTensor ℂ V W 1 (π₂ (x C q 1 i 0)) := by
  simp [tensorRestrict_apply, ofFinite_E_eq, ofFinite_K_eq, Module.endTensorEndAlgHom_apply, endTensor_apply, kImage_val,
    kMonomial_single, kUnit]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The image of `F_i` on the tensor product. -/
theorem tensorRestrict_F (i : I) :
    tensorRestrict π₁ π₂ (Uq.F ℂ q (RootDatum.rootLattice C) i) =
      endTensor ℂ V W (π₁ (x C q (-1) i 0)) 1 +
        endTensor ℂ V W ((kImage π₁ i)⁻¹ : (End ℂ V)ˣ) (π₂ (x C q (-1) i 0)) := by
  simp [tensorRestrict_apply, ofFinite_F_eq, ofFinite_K_eq, Module.endTensorEndAlgHom_apply, endTensor_apply, kImage_inv_val,
    ← Finsupp.single_neg, kMonomial_single, kUnit]
  rfl

omit [DecidableEq I] in
/-- The image of `K_μ` on the tensor product. -/
theorem tensorRestrict_K (μ : I → ℤ) :
    tensorRestrict π₁ π₂
        (Uq.K ℂ q (RootDatum.rootLattice C) (Finsupp.equivFunOnFinite.symm μ)) =
      endTensor ℂ V W (π₁ (kWeight C q μ : QuantumAffine C q))
        (π₂ (kWeight C q μ : QuantumAffine C q)) := by
  simp [tensorRestrict_apply, ofFinite_K_eq, Module.endTensorEndAlgHom_apply, endTensor_apply, kWeight]
  rfl

variable {π₁ π₂} {k : I → (End ℂ (V ⊗[ℂ] W))ˣ}
  (hk : ∀ i, tensorRestrict π₁ π₂
    (Uq.K ℂ q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) = k i)
include hk

omit [Fintype I] [DecidableEq I] in
/-- The units on the tensor product. -/
theorem k_val (i : I) : (k i : End ℂ (V ⊗[ℂ] W)) =
    endTensor ℂ V W (kImage π₁ i : End ℂ V) (kImage π₂ i : End ℂ W) := by
  rw [← hk]
  simp [tensorRestrict_apply, ofFinite_K_eq, Module.endTensorEndAlgHom_apply, endTensor_apply, kImage_val,
    kMonomial_single, kUnit]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- Their inverses. -/
theorem k_inv_val (i : I) : ((k i)⁻¹ : (End ℂ (V ⊗[ℂ] W))ˣ) =
    endTensor ℂ V W ((kImage π₁ i)⁻¹ : (End ℂ V)ˣ) ((kImage π₂ i)⁻¹ : (End ℂ W)ˣ) := by
  refine left_inv_eq_right_inv (Units.inv_mul (k i)) ?_
  rw [k_val hk, endTensor_mul, Units.mul_inv, Units.mul_inv, endTensor_one]

omit [DecidableEq I] in
/-- A pure tensor of weight vectors has the sum of the weights. -/
theorem endTensor_mem_adWeight {μ ν : I → ℤ} {a : End ℂ V} {b : End ℂ W}
    (ha : a ∈ adWeight C (qPow C q) (kImage π₁) μ) (hb : b ∈ adWeight C (qPow C q) (kImage π₂) ν) :
    endTensor ℂ V W a b ∈ adWeight C (qPow C q) k (μ + ν) := by
  rw [mem_adWeight] at *
  intro i
  rw [k_val hk, endTensor_mul, ha i, hb i, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
    endTensor_mul, C.toWeight_add, Pi.add_apply, zpow_add, Units.val_mul]
  exact congrArg (fun t : ℂ => t • _) (mul_comm _ _)

variable (hπ₁ : π₁ (cHalf C q 1) = 1)
  (hπ₂ : π₂ (cHalf C q 1) = 1) (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
  (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {l : List I} {j : I} (hpath : IsHighestRootPath C l j)
include hπ₁ hπ₂ hC hind hq hpath

/-- **The lowest vector on the tensor product.** -/
theorem tensor_top_lowering :
    endTensor ℂ V W (π₁ (eZero C q l j * kTheta C q l j 1)) 1 +
        endTensor ℂ V W (π₁ (kTheta C q l j 1)) (π₂ (eZero C q l j * kTheta C q l j 1)) ∈
        adWeight C (qPow C q) k (-pathSum l j) ∧
      ∀ i, adLower (tensorRestrict π₁ π₂ (Uq.F ℂ q (RootDatum.rootLattice C) i)) (k i)
        (endTensor ℂ V W (π₁ (eZero C q l j * kTheta C q l j 1)) 1 +
          endTensor ℂ V W (π₁ (kTheta C q l j 1))
            (π₂ (eZero C q l j * kTheta C q l j 1))) = 0 := by
  obtain ⟨-, hZ₁, hZ₁'⟩ := top_lowering hπ₁ hC hind hq hpath
  obtain ⟨-, hZ₂, hZ₂'⟩ := top_lowering hπ₂ hC hind hq hpath
  set Z₁ := π₁ (eZero C q l j * kTheta C q l j 1)
  set Z₂ := π₂ (eZero C q l j * kTheta C q l j 1)
  rw [kTheta_one]
  set T := π₁ (kWeight C q (pathSum l j) : QuantumAffine C q) with hT
  have hT0 : T ∈ adWeight C (qPow C q) (kImage π₁) 0 := mem_adWeight.2 fun i => by
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val, hT,
      ← map_mul, ← map_mul, (commute_k_kWeight 1 i _).eq]
  have h1 : (1 : End ℂ W) ∈ adWeight C (qPow C q) (kImage π₂) 0 := mem_adWeight.2 fun i => by
    simp [C.toWeight_zero]
  refine ⟨add_mem (by simpa using endTensor_mem_adWeight hk hZ₁ h1)
    (by simpa using endTensor_mem_adWeight hk hT0 hZ₂), fun i => ?_⟩
  set c : ℂˣ := qPow C q i ^ C.toWeight (pathSum l j) i with hc
  have hw : -C.toWeight (-pathSum l j) i = C.toWeight (pathSum l j) i := by
    rw [C.toWeight_neg, Pi.neg_apply, neg_neg]
  have hf₁ := (adLower_eq_zero_iff hZ₁ i _).1 (hZ₁' i)
  have hf₂ := (adLower_eq_zero_iff hZ₂ i _).1 (hZ₂' i)
  have hk₁ := inv_mul_of_mem_adWeight hZ₁ i
  rw [hw] at hf₁ hf₂ hk₁
  have hTf : π₁ (x C q (-1) i 0) * T = (c : ℂ) • (T * π₁ (x C q (-1) i 0)) := by
    rw [hT, map_kWeight_mul_x π₁ _ (-1) i, smul_smul, ← Units.val_mul, hc, ← zpow_add]
    simp
  have hTk : (((kImage π₁ i)⁻¹ : (End ℂ V)ˣ) : End ℂ V) * T =
      T * ((kImage π₁ i)⁻¹ : (End ℂ V)ˣ) := by
    rw [kImage_inv_val, hT, ← map_mul, ← map_mul, (commute_k_kWeight (-1) i _).eq]
  rw [adLower_eq_zero_iff (μ := -pathSum l j)
    (add_mem (by simpa using endTensor_mem_adWeight hk hZ₁ h1)
      (by simpa using endTensor_mem_adWeight hk hT0 hZ₂)) i, hw, tensorRestrict_F]
  simp only [mul_add, add_mul, endTensor_mul, mul_one, one_mul, hf₁, hf₂, hk₁, hTf, hTk, map_smul,
    LinearMap.smul_apply, smul_add, ← hc]
  abel

/-- **The lowest vector of the mirrored action on the tensor product.** -/
theorem tensor_top_raising :
    endTensor ℂ V W (π₁ (kTheta C q l j (-1) * fZero C q l j)) (π₂ (kTheta C q l j (-1))) +
        endTensor ℂ V W 1 (π₂ (kTheta C q l j (-1) * fZero C q l j)) ∈
        adWeight C (qPow C q) k (pathSum l j) ∧
      ∀ i, adLower (tensorRestrict π₁ π₂ (Uq.E ℂ q (RootDatum.rootLattice C) i)) (k i)⁻¹
        (endTensor ℂ V W (π₁ (kTheta C q l j (-1) * fZero C q l j)) (π₂ (kTheta C q l j (-1))) +
          endTensor ℂ V W 1 (π₂ (kTheta C q l j (-1) * fZero C q l j))) = 0 := by
  obtain ⟨-, hB₁, hB₁'⟩ := top_raising hπ₁ hC hind hq hpath
  obtain ⟨-, hB₂, hB₂'⟩ := top_raising hπ₂ hC hind hq hpath
  set B₁ := π₁ (kTheta C q l j (-1) * fZero C q l j)
  set B₂ := π₂ (kTheta C q l j (-1) * fZero C q l j)
  rw [kTheta_neg_one]
  set T := π₂ (kWeight C q (-pathSum l j) : QuantumAffine C q) with hT
  have hT0 : T ∈ adWeight C (qPow C q) (kImage π₂) 0 := mem_adWeight.2 fun i => by
    rw [C.toWeight_zero, Pi.zero_apply, zpow_zero, Units.val_one, one_smul, kImage_val, hT,
      ← map_mul, ← map_mul, (commute_k_kWeight 1 i _).eq]
  have h1 : (1 : End ℂ V) ∈ adWeight C (qPow C q) (kImage π₁) 0 := mem_adWeight.2 fun i => by
    simp [C.toWeight_zero]
  refine ⟨add_mem (by simpa using endTensor_mem_adWeight hk hB₁ hT0)
    (by simpa using endTensor_mem_adWeight hk h1 hB₂), fun i => ?_⟩
  set c : ℂˣ := qPow C q i ^ C.toWeight (pathSum l j) i with hc
  have he₁ := (adLower_inv_eq_zero_iff hB₁ i _).1 (hB₁' i)
  have he₂ := (adLower_inv_eq_zero_iff hB₂ i _).1 (hB₂' i)
  have hk₂ := mem_adWeight.1 hB₂ i
  have hTe : π₂ (x C q 1 i 0) * T = (c : ℂ) • (T * π₂ (x C q 1 i 0)) := by
    rw [hT, map_kWeight_mul_x π₂ _ 1 i, smul_smul, ← Units.val_mul, hc, ← zpow_add,
      C.toWeight_neg]
    simp
  have hTk : (kImage π₂ i : End ℂ W) * T = T * (kImage π₂ i : End ℂ W) := by
    rw [kImage_val, hT, ← map_mul, ← map_mul, (commute_k_kWeight 1 i _).eq]
  rw [adLower_inv_eq_zero_iff (μ := pathSum l j)
    (add_mem (by simpa using endTensor_mem_adWeight hk hB₁ hT0)
      (by simpa using endTensor_mem_adWeight hk h1 hB₂)) i, tensorRestrict_E]
  simp only [mul_add, add_mul, endTensor_mul, mul_one, one_mul, he₁, he₂, hk₂, hTe, hTk, map_smul,
    LinearMap.smul_apply, smul_add, ← hc]
  abel

omit hk in
/-- **The commutator of the two lowest vectors on the tensor product.** -/
theorem tensor_top_commutator {c : ℂ}
    (h₁ : π₁ (eZero C q l j) * π₁ (fZero C q l j) - π₁ (fZero C q l j) * π₁ (eZero C q l j) =
      c • (π₁ (kTheta C q l j (-1)) - π₁ (kTheta C q l j 1)))
    (h₂ : π₂ (eZero C q l j) * π₂ (fZero C q l j) - π₂ (fZero C q l j) * π₂ (eZero C q l j) =
      c • (π₂ (kTheta C q l j (-1)) - π₂ (kTheta C q l j 1))) :
    (endTensor ℂ V W (π₁ (eZero C q l j * kTheta C q l j 1)) 1 +
          endTensor ℂ V W (π₁ (kTheta C q l j 1)) (π₂ (eZero C q l j * kTheta C q l j 1))) *
        (endTensor ℂ V W (π₁ (kTheta C q l j (-1) * fZero C q l j)) (π₂ (kTheta C q l j (-1))) +
          endTensor ℂ V W 1 (π₂ (kTheta C q l j (-1) * fZero C q l j))) -
      (endTensor ℂ V W (π₁ (kTheta C q l j (-1) * fZero C q l j)) (π₂ (kTheta C q l j (-1))) +
          endTensor ℂ V W 1 (π₂ (kTheta C q l j (-1) * fZero C q l j))) *
        (endTensor ℂ V W (π₁ (eZero C q l j * kTheta C q l j 1)) 1 +
          endTensor ℂ V W (π₁ (kTheta C q l j 1)) (π₂ (eZero C q l j * kTheta C q l j 1))) =
      c • (tensorRestrict π₁ π₂ (Uq.K ℂ q (RootDatum.rootLattice C)
            (Finsupp.equivFunOnFinite.symm (-pathSum l j))) -
          tensorRestrict π₁ π₂ (Uq.K ℂ q (RootDatum.rootLattice C)
            (Finsupp.equivFunOnFinite.symm (pathSum l j)))) := by
  have hZB₁ := top_commutator hπ₁ hC hind hq hpath h₁
  have hZB₂ := top_commutator hπ₂ hC hind hq hpath h₂
  obtain ⟨-, hB₁, -⟩ := top_raising hπ₁ hC hind hq hpath
  obtain ⟨-, hZ₂, -⟩ := top_lowering hπ₂ hC hind hq hpath
  rw [tensorRestrict_K, tensorRestrict_K, ← kTheta_one, ← kTheta_neg_one]
  set Z₁ := π₁ (eZero C q l j * kTheta C q l j 1)
  set B₁ := π₁ (kTheta C q l j (-1) * fZero C q l j)
  set Z₂ := π₂ (eZero C q l j * kTheta C q l j 1)
  set B₂ := π₂ (kTheta C q l j (-1) * fZero C q l j)
  have hTB := map_kWeight_mul_of_mem π₁ hB₁ (pathSum l j)
  have hTZ := map_kWeight_mul_of_mem π₂ hZ₂ (-pathSum l j)
  rw [← kTheta_one] at hTB
  rw [← kTheta_neg_one] at hTZ
  have hsc : ∏ i, (qPow C q i ^ C.toWeight (-pathSum l j) i) ^ (-pathSum l j) i =
      ∏ i, (qPow C q i ^ C.toWeight (pathSum l j) i) ^ pathSum l j i :=
    Finset.prod_congr rfl fun i _ => by simp [C.toWeight_neg]
  rw [hsc] at hTZ
  simp only [mul_add, add_mul, endTensor_mul, one_mul, mul_one]
  rw [hTB, hTZ, map_smul, map_smul, LinearMap.smul_apply, sub_eq_iff_eq_add.1 hZB₁,
    sub_eq_iff_eq_add.1 hZB₂]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply]
  module

end Tensor

end QuantumGroup.QuantumAffine
