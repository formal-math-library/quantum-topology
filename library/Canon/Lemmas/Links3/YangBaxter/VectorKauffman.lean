import Canon.Lemmas.BMW.VectorDatum
import Canon.Lemmas.Links3.YangBaxter.OfDatum
import Canon.Published3.YangBaxter.VectorCupCap

/-!
# The relations of the braiding, the cup and the cap of the vector representations

For `ε = 1`, and for `ε = -1` and even `N`, the braiding `YangBaxter.vectorBraiding`, the cup
`vectorCup` and the cap `vectorCap` satisfy the relations of a Kauffman braiding, for every
`q ≠ 0`.  For `q ^ 2 ≠ 1` they have the coordinates of a braiding datum; for `q ^ 2 = 1` the
braiding is the flip of the two factors with signs.
-/

open TensorProduct

namespace Published3

variable {K : Type*} [Field K] {ε : ℤˣ} {N : ℕ} {q : K}

/-- The value of the cap on a pure tensor. -/
theorem vectorCap_tmul (x y : Fin N → K) :
    vectorCap ε N q (x ⊗ₜ y) =
      ∑ i, (YangBaxter.vectorWeight ε N q i)⁻¹ * (x i * y (Fin.rev i)) := by
  rw [vectorCap, LinearMap.sum_apply]
  rfl

/-- The value of the cap on a tensor of basis vectors. -/
theorem vectorCap_single (i j : Fin N) :
    vectorCap ε N q (Pi.single i 1 ⊗ₜ Pi.single j 1) =
      if j = Fin.rev i then (YangBaxter.vectorWeight ε N q i)⁻¹ else 0 := by
  rw [vectorCap_tmul, Finset.sum_eq_single i (fun a _ ha => by
      rw [Pi.single_eq_of_ne ha, zero_mul, mul_zero]) fun h => absurd (Finset.mem_univ _) h,
    Pi.single_eq_same, one_mul, Pi.single_apply]
  by_cases h : j = Fin.rev i
  · rw [if_pos h, if_pos h.symm, mul_one]
  · rw [if_neg h, if_neg (Ne.symm h), mul_zero]

/-- The cup has the coordinates of the datum of a vector representation. -/
theorem vectorCup_eq_cupOf {d : BMW.Datum K K (Fin N)} (hd : BMW.IsVector ε N q d) :
    vectorCup ε N q = cupOf (Pi.basisFun K (Fin N)) d.C := by
  rw [cupOf, Finset.sum_comm, vectorCup]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (Fin.rev j) (fun i _ hi => by rw [hd.C_eq, if_neg hi, zero_smul])
    fun h => absurd (Finset.mem_univ _) h, hd.C_eq, if_pos rfl, Pi.basisFun_apply,
    Pi.basisFun_apply]

/-- The cap has the coordinates of the datum of a vector representation. -/
theorem vectorCap_eq_capOf {d : BMW.Datum K K (Fin N)} (hd : BMW.IsVector ε N q d) :
    vectorCap ε N q = capOf (Pi.basisFun K (Fin N)) d.D := by
  refine ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).ext fun ⟨i, j⟩ => ?_
  rw [Module.Basis.tensorProduct_apply, capOf_tmul, Pi.basisFun_apply, Pi.basisFun_apply,
    vectorCap_single, hd.D_eq]

/-- The braiding has the coordinates of the datum of a vector representation. -/
theorem vectorBraiding_eq_matX {d : BMW.Datum K K (Fin N)} (hd : BMW.IsVector ε N q d) :
    YangBaxter.vectorBraiding ε N q = d.matX := by
  ext ⟨c, e⟩ ⟨a, b⟩
  exact (hd.X_eq c e a b).symm

/-- The vector representations of both series have a braiding datum. -/
theorem exists_vectorDatum (ε : ℤˣ) (N : ℕ) (hq : q ≠ 0) (hz : q ^ 2 ≠ 1) (h : ε = 1 ∨ Even N) :
    ∃ d : BMW.Datum K K (Fin N), BMW.IsVector ε N q d := by
  have hz' : q ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hz
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨_, BMW.orthDatum_isVector K q hq hz' N⟩
  · obtain ⟨r, rfl⟩ := even_iff_two_dvd.mp (h.resolve_left (by decide))
    exact ⟨_, BMW.sympDatum_isVector K q hq hz' r⟩

section Weight

/-- The coefficients of the invariant tensor are not zero. -/
theorem vectorWeight_ne_zero (hq : q ≠ 0) (i : Fin N) : YangBaxter.vectorWeight ε N q i ≠ 0 := by
  unfold YangBaxter.vectorWeight
  split_ifs
  · exact one_ne_zero
  · exact mul_ne_zero (by rcases Int.units_eq_one_or ε with h | h <;> simp [h])
      (zpow_ne_zero _ hq)

/-- Opposite weights of the vector representation are inverse. -/
theorem vectorRho_rev (ε : ℤˣ) (N : ℕ) (i : Fin N) :
    YangBaxter.vectorRho ε N (Fin.rev i) = -YangBaxter.vectorRho ε N i := by
  have h : ((Fin.rev i : Fin N) : ℤ) = (N : ℤ) - 1 - i := by
    rw [Fin.val_rev]
    omega
  rw [YangBaxter.vectorRho, YangBaxter.vectorRho, h,
    show (N : ℤ) - 1 - 2 * ((N : ℤ) - 1 - i) = -((N : ℤ) - 1 - 2 * i) by ring, Left.sign_neg]
  push_cast
  ring

/-- The quotient of the coefficients of the invariant tensor at opposite indices. -/
theorem vectorWeight_rev_mul_inv (h : ε = 1 ∨ Even N) (i : Fin N) :
    YangBaxter.vectorWeight ε N q (Fin.rev i) * (YangBaxter.vectorWeight ε N q i)⁻¹ =
      ((ε : ℤ) : K) * q ^ (-YangBaxter.vectorRho ε N i) := by
  have hε : (((ε : ℤ) : K))⁻¹ = ((ε : ℤ) : K) := by
    rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have h1 : ((Fin.rev i : Fin N) : ℕ) = N - 1 - i := by
    rw [Fin.val_rev]
    omega
  have h2 := i.isLt
  unfold YangBaxter.vectorWeight
  rw [vectorRho_rev]
  split_ifs with h3 h4 h4
  · have h5 : ε = 1 := h.resolve_right fun ⟨m, hm⟩ => by omega
    have h6 : (N : ℤ) - 1 - 2 * (i : ℤ) = 0 := by omega
    simp [YangBaxter.vectorRho, h5, h6]
  · rw [one_mul, mul_inv, hε, zpow_neg]
  · rw [inv_one, mul_one]
  · omega

/-- A strand bent to one side by the cup and the cap of a vector representation is straight. -/
theorem capLeft_vectorCup (hq : q ≠ 0) (v : Fin N → K) :
    capLeft (vectorCap ε N q)
      ((TensorProduct.assoc K _ _ _).symm (v ⊗ₜ vectorCup ε N q)) = v := by
  have h1 : ∀ a : Fin N, capLeft (vectorCap ε N q)
      ((TensorProduct.assoc K _ _ _).symm (Pi.single a 1 ⊗ₜ vectorCup ε N q)) = Pi.single a 1 := by
    intro a
    simp only [vectorCup, tmul_sum, tmul_smul, map_sum, map_smul, TensorProduct.assoc_symm_tmul,
      capLeft_tmul, vectorCap_single, Fin.rev_inj, smul_smul]
    rw [Finset.sum_eq_single a (fun i _ hi => by rw [if_neg hi, mul_zero, zero_smul])
      fun h => absurd (Finset.mem_univ _) h, if_pos rfl,
      mul_inv_cancel₀ (vectorWeight_ne_zero hq a), one_smul]
  have h2 : capLeft (vectorCap ε N q) ∘ₗ (TensorProduct.assoc K _ _ _).symm.toLinearMap ∘ₗ
      (TensorProduct.mk K (Fin N → K) _).flip (vectorCup ε N q) = LinearMap.id :=
    (Pi.basisFun K (Fin N)).ext fun a => by
      rw [Pi.basisFun_apply]
      exact h1 a
  exact LinearMap.congr_fun h2 v

/-- A strand bent to the other side by the cup and the cap of a vector representation is
straight. -/
theorem capRight_vectorCup (hq : q ≠ 0) (v : Fin N → K) :
    capRight (vectorCap ε N q) (vectorCup ε N q ⊗ₜ v) = v := by
  have h1 : ∀ a : Fin N, capRight (vectorCap ε N q)
      (vectorCup ε N q ⊗ₜ Pi.single a 1) = Pi.single a 1 := by
    intro a
    simp only [vectorCup, sum_tmul, ← smul_tmul', map_sum, map_smul, capRight_tmul,
      vectorCap_single, smul_smul]
    rw [Finset.sum_eq_single (Fin.rev a) (fun i _ hi => by
        rw [if_neg fun h => hi (by rw [h, Fin.rev_rev]), mul_zero, zero_smul])
      fun h => absurd (Finset.mem_univ _) h, if_pos (Fin.rev_rev a).symm, Fin.rev_rev,
      mul_inv_cancel₀ (vectorWeight_ne_zero hq _), one_smul]
  have h2 : capRight (vectorCap ε N q) ∘ₗ
      TensorProduct.mk K _ (Fin N → K) (vectorCup ε N q) = LinearMap.id :=
    (Pi.basisFun K (Fin N)).ext fun a => by
      rw [Pi.basisFun_apply]
      exact h1 a
  exact LinearMap.congr_fun h2 v

end Weight

section SquareOne

/-- The sign with which the braiding exchanges two basis vectors when `q ^ 2 = 1`. -/
def flipSign (q : K) (a b : Fin N) : K :=
  if a = b then (if a = Fin.rev a then 1 else q) else if b = Fin.rev a then q else 1

/-- For `q ^ 2 = 1` the braiding is the flip with signs. -/
theorem vectorBraiding_of_sq_eq_one (hz : q ^ 2 = 1) (p s : Fin N × Fin N) :
    YangBaxter.vectorBraiding ε N q p s = if p = s.swap then flipSign q s.1 s.2 else 0 := by
  have h1 : q⁻¹ = q := inv_eq_of_mul_eq_one_left (by rw [← sq, hz])
  simp [YangBaxter.vectorBraiding, h1, flipSign, Prod.ext_iff]

/-- The signs of the two orders cancel. -/
theorem flipSign_mul_flipSign (hz : q ^ 2 = 1) (a b : Fin N) :
    flipSign q a b * flipSign q b a = 1 := by
  unfold flipSign
  by_cases h : a = b
  · subst h
    split_ifs <;> simp [← sq, hz]
  · have h1 : b = Fin.rev a ↔ a = Fin.rev b := by
      rw [eq_comm, Fin.rev_eq_iff]
    rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h2 : b = Fin.rev a
    · rw [if_pos h2, if_pos (h1.1 h2), ← sq, hz]
    · rw [if_neg h2, if_neg fun h3 => h2 (h1.2 h3), mul_one]

/-- The sign is the same for a strand on either side of a cap. -/
theorem flipSign_rev (a b : Fin N) : flipSign q b (Fin.rev a) = flipSign q a b := by
  unfold flipSign
  by_cases h : a = b
  · subst h
    by_cases h1 : a = Fin.rev a
    · rw [if_pos h1, if_pos h1, if_pos rfl]
    · rw [if_neg h1, if_pos rfl, if_pos rfl, if_neg h1]
  · by_cases h1 : b = Fin.rev a
    · have h2 : b ≠ Fin.rev b := fun h3 => h (Fin.rev_injective (h1.symm.trans h3))
      rw [if_pos h1, if_neg h2, if_neg h, if_pos h1]
    · have h2 : Fin.rev a ≠ Fin.rev b := fun h3 => h (Fin.rev_injective h3)
      rw [if_neg h1, if_neg h2, if_neg h, if_neg h1]

/-- The sign with which opposite basis vectors are exchanged. -/
theorem flipSign_rev_self (hq : q ≠ 0) (h : ε = 1 ∨ Even N) (hz : q ^ 2 = 1) (i : Fin N) :
    flipSign q (Fin.rev i) i =
      (((ε : ℤ) : K) * q ^ ((N : ℤ) - ε))⁻¹ *
        (((ε : ℤ) : K) * q ^ (-YangBaxter.vectorRho ε N i)) := by
  have hε : ((ε : ℤ) : K) ≠ 0 := by rcases Int.units_eq_one_or ε with h | h <;> simp [h]
  have h1 : ((Fin.rev i : Fin N) : ℕ) = N - 1 - i := by
    rw [Fin.val_rev]
    omega
  have h2 : ∀ m : ℤ, q ^ (2 * m) = 1 := fun m => by
    rw [zpow_mul, zpow_ofNat, hz, one_zpow]
  have h3 := i.isLt
  rw [mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hε, one_mul, ← zpow_neg, ← zpow_add₀ hq, flipSign,
    Fin.rev_rev, if_pos rfl, YangBaxter.vectorRho]
  by_cases h4 : Fin.rev i = i
  · have h5 := congrArg Fin.val h4
    rw [h1] at h5
    have h6 : ε = 1 := h.resolve_right fun ⟨m, hm⟩ => by omega
    have h7 : (N : ℤ) - 1 - 2 * (i : ℤ) = 0 := by omega
    rw [if_pos h4, if_pos h4, h7, sign_zero, h6, ← h2 (-i)]
    congr 1
    simp
    omega
  · have h5 : (N : ℤ) - 1 - 2 * (i : ℤ) ≠ 0 := fun h6 => h4 (Fin.ext (by omega))
    rw [if_neg h4]
    have h6 : ∃ m : ℤ, -((N : ℤ) - ε) + -((N : ℤ) - 1 - 2 * i -
        ε * (SignType.sign ((N : ℤ) - 1 - 2 * (i : ℤ)) : ℤ)) = 2 * m + 1 := by
      rcases Int.units_eq_one_or ε with h | h <;> rcases lt_or_gt_of_ne h5 with h7 | h7
      · refine ⟨i - N, ?_⟩
        rw [h, sign_neg h7]
        simp
        omega
      · refine ⟨i - N + 1, ?_⟩
        rw [h, sign_pos h7]
        simp
        omega
      · refine ⟨i - N, ?_⟩
        rw [h, sign_neg h7]
        simp
        omega
      · refine ⟨i - N - 1, ?_⟩
        rw [h, sign_pos h7]
        simp
        omega
    obtain ⟨m, hm⟩ := h6
    rw [hm, zpow_add₀ hq, h2, one_mul, zpow_one]

end SquareOne

/-- The braiding of a vector representation is invertible. -/
theorem isUnit_det_vectorBraiding (hq : q ≠ 0) (h : ε = 1 ∨ Even N) :
    IsUnit (YangBaxter.vectorBraiding ε N q).det := by
  by_cases hz : q ^ 2 = 1
  · refine Matrix.isUnit_det_of_right_inverse (B := YangBaxter.vectorBraiding ε N q) ?_
    ext p s
    simp only [Matrix.mul_apply, vectorBraiding_of_sq_eq_one hz, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap,
      ite_mul, zero_mul, Matrix.one_apply]
    rw [flipSign_mul_flipSign hz]
  · obtain ⟨d, hd⟩ := exists_vectorDatum ε N hq hz h
    rw [vectorBraiding_eq_matX hd]
    refine Matrix.isUnit_det_of_right_inverse
      (B := d.matX - (d.q - d.q⁻¹) • 1 + (d.q - d.q⁻¹) • d.matE) ?_
    rw [mul_add, mul_sub, d.matX_mul_matX, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
      d.matX_mul_matE, smul_smul]
    abel

variable (hq : q ≠ 0) (h : ε = 1 ∨ Even N)

/-- The braiding of a vector representation, as an automorphism of the tensor square. -/
noncomputable def vectorCrossing :
    (Fin N → K) ⊗[K] (Fin N → K) ≃ₗ[K] (Fin N → K) ⊗[K] (Fin N → K) :=
  Matrix.toLinearEquiv ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
    (YangBaxter.vectorBraiding ε N q) (isUnit_det_vectorBraiding hq h)

/-- The braiding of a vector representation is the crossing of its datum. -/
theorem vectorCrossing_eq {d : BMW.Datum K K (Fin N)} (hd : BMW.IsVector ε N q d) :
    vectorCrossing hq h = (KauffmanBraiding.ofDatum (Pi.basisFun K (Fin N)) d).crossing := by
  refine LinearEquiv.toLinearMap_injective ?_
  change Matrix.toLin _ _ _ = Matrix.toLin _ _ _
  rw [vectorBraiding_eq_matX hd]

/-- The braiding on tensors of basis vectors. -/
theorem vectorCrossing_single (a b : Fin N) :
    vectorCrossing hq h (Pi.single a 1 ⊗ₜ Pi.single b 1) =
      ∑ p : Fin N × Fin N, YangBaxter.vectorBraiding ε N q p (a, b) •
        (Pi.single p.1 1 ⊗ₜ[K] Pi.single p.2 1) := by
  have h1 := Matrix.toLin_self ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
    ((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N)))
    (YangBaxter.vectorBraiding ε N q) (a, b)
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply] at h1
  refine h1.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [Module.Basis.tensorProduct_apply', Pi.basisFun_apply, Pi.basisFun_apply]

section SquareOne

variable (hz : q ^ 2 = 1)

include hz

/-- For `q ^ 2 = 1` the braiding exchanges two basis vectors up to a sign. -/
theorem vectorCrossing_single_of_sq (a b : Fin N) :
    vectorCrossing hq h (Pi.single a 1 ⊗ₜ Pi.single b 1) =
      flipSign q a b • (Pi.single b 1 ⊗ₜ[K] Pi.single a 1) := by
  rw [vectorCrossing_single]
  simp only [vectorBraiding_of_sq_eq_one hz, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Prod.swap_prod_mk]

/-- For `q ^ 2 = 1` the braiding is its own inverse. -/
theorem vectorCrossing_symm_of_sq : (vectorCrossing hq h).symm = vectorCrossing hq h := by
  refine LinearEquiv.toLinearMap_injective
    (((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).ext fun ⟨a, b⟩ => ?_)
  rw [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, Pi.basisFun_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_eq, LinearEquiv.coe_coe, vectorCrossing_single_of_sq hq h hz, map_smul,
    vectorCrossing_single_of_sq hq h hz, smul_smul, flipSign_mul_flipSign hz, one_smul]

end SquareOne

/-- The Yang–Baxter equation for the braiding of a vector representation. -/
theorem vectorCrossing_yang_baxter :
    (vectorCrossing hq h).toLinearMap.rTensor (Fin N → K) ∘ₗ
        YangBaxter.lTensorAssoc K (Fin N → K) (vectorCrossing hq h).toLinearMap ∘ₗ
          (vectorCrossing hq h).toLinearMap.rTensor (Fin N → K) =
      YangBaxter.lTensorAssoc K (Fin N → K) (vectorCrossing hq h).toLinearMap ∘ₗ
        (vectorCrossing hq h).toLinearMap.rTensor (Fin N → K) ∘ₗ
          YangBaxter.lTensorAssoc K (Fin N → K) (vectorCrossing hq h).toLinearMap := by
  by_cases hz : q ^ 2 = 1
  · refine (((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).tensorProduct
      (Pi.basisFun K (Fin N))).ext fun ⟨⟨a, b⟩, c⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, YangBaxter.lTensorAssoc,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, vectorCrossing_single_of_sq hq h hz,
      ← smul_tmul', tmul_smul, map_smul, TensorProduct.assoc_symm_tmul, smul_smul]
    congr 1
    ring
  · obtain ⟨d, hd⟩ := exists_vectorDatum ε N hq hz h
    rw [vectorCrossing_eq _ _ hd]
    exact (KauffmanBraiding.ofDatum (Pi.basisFun K (Fin N)) d).yang_baxter

/-- A strand passes across the cap of a vector representation. -/
theorem vectorCrossing_cap_slide :
    capRight (vectorCap ε N q) ∘ₗ (vectorCrossing hq h).toLinearMap.rTensor (Fin N → K) =
      capLeft (vectorCap ε N q) ∘ₗ
        YangBaxter.lTensorAssoc K (Fin N → K) (vectorCrossing hq h).symm.toLinearMap := by
  by_cases hz : q ^ 2 = 1
  · refine (((Pi.basisFun K (Fin N)).tensorProduct (Pi.basisFun K (Fin N))).tensorProduct
      (Pi.basisFun K (Fin N))).ext fun ⟨⟨a, b⟩, c⟩ => ?_
    simp only [Module.Basis.tensorProduct_apply, Pi.basisFun_apply, LinearMap.comp_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_coe, YangBaxter.lTensorAssoc,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul, vectorCrossing_symm_of_sq hq h hz,
      vectorCrossing_single_of_sq hq h hz, ← smul_tmul', tmul_smul, map_smul,
      TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul, vectorCap_single]
    split_ifs with hc
    · rw [hc, flipSign_rev]
    · simp
  · obtain ⟨d, hd⟩ := exists_vectorDatum ε N hq hz h
    rw [vectorCrossing_eq _ _ hd, vectorCap_eq_capOf hd]
    exact (KauffmanBraiding.ofDatum (Pi.basisFun K (Fin N)) d).cap_slide

/-- The skein relation for the braiding of a vector representation. -/
theorem vectorCrossing_sub_symm (x : (Fin N → K) ⊗[K] (Fin N → K)) :
    vectorCrossing hq h x - (vectorCrossing hq h).symm x =
      (q - q⁻¹) • (x - vectorCap ε N q x • vectorCup ε N q) := by
  by_cases hz : q ^ 2 = 1
  · have h1 : q⁻¹ = q := inv_eq_of_mul_eq_one_left (by rw [← sq, hz])
    rw [vectorCrossing_symm_of_sq hq h hz, h1, sub_self, sub_self, zero_smul]
  · obtain ⟨d, hd⟩ := exists_vectorDatum ε N hq hz h
    rw [vectorCrossing_eq _ _ hd, vectorCup_eq_cupOf hd, vectorCap_eq_capOf hd, ← hd.q_eq]
    exact (KauffmanBraiding.ofDatum (Pi.basisFun K (Fin N)) d).skein x

/-- The kink relation for the braiding of a vector representation. -/
theorem vectorCrossing_vectorCup :
    vectorCrossing hq h (vectorCup ε N q) =
      (((ε : ℤ) : K) * q ^ ((N : ℤ) - ε))⁻¹ • vectorCup ε N q := by
  by_cases hz : q ^ 2 = 1
  · have h1 : ∀ i : Fin N, YangBaxter.vectorWeight ε N q i * flipSign q (Fin.rev i) i =
        (((ε : ℤ) : K) * q ^ ((N : ℤ) - ε))⁻¹ * YangBaxter.vectorWeight ε N q (Fin.rev i) :=
      fun i => by
      have h2 := vectorWeight_rev_mul_inv (q := q) h i
      rw [← div_eq_mul_inv, div_eq_iff (vectorWeight_ne_zero hq i)] at h2
      rw [h2, ← mul_assoc, mul_comm, flipSign_rev_self hq h hz]
    rw [vectorCup, map_sum, Finset.smul_sum, ← Equiv.sum_comp Fin.revPerm fun i =>
      (((ε : ℤ) : K) * q ^ ((N : ℤ) - ε))⁻¹ • _ • _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, vectorCrossing_single_of_sq hq h hz, smul_smul, smul_smul, Fin.revPerm_apply,
      Fin.rev_rev, h1]
  · obtain ⟨d, hd⟩ := exists_vectorDatum ε N hq hz h
    rw [vectorCrossing_eq _ _ hd, vectorCup_eq_cupOf hd, ← hd.a_eq]
    exact (KauffmanBraiding.ofDatum (Pi.basisFun K (Fin N)) d).crossing_cup

end Published3
