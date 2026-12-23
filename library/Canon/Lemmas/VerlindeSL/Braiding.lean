/-
The braiding of comodules of `O_q(SL_n)` with the vector comodule, and its consequences for the
quantum trace.
-/
import Canon.Lemmas.VerlindeSL.PartialTrace
import Mathlib.Algebra.Field.GeomSum

/-!
# The braiding with the vector comodule

Let `V` be the vector comodule of `O_q(SL_n)` over `ℂ` and let `φ_ij` be the matrix coefficients
of the vector representation (`QuantumGroup.OqSL.rCoeff`), for a scalar `c` with
`c ^ n * q = 1`.

* `VerlindeSL.braidIso`: for every comodule `X`, the isomorphism of comodules `X ⊗ V ≅ V ⊗ X`
  that sends `x ⊗ e_j` to `∑ i, e_i ⊗ φ_ij · x`; it is natural in `X`
  (`VerlindeSL.braidIso_naturality`). That it is a map of comodules is the relation
  `QuantumGroup.OqSL.rtt`; it is bijective because it is triangular with invertible diagonal
  blocks.
* `VerlindeSL.mem_negligibleIdeal_iff_forall_comp`: a morphism `f` of tilting comodules is
  negligible exactly when the quantum trace of `f ≫ g` vanishes for all `g`.
* `VerlindeSL.toLinearMap_single_diag_eq`: the diagonal entries of an endomorphism of the vector
  comodule are equal when `q ^ 2 ≠ 1`.
* `VerlindeSL.Ver.isZero_vector_iff`: the vector object of the Verlinde category is zero exactly
  when `∑ i, q ^ (n - 1 - 2 i) = 0`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

section Braid

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)

/-- The linear map `x ↦ e_i ⊗ x` into `ℂⁿ ⊗ X`. -/
noncomputable def inclLeft (X : Type*) [AddCommGroup X] [Module ℂ X] (i : Fin n) :
    X →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] X :=
  TensorProduct.mk ℂ (Fin n → ℂ) X (Pi.single i 1)

@[simp]
theorem inclLeft_apply {X : Type*} [AddCommGroup X] [Module ℂ X] (i : Fin n) (x : X) :
    inclLeft X i x = (Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] x := rfl

/-- The braiding of a comodule `X` with the vector comodule, as a linear map
`X ⊗ ℂⁿ → ℂⁿ ⊗ X`: it sends `x ⊗ e_j` to `∑ i, e_i ⊗ φ_ij · x`, where the `φ_ij` are the matrix
coefficients of the vector representation. -/
noncomputable def braidLin (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] X :=
  ∑ i, ∑ j, inclLeft X i ∘ₗ FDComod.act (OqSL.rCoeff q hc i j) X ∘ₗ coeffRight X j

theorem braidLin_tmul_single (X : FDComod ℂ (OqSL ℂ q n).1) (x : X) (j : Fin n) :
    braidLin hc X (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      ∑ i, (Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] FDComod.act (OqSL.rCoeff q hc i j) X x := by
  simp only [braidLin, LinearMap.sum_apply, LinearMap.comp_apply, coeffRight_tmul, inclLeft_apply,
    Pi.single_apply, ite_smul, one_smul, zero_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · rw [if_pos rfl]
  · intro l _ hl
    rw [if_neg hl, map_zero, TensorProduct.tmul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mulTensor_single_tmul_lTensor (X : FDComod ℂ (OqSL ℂ q n).1) (m : Fin n)
    (a : (OqSL ℂ q n).1) (ψ : (OqSL ℂ q n).1 →ₗ[ℂ] (OqSL ℂ q n).1)
    (t : X ⊗[ℂ] (OqSL ℂ q n).1) :
    FDComod.mulTensor ℂ (Fin n → ℂ) X (OqSL ℂ q n).1
        (((Pi.single m 1 : Fin n → ℂ) ⊗ₜ[ℂ] a) ⊗ₜ[ℂ] ψ.lTensor X t) =
      (inclLeft X m).rTensor (OqSL ℂ q n).1 ((LinearMap.mulLeft ℂ a ∘ₗ ψ).lTensor X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y b => simp
  | add t₁ t₂ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add, h₁, h₂]

theorem braidLin_rTensor_mulTensor (X : FDComod ℂ (OqSL ℂ q n).1) (k : Fin n) (a : (OqSL ℂ q n).1)
    (t : X ⊗[ℂ] (OqSL ℂ q n).1) :
    (braidLin hc X).rTensor (OqSL ℂ q n).1 (FDComod.mulTensor ℂ X (Fin n → ℂ) (OqSL ℂ q n).1
        (t ⊗ₜ[ℂ] ((Pi.single k 1 : Fin n → ℂ) ⊗ₜ[ℂ] a))) =
      ∑ i, (inclLeft X i).rTensor (OqSL ℂ q n).1 ((LinearMap.mulRight ℂ a).lTensor X
        ((FDComod.act (OqSL.rCoeff q hc i k) X).rTensor (OqSL ℂ q n).1 t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y b =>
    simp only [FDComod.mulTensor_tmul, LinearMap.rTensor_tmul, braidLin_tmul_single,
      TensorProduct.sum_tmul, LinearMap.lTensor_tmul, LinearMap.mulRight_apply, inclLeft_apply]
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add, TensorProduct.add_tmul, h₁, h₂, Finset.sum_add_distrib]


/-- The braiding with the vector comodule commutes with the coactions. -/
theorem braidLin_comm (X : FDComod ℂ (OqSL ℂ q n).1) :
    (OqSL.vectorComodule q n ⊗ X).coact ∘ₗ braidLin hc X =
      (braidLin hc X).rTensor (OqSL ℂ q n).1 ∘ₗ (X ⊗ OqSL.vectorComodule q n).coact := by
  refine TensorProduct.ext (LinearMap.ext fun x => (Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  change (OqSL.vectorComodule q n ⊗ X).coact (braidLin hc X
      (x ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin n) j))) =
    (braidLin hc X).rTensor (OqSL ℂ q n).1
      ((X ⊗ OqSL.vectorComodule q n).coact (x ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin n) j)))
  rw [Pi.basisFun_apply]
  -- the left-hand side
  have hL : (OqSL.vectorComodule q n ⊗ X).coact (braidLin hc X
      (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ))) =
      ∑ m, (inclLeft X m).rTensor (OqSL ℂ q n).1
        ((∑ i, LinearMap.mulLeft ℂ (OqSL.x m i : (OqSL ℂ q n).1) ∘ₗ
          ((TensorProduct.rid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
            (OqSL.rCoeff q hc i j).lTensor (OqSL ℂ q n).1 ∘ₗ Coalgebra.comul)).lTensor X
          (X.coact x)) := by
    rw [braidLin_tmul_single, map_sum]
    have h1 : ∀ i, (OqSL.vectorComodule q n ⊗ X).coact
        ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] FDComod.act (OqSL.rCoeff q hc i j) X x) =
        ∑ m, (inclLeft X m).rTensor (OqSL ℂ q n).1
          ((LinearMap.mulLeft ℂ (OqSL.x m i : (OqSL ℂ q n).1) ∘ₗ
            ((TensorProduct.rid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
              (OqSL.rCoeff q hc i j).lTensor (OqSL ℂ q n).1 ∘ₗ Coalgebra.comul)).lTensor X
            (X.coact x)) := by
      intro i
      change FDComod.mulTensor ℂ (Fin n → ℂ) X (OqSL ℂ q n).1
        (OqSL.vectorCoact q n (Pi.single i 1) ⊗ₜ[ℂ]
          X.coact (FDComod.act (OqSL.rCoeff q hc i j) X x)) = _
      have h2 := LinearMap.congr_fun (FDComod.coact_comp_act (OqSL.rCoeff q hc i j) X) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h2
      rw [h2, OqSL.vectorCoact_single, TensorProduct.sum_tmul, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mulTensor_single_tmul_lTensor]
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_sum, ← LinearMap.sum_apply]
    congr 2
    exact (map_sum (LinearMap.lTensorHom (R := ℂ) X) _ _).symm
  -- the right-hand side
  have hR : (braidLin hc X).rTensor (OqSL ℂ q n).1
      ((X ⊗ OqSL.vectorComodule q n).coact (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ))) =
      ∑ m, (inclLeft X m).rTensor (OqSL ℂ q n).1
        ((∑ i, LinearMap.mulRight ℂ (OqSL.x i j : (OqSL ℂ q n).1) ∘ₗ
          ((TensorProduct.lid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
            (OqSL.rCoeff q hc m i).rTensor (OqSL ℂ q n).1 ∘ₗ Coalgebra.comul)).lTensor X
          (X.coact x)) := by
    change (braidLin hc X).rTensor (OqSL ℂ q n).1
      (FDComod.mulTensor ℂ X (Fin n → ℂ) (OqSL ℂ q n).1
        (X.coact x ⊗ₜ[ℂ] OqSL.vectorCoact q n (Pi.single j 1))) = _
    rw [OqSL.vectorCoact_single, TensorProduct.tmul_sum, map_sum, map_sum]
    simp only [braidLin_rTensor_mulTensor]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← map_sum]
    congr 1
    have h3 : ∀ i, (LinearMap.mulRight ℂ (OqSL.x i j : (OqSL ℂ q n).1)).lTensor X
        ((FDComod.act (OqSL.rCoeff q hc m i) X).rTensor (OqSL ℂ q n).1 (X.coact x)) =
        (LinearMap.mulRight ℂ (OqSL.x i j : (OqSL ℂ q n).1) ∘ₗ
          ((TensorProduct.lid ℂ (OqSL ℂ q n).1).toLinearMap ∘ₗ
            (OqSL.rCoeff q hc m i).rTensor (OqSL ℂ q n).1 ∘ₗ Coalgebra.comul)).lTensor X
          (X.coact x) := by
      intro i
      have h4 := LinearMap.congr_fun (FDComod.rTensor_act_comp_coact (OqSL.rCoeff q hc m i) X) x
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at h4
      rw [h4]
      simp only [LinearMap.lTensor_comp, LinearMap.comp_apply]
    simp only [h3]
    rw [← LinearMap.sum_apply]
    congr 1
    exact (map_sum (LinearMap.lTensorHom (R := ℂ) X) _ _).symm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 3
  ext a
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, LinearEquiv.coe_coe]
  exact OqSL.rtt_coeff q hc m j a

end Braid

section Iso

variable {q : ℂˣ} {n : ℕ} {c : ℂ} (hc : c ^ n * (q : ℂ) = 1)


include hc in
theorem rWeight_ne_zero (j i : Fin n) : c * (if j = i then (q : ℂ) else 1) ≠ 0 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hn : n ≠ 0 := fun h => (Fin.elim0 (h ▸ i))
    rw [zero_pow hn, zero_mul] at hc
    exact zero_ne_one hc
  refine mul_ne_zero hc0 ?_
  split_ifs
  · exact q.ne_zero
  · exact one_ne_zero

include hc in
theorem prod_rWeight_inv (j : Fin n) :
    (List.ofFn fun i : Fin n => (c * (if j = i then (q : ℂ) else 1))⁻¹).prod = 1 := by
  rw [List.prod_ofFn, Finset.prod_inv_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_ite_eq Finset.univ j,
    if_pos (Finset.mem_univ j), hc, inv_one]

/-- The character of `O_q(SL_n)` inverse to the `j`-th diagonal entry of the vector
representation. -/
noncomputable def rCharInv (j : Fin n) : (OqSL ℂ q n).1 →ₐ[ℂ] ℂ :=
  OqSL.lift (fun i k => if i = k then (c * (if j = i then (q : ℂ) else 1))⁻¹ else 0)
    (rel_diagonal q _ (fun _ _ => mul_comm _ _) (prod_rWeight_inv hc j))

theorem rCharInv_x (j s r : Fin n) :
    rCharInv hc j (OqSL.x s r) = if s = r then (c * (if j = s then (q : ℂ) else 1))⁻¹ else 0 :=
  OqSL.lift_x _ _ s r

/-- The convolution of the inverse character with the character is the counit. -/
theorem rCharInv_conv (j : Fin n) :
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (rCharInv hc j).toLinearMap
        (OqSL.rChar q hc j).toLinearMap ∘ₗ Coalgebra.comul =
      (Coalgebra.counit : (OqSL ℂ q n).1 →ₗ[ℂ] ℂ) := by
  have h1 : LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (rCharInv hc j).toLinearMap
        (OqSL.rChar q hc j).toLinearMap ∘ₗ Coalgebra.comul =
      ((Algebra.TensorProduct.lift (rCharInv hc j) (OqSL.rChar q hc j)
        (fun _ _ => Commute.all _ _)).comp
          (Bialgebra.comulAlgHom ℂ (OqSL ℂ q n).1)).toLinearMap := by
    ext a
    change LinearMap.mul' ℂ ℂ (TensorProduct.map (rCharInv hc j).toLinearMap
      (OqSL.rChar q hc j).toLinearMap (Coalgebra.comul a)) =
      Algebra.TensorProduct.lift (rCharInv hc j) (OqSL.rChar q hc j)
        (fun _ _ => Commute.all _ _) (Coalgebra.comul a)
    generalize (Coalgebra.comul a : (OqSL ℂ q n).1 ⊗[ℂ] (OqSL ℂ q n).1) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a₁ a₂ => simp
    | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have h2 : (Algebra.TensorProduct.lift (rCharInv hc j) (OqSL.rChar q hc j)
      (fun _ _ => Commute.all _ _)).comp (Bialgebra.comulAlgHom ℂ (OqSL ℂ q n).1) =
      Bialgebra.counitAlgHom ℂ (OqSL ℂ q n).1 := by
    apply OqSL.hom_ext
    intro i k
    rw [AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, OqSL.coalgebra_comul_x, map_sum,
      Bialgebra.counitAlgHom_apply, OqSL.coalgebra_counit_x]
    simp only [Algebra.TensorProduct.lift_tmul, rCharInv_x, OqSL.rChar_x]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
      by_cases hik : i = k
      · rw [if_pos hik, if_pos hik, inv_mul_cancel₀ (rWeight_ne_zero hc j i)]
      · rw [if_neg hik, if_neg hik, mul_zero]
    · intro s _ hs
      rw [if_neg hs.symm, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [h1, h2]
  rfl

/-- The diagonal matrix coefficients of the vector representation act injectively on every
comodule. -/
theorem act_rCoeff_diag_injective (X : FDComod ℂ (OqSL ℂ q n).1) (j : Fin n) :
    Function.Injective (FDComod.act (OqSL.rCoeff q hc j j) X) := by
  have h := FDComod.act_comp_act (rCharInv hc j).toLinearMap (OqSL.rChar q hc j).toLinearMap X
  rw [rCharInv_conv, FDComod.act_counit, OqSL.rChar_toLinearMap] at h
  intro x y hxy
  have hx := LinearMap.congr_fun h x
  have hy := LinearMap.congr_fun h y
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hx hy
  rw [← hx, ← hy, hxy]


/-- The `l`-th coefficient `v ⊗ x ↦ v l • x` of a tensor in `ℂⁿ ⊗ X`. -/
noncomputable def coeffLeft (X : Type*) [AddCommGroup X] [Module ℂ X] (l : Fin n) :
    (Fin n → ℂ) ⊗[ℂ] X →ₗ[ℂ] X :=
  (TensorProduct.lid ℂ X).toLinearMap ∘ₗ (LinearMap.proj l).rTensor X

@[simp]
theorem coeffLeft_tmul {X : Type*} [AddCommGroup X] [Module ℂ X] (l : Fin n) (v : Fin n → ℂ)
    (x : X) : coeffLeft X l (v ⊗ₜ[ℂ] x) = v l • x := by
  simp [coeffLeft]

theorem coeffLeft_braidLin (X : FDComod ℂ (OqSL ℂ q n).1) (i : Fin n)
    (t : X ⊗[ℂ] (Fin n → ℂ)) :
    coeffLeft X i (braidLin hc X t) =
      ∑ j, FDComod.act (OqSL.rCoeff q hc i j) X (coeffRight X j t) := by
  simp only [braidLin, LinearMap.sum_apply, LinearMap.comp_apply, inclLeft_apply, map_sum,
    coeffLeft_tmul, Pi.single_apply, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro l _ hl
    simp [hl.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The braiding with the vector comodule is injective: it is triangular with injective
diagonal blocks. -/
theorem braidLin_injective (X : FDComod ℂ (OqSL ℂ q n).1) : Function.Injective (braidLin hc X) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro t ht
  have key : ∀ i, ∑ j, FDComod.act (OqSL.rCoeff q hc i j) X (coeffRight X j t) = 0 := by
    intro i
    rw [← coeffLeft_braidLin, ht, map_zero]
  have hx : ∀ m : ℕ, ∀ i : Fin n, (i : ℕ) = m → coeffRight X i t = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have h1 := key i
      rw [Finset.sum_eq_single i] at h1
      · exact act_rCoeff_diag_injective hc X i (h1.trans (map_zero _).symm)
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with h | h
        · rw [ih j (hi ▸ h) j rfl, map_zero]
        · have h0 : OqSL.rCoeff q hc i j = 0 :=
            LinearMap.ext fun a => OqSL.rRep_apply_of_lt q hc a h
          rw [h0, FDComod.act_zero, LinearMap.zero_apply]
      · intro h
        exact absurd (Finset.mem_univ _) h
  rw [← sum_coeffRight_tmul t]
  apply Finset.sum_eq_zero
  intro l _
  rw [hx l l rfl, TensorProduct.zero_tmul]

/-- The braiding with the vector comodule, as a linear equivalence. -/
noncomputable def braidEquiv (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗[ℂ] (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) ⊗[ℂ] X :=
  LinearEquiv.ofInjectiveOfFinrankEq (braidLin hc X) (braidLin_injective hc X)
    (by rw [Module.finrank_tensorProduct, Module.finrank_tensorProduct, mul_comm])

@[simp]
theorem braidEquiv_toLinearMap (X : FDComod ℂ (OqSL ℂ q n).1) :
    (braidEquiv hc X).toLinearMap = braidLin hc X := by
  ext t
  rfl

/-- The braiding of a comodule with the vector comodule, an isomorphism of comodules
`X ⊗ V ≅ V ⊗ X`. -/
noncomputable def braidIso (X : FDComod ℂ (OqSL ℂ q n).1) :
    X ⊗ OqSL.vectorComodule q n ≅ OqSL.vectorComodule q n ⊗ X :=
  FDComod.isoOfLinearEquiv (braidEquiv hc X) (by
    rw [braidEquiv_toLinearMap]
    exact braidLin_comm hc X)

theorem toLinearMap_braidIso_hom (X : FDComod ℂ (OqSL ℂ q n).1) :
    FDComod.Hom.toLinearMap (braidIso hc X).hom = braidLin hc X :=
  braidEquiv_toLinearMap hc X

/-- The braiding with the vector comodule is natural. -/
theorem braidIso_naturality {X Y : FDComod ℂ (OqSL ℂ q n).1} (f : X ⟶ Y) :
    f ▷ OqSL.vectorComodule q n ≫ (braidIso hc Y).hom =
      (braidIso hc X).hom ≫ OqSL.vectorComodule q n ◁ f := by
  apply FDComod.hom_ext
  rw [FDComod.toLinearMap_comp, FDComod.toLinearMap_comp, toLinearMap_braidIso_hom,
    toLinearMap_braidIso_hom]
  refine TensorProduct.ext (LinearMap.ext fun x => (Pi.basisFun ℂ (Fin n)).ext fun j => ?_)
  change braidLin hc Y (FDComod.Hom.toLinearMap (f ▷ OqSL.vectorComodule q n)
      (x ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin n) j))) =
    FDComod.Hom.toLinearMap (OqSL.vectorComodule q n ◁ f)
      (braidLin hc X (x ⊗ₜ[ℂ] (Pi.basisFun ℂ (Fin n) j)))
  rw [Pi.basisFun_apply, braidLin_tmul_single, map_sum]
  have e1 : FDComod.Hom.toLinearMap (f ▷ OqSL.vectorComodule q n)
      (x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ)) =
      FDComod.Hom.toLinearMap f x ⊗ₜ[ℂ] (Pi.single j 1 : Fin n → ℂ) := rfl
  rw [e1, braidLin_tmul_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e2 : FDComod.Hom.toLinearMap (OqSL.vectorComodule q n ◁ f)
      ((Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ] FDComod.act (OqSL.rCoeff q hc i j) X x) =
      (Pi.single i 1 : Fin n → ℂ) ⊗ₜ[ℂ]
        FDComod.Hom.toLinearMap f (FDComod.act (OqSL.rCoeff q hc i j) X x) := rfl
  rw [e2]
  congr 1
  exact (LinearMap.congr_fun (FDComod.act_comm (OqSL.rCoeff q hc i j) f) x).symm

end Iso

section Trace

variable {q : ℂˣ} {n : ℕ}

/-- The quantum trace vanishes on a comodule whose underlying space is zero. -/
theorem quantumTrace_eq_zero_of_subsingleton (X : FDComod ℂ (OqSL ℂ q n).1) [Subsingleton X]
    (f : X ⟶ X) : quantumTraceB X f = 0 := by
  have h : pivotMap X ∘ₗ FDComod.Hom.toLinearMap f = 0 :=
    LinearMap.ext fun x => Subsingleton.elim _ _
  rw [quantumTrace_apply, h, map_zero]

/-- A morphism `f` of tilting comodules is negligible exactly when the quantum trace of
`f ≫ g` vanishes for every morphism `g` in the opposite direction. -/
theorem mem_negligibleIdeal_iff_forall_comp {X Y : (tilting q n).FullSubcategory} (f : X ⟶ Y) :
    f ∈ (negligibleIdeal q n).hom X Y ↔ ∀ g : Y ⟶ X, tiltingTrace X (f ≫ g) = 0 := by
  constructor
  · exact fun hf g => tiltingTrace_comp_eq_zero_of_mem hf g
  · intro hf W Z g
    have h1 : ∀ g' : Y.obj ⟶ X.obj, quantumTraceB X.obj (f.hom ≫ g') = 0 :=
      fun g' => hf (ObjectProperty.homMk g')
    exact (hasRightPartialTrace Z.obj).trace_eq_zero
      ((hasLeftPartialTrace W.obj).trace_eq_zero h1) g.hom


/-! ### Endomorphisms of the vector comodule -/

/-- The trace of an endomorphism of `ℂᵐ` is the sum of its diagonal entries. -/
theorem trace_pi {m : ℕ} (T : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ)) :
    LinearMap.trace ℂ (Fin m → ℂ) T = ∑ i, T (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin m)), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply]
  simp

/-- The matrix coefficient `φ_ij` of the vector representation with `j < i` acts on the vector
comodule as `c (q - q⁻¹)` times the matrix unit sending `e_i` to `e_j`. -/
theorem act_rCoeff_vectorComodule_apply {c : ℂ} (hc : c ^ n * (q : ℂ) = 1) {i j : Fin n}
    (hji : j < i) (v : Fin n → ℂ) :
    FDComod.act (OqSL.rCoeff q hc i j) (OqSL.vectorComodule q n) v =
      (c * ((q : ℂ) - (↑q⁻¹ : ℂ)) * v i) • (Pi.single j 1 : Fin n → ℂ) := by
  have h : FDComod.act (OqSL.rCoeff q hc i j) (OqSL.vectorComodule q n) =
      ((c * ((q : ℂ) - (↑q⁻¹ : ℂ))) • (LinearMap.proj i : (Fin n → ℂ) →ₗ[ℂ] ℂ)).smulRight
        (Pi.single j 1 : Fin n → ℂ) := by
    refine (Pi.basisFun ℂ (Fin n)).ext fun l => ?_
    rw [Pi.basisFun_apply]
    change TensorProduct.rid ℂ (Fin n → ℂ) ((OqSL.rCoeff q hc i j).lTensor (Fin n → ℂ)
      (OqSL.vectorCoact q n (Pi.single l 1))) = _
    rw [OqSL.vectorCoact_single, map_sum, map_sum]
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, OqSL.rCoeff_apply, OqSL.rRep_x,
      LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have e1 : ¬ (j = l ∧ i = j) := fun hh => hji.ne hh.2.symm
      rw [rMat_apply, if_neg e1, zero_add]
      by_cases hl : l = i
      · subst hl
        rw [if_pos ⟨⟨rfl, rfl⟩, hji⟩, Pi.single_eq_same, mul_one]
      · have e2 : ¬ ((j = j ∧ i = l) ∧ j < l) := fun hh => hl hh.1.2.symm
        rw [if_neg e2, Pi.single_eq_of_ne (Ne.symm hl), mul_zero]
    · intro m _ hm
      have e1 : ¬ (m = l ∧ i = j) := fun hh => hji.ne hh.2.symm
      have e2 : ¬ ((m = j ∧ i = l) ∧ j < l) := fun hh => hm hh.1.1
      rw [rMat_apply, if_neg e1, if_neg e2, add_zero, zero_smul]
    · intro hj
      exact absurd (Finset.mem_univ _) hj
  rw [h]
  rfl

/-- The diagonal entries of an endomorphism of the vector comodule are equal when
`q ^ 2 ≠ 1`. -/
theorem toLinearMap_single_diag_eq (hq : (q : ℂ) ^ 2 ≠ 1)
    (h : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n) (i j : Fin n) :
    FDComod.Hom.toLinearMap h (Pi.single i 1) i = FDComod.Hom.toLinearMap h (Pi.single j 1) j := by
  have key : ∀ i j : Fin n, j < i → FDComod.Hom.toLinearMap h (Pi.single i 1) i =
      FDComod.Hom.toLinearMap h (Pi.single j 1) j := by
    intro i j hji
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => (Fin.elim0 (h0 ▸ i))
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((q : ℂ)⁻¹) hn
    have hc' : c ^ n * (q : ℂ) = 1 := by rw [hc, inv_mul_cancel₀ q.ne_zero]
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne', zero_mul] at hc'
      exact zero_ne_one hc'
    have hq' : (q : ℂ) - (↑q⁻¹ : ℂ) ≠ 0 := by
      intro h0
      apply hq
      have h1 : (q : ℂ) = (↑q⁻¹ : ℂ) := sub_eq_zero.1 h0
      calc (q : ℂ) ^ 2 = (q : ℂ) * (↑q⁻¹ : ℂ) := by rw [sq, ← h1]
        _ = 1 := by simp
    have hk := LinearMap.congr_fun (FDComod.act_comm (OqSL.rCoeff q hc' i j) h) (Pi.single i 1)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, act_rCoeff_vectorComodule_apply hc' hji,
      act_rCoeff_vectorComodule_apply hc' hji, Pi.single_eq_same, mul_one, map_smul] at hk
    have hk' := congrFun hk j
    rw [Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one] at hk'
    exact (mul_left_cancel₀ (mul_ne_zero hc0 hq') hk').symm
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact (key j i hij).symm
  · rfl
  · exact key i j hij

/-- If the quantum dimension `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule vanishes, then so
does the quantum trace of each of its endomorphisms. -/
theorem quantumTrace_vectorComodule_eq_zero (hsum : ∑ i, pivotWeight q n i = 0)
    (h : OqSL.vectorComodule q n ⟶ OqSL.vectorComodule q n) :
    quantumTraceB (OqSL.vectorComodule q n) h = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact quantumTrace_eq_zero_of_subsingleton _ h
  · have hq : (q : ℂ) ^ 2 ≠ 1 := by
      intro hq2
      have hw : ∀ i : Fin n, pivotWeight q n i = (q : ℂ) ^ (n - 1) := by
        intro i
        unfold pivotWeight
        rw [div_eq_iff (pow_ne_zero _ q.ne_zero)]
        have e : (q : ℂ) ^ (n - 1) * (q : ℂ) ^ (i : ℕ) =
            (q : ℂ) ^ (n - 1 - (i : ℕ)) * ((q : ℂ) ^ 2) ^ (i : ℕ) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          congr 1
          have := i.isLt
          omega
        rw [e, hq2, one_pow, mul_one]
      rw [Finset.sum_congr rfl fun i _ => hw i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hsum
      rcases mul_eq_zero.1 hsum with h1 | h1
      · exact hn.ne' (Nat.cast_eq_zero.1 h1)
      · exact pow_ne_zero _ q.ne_zero h1
    rw [quantumTrace_apply, trace_pi]
    have hd : ∀ i : Fin n, (pivotMap (OqSL.vectorComodule q n) ∘ₗ FDComod.Hom.toLinearMap h)
        (Pi.single i 1) i =
        pivotWeight q n i * FDComod.Hom.toLinearMap h (Pi.single ⟨0, hn⟩ 1) ⟨0, hn⟩ := by
      intro i
      rw [LinearMap.comp_apply, pivotMap_vectorComodule_apply,
        toLinearMap_single_diag_eq hq h i ⟨0, hn⟩]
    rw [Finset.sum_congr rfl fun i _ => hd i, ← Finset.sum_mul, hsum, zero_mul]

/-- The quantum dimension `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule, multiplied by
`q ^ (n - 1)`, is the geometric sum `∑ j < n, (q ^ 2) ^ j`. -/
theorem sum_pivotWeight_mul_pow (q : ℂˣ) (n : ℕ) :
    (∑ i, pivotWeight q n i) * (q : ℂ) ^ (n - 1) = ∑ j ∈ Finset.range n, ((q : ℂ) ^ 2) ^ j := by
  have hq : (q : ℂ) ≠ 0 := q.ne_zero
  rw [Finset.sum_mul, ← Finset.sum_range_reflect,
    ← Fin.sum_univ_eq_sum_range (fun j => ((q : ℂ) ^ 2) ^ (n - 1 - j)) n]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pivotWeight
  have hi : (i : ℕ) + (n - 1 - (i : ℕ)) = n - 1 := by
    have := i.isLt
    omega
  rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hq), ← hi, ← pow_mul, pow_add]
  have h2 : (n - 1 - (i : ℕ)) = (i : ℕ) + (n - 1 - (i : ℕ)) - (i : ℕ) := by omega
  rw [← h2]
  ring

/-- The quantum dimension `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule of `O_q(SL_n)`, with
`n > 0`, vanishes exactly when `q ^ 2 ≠ 1` and `q ^ (2 n) = 1`. -/
theorem sum_pivotWeight_eq_zero_iff (q : ℂˣ) (hn : 0 < n) :
    ∑ i, pivotWeight q n i = 0 ↔ (q : ℂ) ^ 2 ≠ 1 ∧ ((q : ℂ) ^ 2) ^ n = 1 := by
  have hq : (q : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ q.ne_zero
  have h := sum_pivotWeight_mul_pow q n
  rw [← mul_eq_zero_iff_right hq, h]
  by_cases h1 : (q : ℂ) ^ 2 = 1
  · simp [h1, hn.ne']
  · rw [geom_sum_eq h1, div_eq_zero_iff, sub_eq_zero, sub_eq_zero]
    simp [h1]

/-- The vector object of the Verlinde category is a zero object exactly when its quantum
dimension `∑ i, q ^ (n - 1 - 2 i)` vanishes. -/
theorem Ver.isZero_vector_iff :
    Limits.IsZero ((negligibleIdeal q n).quotientFunctor.obj
      ⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩) ↔
      ∑ i, pivotWeight q n i = 0 := by
  constructor
  · intro hz
    by_contra hne
    exact Ver.not_isZero_of_tiltingTrace_ne_zero (by rwa [tiltingTrace_id_vector]) hz
  · intro hsum
    have hmem : 𝟙 (⟨OqSL.vectorComodule q n, tilting_vectorComodule q n⟩ :
        (tilting q n).FullSubcategory) ∈ (negligibleIdeal q n).hom _ _ := by
      rw [mem_negligibleIdeal_iff_forall_comp]
      intro g
      exact quantumTrace_vectorComodule_eq_zero hsum _
    rw [Limits.IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id]
    exact (Ver.quotientFunctor_map_eq_zero_iff _).2 hmem

end Trace

end VerlindeSL
