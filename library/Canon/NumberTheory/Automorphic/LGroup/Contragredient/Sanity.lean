import Canon.NumberTheory.Automorphic.LGroup.Contragredient
import Canon.AlgebraicGeometry.Group.Reductive.Pinning.GL2

noncomputable section

open HopfAlgebra HopfAlgebra.SplitReductiveGroup TensorProduct ReductivePinningSanity.GL2

namespace DualityInvolutionSanity

variable {k : Type} [CommRing k]

/-- `det⁻¹ · det = 1`. -/
lemma dinv_mul_det : (dinv : GL2 k) * (x 0 0 * x 1 1 - x 0 1 * x 1 0) = 1 := by
  rw [mul_comm]; exact det_mul_dinv

/-- `ε(det⁻¹) = 1`. -/
lemma counit_dinv : Bialgebra.counitAlgHom k (GL2 k) dinv = 1 := by
  have h := congrArg (Bialgebra.counitAlgHom k (GL2 k)) (det_mul_dinv (k := k))
  simp only [map_mul, map_sub, map_one, counit_x] at h
  simpa only [Bialgebra.counitAlgHom_apply, ↓reduceIte, mul_one, Fin.isValue, zero_ne_one,
    one_ne_zero, mul_zero, sub_zero, one_mul] using h

/-- `Δ det = det ⊗ det`. -/
lemma comul_det : Bialgebra.comulAlgHom k (GL2 k) (x 0 0 * x 1 1 - x 0 1 * x 1 0) =
    iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) := by
  simp only [map_mul, map_sub, comul_x, Fin.sum_univ_two, tmul_eq]
  ring

/-- `Δ det⁻¹ = det⁻¹ ⊗ det⁻¹`. -/
lemma comul_dinv : Bialgebra.comulAlgHom k (GL2 k) dinv = iL k dinv * iR k dinv := by
  have h := congrArg (Bialgebra.comulAlgHom k (GL2 k)) (det_mul_dinv (k := k))
  have hL := congrArg (iL k) (det_mul_dinv (k := k))
  have hR := congrArg (iR k) (det_mul_dinv (k := k))
  rw [map_mul, comul_det, map_one] at h
  rw [map_mul, map_one] at hL hR
  calc Bialgebra.comulAlgHom k (GL2 k) dinv
      = Bialgebra.comulAlgHom k (GL2 k) dinv * ((iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) *
          iL k dinv) * (iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k dinv)) := by
        rw [hL, hR, mul_one, mul_one]
    _ = (iL k (x 0 0 * x 1 1 - x 0 1 * x 1 0) * iR k (x 0 0 * x 1 1 - x 0 1 * x 1 0) *
          Bialgebra.comulAlgHom k (GL2 k) dinv) * (iL k dinv * iR k dinv) := by ring
    _ = iL k dinv * iR k dinv := by rw [h, one_mul]

/-- `u_α^*(det⁻¹) = 1`. -/
lemma rootHom_true_dinv : rootHomGL2 k true (dinv : GL2 k) = 1 := by
  have hd := congrArg (rootHomGL2 k true) (det_mul_dinv (k := k))
  simpa only [map_mul, map_sub, map_one, rootHomGL2_true_x, Fin.isValue, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero,
    sub_zero, one_mul] using hd

/-- The comorphism of `g ↦ w (gᵀ)⁻¹ w⁻¹ = det(g)⁻¹ [[g₀₀, -g₀₁], [-g₁₀, g₁₁]]`. -/
def dAlg : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 0 0 * dinv, -(x 0 1 * dinv)], ![-(x 1 0 * dinv), x 1 1 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

/-- `dAlg` on the coordinates. -/
lemma dAlg_x (i j : Fin 2) : dAlg (x i j : GL2 k) =
    ![![x 0 0 * dinv, -(x 0 1 * dinv)], ![-(x 1 0 * dinv), x 1 1 * dinv]] i j :=
  liftGL2_x _ _ i j

/-- `dAlg det = det⁻¹`. -/
lemma dAlg_det : dAlg (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 k) = dinv := by
  simp only [map_sub, map_mul, dAlg_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `dAlg det⁻¹ = det`. -/
lemma dAlg_dinv : dAlg (dinv : GL2 k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h := congrArg dAlg (det_mul_dinv (k := k))
  rw [map_mul, dAlg_det, map_one] at h
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h -
    dAlg (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `dAlg` is an involution. -/
lemma dAlg_dAlg : (dAlg (k := k)).comp dAlg = AlgHom.id k _ :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        dAlg_x, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, map_neg, dAlg_dinv, AlgHom.coe_id, id_eq] <;>
      linear_combination (x _ _) * det_mul_dinv (k := k)

/-- `dAlg` commutes with the comultiplication on the coordinates. -/
lemma comul_dAlg (i j : Fin 2) : Algebra.TensorProduct.map dAlg dAlg
    (Bialgebra.comulAlgHom k (GL2 k) (x i j)) = Bialgebra.comulAlgHom k _ (dAlg (x i j)) := by
  rw [comul_x, dAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, dAlg_x] <;>
    simp only [map_mul, map_neg, comul_x, comul_dinv, Fin.sum_univ_two, tmul_eq,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, map_neg] <;>
    ring

/-- Prasad's duality involution of `GL₂`, as a bialgebra automorphism of `k[GL₂]`. -/
def dualityGL2 : GL2 k ≃ₐc[k] GL2 k :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom dAlg dAlg dAlg_dAlg dAlg_dAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom k (GL2 k) (dAlg (x i j)) =
        Bialgebra.counitAlgHom k (GL2 k) (x i j)
      fin_cases i <;> fin_cases j <;>
        simp only [dAlg_x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_neg, counit_x,
          counit_dinv] <;>
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one, neg_zero])
    (algHom_ext fun i j => comul_dAlg i j)

/-- The comorphism of `g ↦ det(g)⁻¹ g`. -/
def cAlg : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 0 0 * dinv, x 0 1 * dinv], ![x 1 0 * dinv, x 1 1 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

/-- `cAlg` on the coordinates. -/
lemma cAlg_x (i j : Fin 2) : cAlg (x i j : GL2 k) =
    ![![x 0 0 * dinv, x 0 1 * dinv], ![x 1 0 * dinv, x 1 1 * dinv]] i j :=
  liftGL2_x _ _ i j

/-- `cAlg det = det⁻¹`. -/
lemma cAlg_det : cAlg (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 k) = dinv := by
  simp only [map_sub, map_mul, cAlg_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `cAlg det⁻¹ = det`. -/
lemma cAlg_dinv : cAlg (dinv : GL2 k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h := congrArg cAlg (det_mul_dinv (k := k))
  rw [map_mul, cAlg_det, map_one] at h
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h -
    cAlg (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `cAlg` is an involution. -/
lemma cAlg_cAlg : (cAlg (k := k)).comp cAlg = AlgHom.id k _ :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        cAlg_x, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_mul, cAlg_dinv, AlgHom.coe_id, id_eq] <;>
      linear_combination (x _ _) * det_mul_dinv (k := k)

/-- `cAlg` commutes with the comultiplication on the coordinates. -/
lemma comul_cAlg (i j : Fin 2) : Algebra.TensorProduct.map cAlg cAlg
    (Bialgebra.comulAlgHom k (GL2 k) (x i j)) = Bialgebra.comulAlgHom k _ (cAlg (x i j)) := by
  rw [comul_x, cAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, cAlg_x] <;>
    simp only [map_mul, comul_x, comul_dinv, Fin.sum_univ_two, tmul_eq] <;>
    ring

/-- The pinned Chevalley involution of `GL₂`, as a bialgebra automorphism of `k[GL₂]`. -/
def pinnedChevalleyGL2 : GL2 k ≃ₐc[k] GL2 k :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom cAlg cAlg cAlg_cAlg cAlg_cAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom k (GL2 k) (cAlg (x i j)) =
        Bialgebra.counitAlgHom k (GL2 k) (x i j)
      fin_cases i <;> fin_cases j <;>
        simp only [cAlg_x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, counit_x, counit_dinv] <;>
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one])
    (algHom_ext fun i j => comul_cAlg i j)

/-- In characteristic `2` the pinned Chevalley involution is Prasad's: `cAlg = dAlg`. -/
lemma cAlg_eq_dAlg (h2 : (2 : k) = 0) : cAlg (k := k) = dAlg := by
  have h2' : (2 : GL2 k) = 0 := by
    rw [← map_ofNat (algebraMap k (GL2 k)) 2, h2, map_zero]
  refine algHom_ext fun i j => ?_
  rw [cAlg_x, dAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  · linear_combination (x 0 1 * dinv : GL2 k) * h2'
  · linear_combination (x 1 0 * dinv : GL2 k) * h2'

/-- The comorphism of `g ↦ det(g)⁻¹ [[g₁₁, g₁₀], [g₀₁, g₀₀]]`. -/
def chevAlg : GL2 k →ₐ[k] GL2 k :=
  liftGL2 ![![x 1 1 * dinv, x 1 0 * dinv], ![x 0 1 * dinv, x 0 0 * dinv]]
    (IsUnit.of_mul_eq_one (x 0 0 * x 1 1 - x 0 1 * x 1 0) (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ((x 0 0 * x 1 1 - x 0 1 * x 1 0) * dinv + 1) * det_mul_dinv (k := k)))

/-- `chevAlg` on the coordinates. -/
lemma chevAlg_x (i j : Fin 2) : chevAlg (x i j : GL2 k) =
    ![![x 1 1 * dinv, x 1 0 * dinv], ![x 0 1 * dinv, x 0 0 * dinv]] i j := liftGL2_x _ _ i j

/-- `chevAlg det = det⁻¹`. -/
lemma chevAlg_det : chevAlg (x 0 0 * x 1 1 - x 0 1 * x 1 0 : GL2 k) = dinv := by
  simp only [map_sub, map_mul, chevAlg_x, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `chevAlg det⁻¹ = det`. -/
lemma chevAlg_dinv : chevAlg (dinv : GL2 k) = x 0 0 * x 1 1 - x 0 1 * x 1 0 := by
  have h := congrArg chevAlg (det_mul_dinv (k := k))
  rw [map_mul, chevAlg_det, map_one] at h
  linear_combination (x 0 0 * x 1 1 - x 0 1 * x 1 0) * h -
    chevAlg (dinv : GL2 k) * det_mul_dinv (k := k)

/-- `chevAlg` is an involution. -/
lemma chevAlg_chevAlg : (chevAlg (k := k)).comp chevAlg = AlgHom.id k _ :=
  algHom_ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, AlgHom.coe_comp, Function.comp_apply,
        chevAlg_x, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, chevAlg_dinv, AlgHom.coe_id,
        id_eq] <;>
      linear_combination (x _ _) * det_mul_dinv (k := k)

/-- `chevAlg` commutes with the comultiplication on the coordinates. -/
lemma comul_chevAlg (i j : Fin 2) : Algebra.TensorProduct.map chevAlg chevAlg
    (Bialgebra.comulAlgHom k (GL2 k) (x i j)) = Bialgebra.comulAlgHom k _ (chevAlg (x i j)) := by
  rw [comul_x, chevAlg_x]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.sum_univ_two, map_add, Algebra.TensorProduct.map_tmul, chevAlg_x] <;>
    simp only [map_mul, comul_x, comul_dinv, Fin.sum_univ_two, tmul_eq] <;>
    ring

/-- The classical Chevalley involution of `GL₂`, as a bialgebra automorphism of `k[GL₂]`. -/
def chevGL2 : GL2 k ≃ₐc[k] GL2 k :=
  BialgEquiv.ofAlgEquiv (AlgEquiv.ofAlgHom chevAlg chevAlg chevAlg_chevAlg chevAlg_chevAlg)
    (algHom_ext fun i j => by
      show Bialgebra.counitAlgHom k (GL2 k) (chevAlg (x i j)) =
        Bialgebra.counitAlgHom k (GL2 k) (x i j)
      fin_cases i <;> fin_cases j <;>
        simp only [chevAlg_x, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, counit_x, counit_dinv] <;>
        simp only [Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte, mul_one])
    (algHom_ext fun i j => comul_chevAlg i j)

/-- The simple reflection `s`, as an element of `Aut(gl2Datum)`. -/
abbrev sGL2 : gl2Datum.Aut := RootPairing.Equiv.reflection gl2Datum true

/-- `s • χ = χ - χ(1, -1) (e₁ - e₂)`. -/
lemma sGL2_smul (χ : XG) : sGL2 • χ = χ - χ (1, -1) • αGL := rfl

/-- `s` swaps `e₁` and `e₂`. -/
lemma sGL2_smul_e₁ : sGL2 • (e₁ : XG) = e₂ := by
  rw [sGL2_smul]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  ring

/-- `s` swaps `e₂` and `e₁`. -/
lemma sGL2_smul_e₂ : sGL2 • (e₂ : XG) = e₁ := by
  rw [sGL2_smul]
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  ring

/-- The torus acts through `-s`: `diag(a, b) ↦ diag(b⁻¹, a⁻¹)`, for `dAlg`. -/
lemma torus_comp_dAlg : (torusAlgHom k).comp dAlg =
    (AddMonoidAlgebra.mapDomainBialgHom k (-DistribSMul.toAddMonoidHom XG sGL2) :
      AddMonoidAlgebra k XG →ₐ[k] AddMonoidAlgebra k XG).comp (torusAlgHom k) :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, dAlg_x, torusAlgHom_x]
    have h1 : (-DistribSMul.toAddMonoidHom XG sGL2) e₁ = -e₂ :=
      congrArg Neg.neg sGL2_smul_e₁
    have h2 : (-DistribSMul.toAddMonoidHom XG sGL2) e₂ = -e₁ :=
      congrArg Neg.neg sGL2_smul_e₂
    fin_cases i <;> fin_cases j <;>
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        map_mul, map_neg, torusAlgHom_x, torus_dinv, neg_add_rev,
        AddMonoidAlgebra.single_mul_single, add_neg_cancel_left, add_neg_cancel_comm_assoc,
        mul_one, zero_mul, neg_zero, map_zero, BialgHom.coe_toAlgHom,
        AddMonoidAlgebra.mapDomainBialgHom_single, h1, h2]
  where
  /-- `det⁻¹` restricts to the character `-(e₁ + e₂)` on the torus. -/
  torus_dinv : torusAlgHom k (dinv : GL2 k) = AddMonoidAlgebra.single (-(e₁ + e₂)) 1 := by
    have h := congrArg (torusAlgHom k) (det_mul_dinv (k := k))
    simp only [map_mul, map_sub, map_one, torusAlgHom_x, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero] at h
    have h2 : (AddMonoidAlgebra.single e₁ 1 * AddMonoidAlgebra.single e₂ 1 :
        AddMonoidAlgebra k XG) * AddMonoidAlgebra.single (-(e₁ + e₂)) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, one_mul,
        one_mul, add_neg_cancel, AddMonoidAlgebra.one_def]
    linear_combination (AddMonoidAlgebra.single (-(e₁ + e₂)) 1 : AddMonoidAlgebra k XG) * h -
      torusAlgHom k (dinv : GL2 k) * h2

/-- `dAlg` negates the pinned root homomorphism: `θ(u_α(y)) = u_α(-y)`. -/
lemma rootHom_comp_dAlg :
    (rootHomGL2 k true).comp dAlg = (Pinning.gaNeg k).comp (rootHomGL2 k true) :=
  algHom_ext fun i j => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, dAlg_x]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, map_neg, rootHomGL2_true_x,
        rootHom_true_dinv, mul_one, neg_zero, map_one, map_zero,
        Pinning.gaNeg_X]

/-- `true` is the simple index of the pinning of `GL₂`. -/
lemma mem_support_true [IsDomain k] : true ∈ (gl2Pinning (k := k)).base.support :=
  Finset.mem_singleton_self true

/-- Every simple index of the pinning of `GL₂` is `true`. -/
lemma eq_true_of_mem_support [IsDomain k] {i : Bool}
    (hi : i ∈ (gl2Pinning (k := k)).base.support) : i = true :=
  Finset.mem_singleton.mp hi

section
variable [IsDomain k]

/-- Test (the source's `SL_n` formula, on `GL₂`): `g ↦ w (gᵀ)⁻¹ w⁻¹`, `w = [[0, 1], [1, 0]]`,
is a duality involution of `GL₂` with its standard pinning, with Weyl element `s = w₀`. -/
theorem isDualityInvolution_gl2 : (gl2Pinning (k := k)).IsDualityInvolution dualityGL2 where
  exists_weyl_torus_comp := ⟨sGL2, RootPairing.reflection_mem_weylGroup gl2Datum true,
    torus_comp_dAlg⟩
  negates_pinning := by
    rintro ⟨i, hi⟩
    obtain rfl := eq_true_of_mem_support hi
    exact ⟨⟨true, hi⟩, rootHom_comp_dAlg⟩

/-- Non-instance: the pinned Chevalley involution `g ↦ det(g)⁻¹ g` (same torus action, but it
preserves the pinning) is not a duality involution when `2 ≠ 0` in `k`. -/
theorem not_isDualityInvolution_pinnedChevalley_gl2 (h2 : (2 : k) ≠ 0) :
    ¬ (gl2Pinning (k := k)).IsDualityInvolution pinnedChevalleyGL2 := by
  intro h
  obtain ⟨⟨j, hj⟩, hj'⟩ := h.negates_pinning ⟨true, mem_support_true⟩
  obtain rfl := eq_true_of_mem_support hj
  have h1 := congrArg (fun f => f (x 0 1)) hj'
  change rootHomGL2 k true (cAlg (x 0 1)) = Pinning.gaNeg k (rootHomGL2 k true (x 0 1)) at h1
  simp only [cAlg_x, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_mul, rootHomGL2_true_x, rootHom_true_dinv, mul_one,
    Pinning.gaNeg_X] at h1
  have h3 := congrArg (fun p : Polynomial k => p.coeff 1) h1
  simp only [Polynomial.coeff_X_one, Polynomial.coeff_neg] at h3
  exact h2 (by linear_combination h3)

/-- Non-instance: the classical Chevalley involution `g ↦ d (gᵀ)⁻¹ d⁻¹` (which inverts `T` and
carries `U_α` onto `U_{-α}`) is not a duality involution of the pinned `GL₂`. -/
theorem not_isDualityInvolution_chevalley_gl2 :
    ¬ (gl2Pinning (k := k)).IsDualityInvolution chevGL2 := by
  intro h
  obtain ⟨⟨j, hj⟩, hj'⟩ := h.negates_pinning ⟨true, mem_support_true⟩
  obtain rfl := eq_true_of_mem_support hj
  have h1 := congrArg (fun f => f (x 1 0)) hj'
  change rootHomGL2 k true (chevAlg (x 1 0)) = Pinning.gaNeg k (rootHomGL2 k true (x 1 0)) at h1
  simp only [chevAlg_x, Fin.isValue, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, map_mul, rootHomGL2_true_x, rootHom_true_dinv,
    mul_one, map_zero] at h1
  exact Polynomial.X_ne_zero h1

/-- Degenerate case (characteristic `2`): when `2 = 0` in `k`, `x ↦ -x` is the identity of
`𝔾_a`, so the pinned Chevalley involution `g ↦ det(g)⁻¹ g` is a duality involution (`d = c`);
the hypothesis `2 ≠ 0` of `not_isDualityInvolution_pinnedChevalley_gl2` is needed. -/
theorem isDualityInvolution_pinnedChevalley_gl2_of_two_eq_zero (h2 : (2 : k) = 0) :
    (gl2Pinning (k := k)).IsDualityInvolution pinnedChevalleyGL2 := by
  have e : ((pinnedChevalleyGL2 (k := k) : GL2 k ≃ₐc[k] GL2 k) : GL2 k →ₐ[k] GL2 k) =
      ((dualityGL2 (k := k) : GL2 k ≃ₐc[k] GL2 k) : GL2 k →ₐ[k] GL2 k) :=
    AlgHom.ext fun a => DFunLike.congr_fun (cAlg_eq_dAlg h2) a
  obtain ⟨h₁, h₂⟩ := isDualityInvolution_gl2 (k := k)
  exact ⟨e ▸ h₁, e ▸ h₂⟩

end

section Torus

variable {k : Type*} [CommRing k] {H : Type*} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
  {G : SplitReductiveGroup k H ι X Y}

/-- Degenerate case (torus): with no roots the Weyl group is trivial and the pinning law is
empty, so a duality involution acts on `T` by inversion `t ↦ t⁻¹`, i.e. `χ ↦ -χ` on `X`. -/
theorem torus_inversion_of_isEmpty [IsEmpty ι] (P : G.Pinning) {θ : H ≃ₐc[k] H}
    (hθ : P.IsDualityInvolution θ) :
    (G.torus : H →ₐ[k] AddMonoidAlgebra k X).comp (θ : H →ₐ[k] H) =
      (AddMonoidAlgebra.mapDomainBialgHom k (-AddMonoidHom.id X) :
          AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra k X).comp
        (G.torus : H →ₐ[k] AddMonoidAlgebra k X) := by
  obtain ⟨w, hw, e⟩ := hθ.exists_weyl_torus_comp
  have hbot : RootPairing.weylGroup G.rootDatum = ⊥ := by
    simp only [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  rw [hbot, Subgroup.mem_bot] at hw
  subst hw
  rw [e]
  congr 3

end Torus

/-- Inhabitant: Prasad's duality involution `g ↦ w (gᵀ)⁻¹ w⁻¹` of `GL₂` over `ℚ` with its standard
pinning (upper Borel, diagonal torus, `u_α(y) = [[1, y], [0, 1]]`), every parameter concrete.
See more: ben-zvi-sakellaridis-venkatesh-relative, §2.3.2, unnumbered, p. 30 (the `SL_n` formula
on `GL₂`). -/
theorem isDualityInvolution_gl2_rat :
    (gl2Pinning (k := ℚ)).IsDualityInvolution dualityGL2 :=
  isDualityInvolution_gl2

end DualityInvolutionSanity
