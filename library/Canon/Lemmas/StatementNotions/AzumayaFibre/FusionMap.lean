/-
Algebra maps out of a factorisable Hopf algebra.
-/
import Canon.Lemmas.Hopf.Ribbon

/-!
# Algebra maps out of a factorisable Hopf algebra

Let `R` be a factorisable R-matrix of the Hopf algebra `H`.  Then the element `T = R₂₁ R` satisfies
`T₁₃ R₁₂ T₂₃ = R₁₂ (Δ ⊗ id)(T)`, and so does its image `m = (id ⊗ φ)(T)` for each algebra map `φ`.
All solutions `m` with the right counit are of this form.

## Main results

* `StatementNotions.leg13_mul_leg12_mul_leg23`: the equation for `T`.
* `StatementNotions.exists_algHom_of_fusion`: its solutions.
-/

open TensorProduct Hopf

noncomputable section

namespace StatementNotions

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H}

/-- What commutes with coproducts commutes with those of the second leg. -/
private theorem leg23_mul_comulSnd {Y : H ⊗[k] H}
    (hY : ∀ x : H, Y * Coalgebra.comul (R := k) x = Coalgebra.comul (R := k) x * Y)
    (X : H ⊗[k] H) : leg23 k Y * comulSnd k H X = comulSnd k H X * leg23 k Y := by
  have h (X : H ⊗[k] H) : Algebra.TensorProduct.assoc k k k H H H (leg23 k X) = 1 ⊗ₜ X := by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy, tmul_add]
    | tmul a b => rfl
  refine (Algebra.TensorProduct.assoc k k k H H H).injective ?_
  rw [map_mul, map_mul, h]
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]
  | tmul a b => simp [comulSnd, hY]

/-- **The fusion of the element** `T = R₂₁ R`. -/
theorem leg13_mul_leg12_mul_leg23 (hR : IsUniversalRMatrix k R) :
    leg13 k (TensorProduct.comm k H H R * R) * leg12 k R *
        leg23 k (TensorProduct.comm k H H R * R) =
      leg12 k R * comulFst k H (TensorProduct.comm k H H R * R) := by
  have h3 := leg23_mul_comulSnd hR.comm_mul_mul_comul R
  set R' := TensorProduct.comm k H H R
  have h1 : comulFst k H R' = leg23 k R' * leg13 k R' := by
    rw [← rotLeft_comulSnd, comulSnd_apply, hR.comul_snd, map_mul, rotLeft_leg13, rotLeft_leg12]
  have h2 := hR.leg12_mul_rTensor_comul R'
  rw [← comulFst_apply, h1, map_mul, swapFst_leg13, swapFst_leg23] at h2
  rw [comulSnd_apply, hR.comul_snd, map_mul] at h3
  rw [map_mul (comulFst k H), h1, comulFst_apply R, hR.comul_fst, ← mul_assoc, h2, map_mul, map_mul]
  calc leg13 k R' * leg13 k R * leg12 k R * (leg23 k R' * leg23 k R) =
      leg13 k R' * (leg13 k R * leg12 k R * (leg23 k R' * leg23 k R)) := by simp only [mul_assoc]
    _ = leg13 k R' * leg23 k R' * (leg23 k R * leg13 k R * leg12 k R) := by
      rw [← h3]
      simp only [mul_assoc]
    _ = leg13 k R' * leg23 k R' * leg12 k R * (leg13 k R * leg23 k R) := by
      rw [← hR.yangBaxter]
      simp only [mul_assoc]

/-- The map `x ⊗ y ↦ (x ⊗ 1) R (1 ⊗ y)` has a left inverse. -/
private theorem exists_untwist (hR : IsUniversalRMatrix k R) :
    ∃ Θ : H ⊗[k] H →ₗ[k] H ⊗[k] H, ∀ x y, Θ (x ⊗ₜ 1 * R * 1 ⊗ₜ y) = x ⊗ₜ y := by
  let S : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
    (LinearMap.mul' k H ∘ₗ (HopfAlgebra.antipode k).rTensor H).lTensor H ∘ₗ
      (TensorProduct.assoc k H H H).toLinearMap
  have h1 (x y : H) (W : (H ⊗[k] H) ⊗[k] H) :
      S ((x ⊗ₜ 1) ⊗ₜ 1 * W * (1 ⊗ₜ 1) ⊗ₜ y) = x ⊗ₜ 1 * S W * 1 ⊗ₜ y := by
    refine LinearMap.congr_fun (f := S ∘ₗ LinearMap.mulLeftRight k ((x ⊗ₜ 1) ⊗ₜ 1, (1 ⊗ₜ 1) ⊗ₜ y))
      (g := LinearMap.mulLeftRight k (x ⊗ₜ 1, 1 ⊗ₜ y) ∘ₗ S) (ext_threefold fun a b c => ?_) W
    simp [S, mul_assoc]
  have h2 : S (leg13 k R * leg12 k R) = 1 := by
    have h3 (X : H ⊗[k] H) : S ((TensorProduct.assoc k H H H).symm
        ((Coalgebra.comul (R := k)).lTensor H X)) = counitRight k H X ⊗ₜ 1 := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
      | tmul a b =>
        simp only [S, LinearMap.lTensor_tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.apply_symm_apply, HopfAlgebra.mul_antipode_rTensor_comul_apply,
          counitRight_tmul]
        rw [Algebra.algebraMap_eq_smul_one, tmul_smul, smul_tmul']
    rw [← hR.comul_snd, h3, hR.counitRight_eq_one]
    rfl
  refine ⟨S ∘ₗ LinearMap.mulRight k (leg12 k R) ∘ₗ (leg13 k).toLinearMap, fun x y => ?_⟩
  have h3 : (1 ⊗ₜ 1) ⊗ₜ y * leg12 k R = leg12 k R * (1 ⊗ₜ 1) ⊗ₜ y := by
    simp [leg12_apply, ← Algebra.TensorProduct.one_def]
  have h4 := h1 x y (leg13 k R * leg12 k R)
  rw [h2, mul_one, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul] at h4
  rw [← h4]
  refine congrArg S ?_
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul,
    leg13_tmul, mul_assoc, h3]

variable {B : Type*} [Ring B] [Algebra k B]

/-- The fusion of a sum. -/
private theorem fusion_sum {ι : Type*} [Fintype ι] (R : H ⊗[k] H) (b : ι → H) (a : ι → B) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) (∑ i, b i ⊗ₜ a i) * R ⊗ₜ (1 : B) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) (∑ i, b i ⊗ₜ a i) =
      ∑ p : ι × ι, (b p.1 ⊗ₜ 1 * R * 1 ⊗ₜ b p.2) ⊗ₜ (a p.1 * a p.2) := by
  simp [Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type_right]

/-- **An element with the fusion of a factorisable R-matrix** comes from an algebra map. -/
theorem exists_algHom_of_fusion [Module.Finite k H] (hR : Hopf.IsFactorizable k R)
    {m : H ⊗[k] B}
    (hm : Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m * (R ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k B) m =
      (R ⊗ₜ[k] (1 : B)) *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) m)
    (h1 : TensorProduct.lid k B ((Coalgebra.counit (R := k) (A := H)).rTensor B m) = 1) :
    ∃ φ : H →ₐ[k] B,
      Algebra.TensorProduct.map (AlgHom.id k H) φ (TensorProduct.comm k H H R * R) = m := by
  obtain ⟨b, b', hb⟩ := (isFactorizable_iff_exists_basis (Module.finBasis k H)
    hR.toIsUniversalRMatrix).1 hR
  obtain ⟨Θ, hΘ⟩ := exists_untwist hR.toIsUniversalRMatrix
  let φ : H →ₗ[k] B := b'.constr k (equivFinsuppOfBasisLeft b m)
  have hφ : φ.lTensor H (TensorProduct.comm k H H R * R) = m := by
    rw [hb, map_sum, ← (equivFinsuppOfBasisLeft b).symm_apply_apply m,
      equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum_fintype _ _ fun _ => tmul_zero _ _]
    exact Finset.sum_congr rfl fun i _ => congrArg (b i ⊗ₜ ·) (b'.constr_basis k _ i)
  have hone : φ 1 = 1 := by
    have h2 (X : H ⊗[k] H) : TensorProduct.lid k B ((Coalgebra.counit (R := k)).rTensor B
        (φ.lTensor H X)) = φ (counitLeft k H X) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a b => simp
    rw [← h1, ← hφ, h2, map_mul, counitLeft_comm, hR.counitRight_eq_one, hR.counitLeft_eq_one,
      one_mul]
  have hmul (i j) : φ (b' i * b' j) = φ (b' i) * φ (b' j) := by
    let f := (b.tensorProduct b).coord (i, j) ∘ₗ Θ
    have h2 (p : _ × _) : f (b p.1 ⊗ₜ 1 * R * 1 ⊗ₜ b p.2) = if p = (i, j) then 1 else 0 := by
      rw [LinearMap.comp_apply, hΘ, ← b.tensorProduct_apply' b, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
    have h3 (X : H ⊗[k] H) : φ.lTensor (H ⊗[k] H) (leg12 k R * comulFst k H X) = R ⊗ₜ 1 *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k B) (φ.lTensor H X) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, mul_add, hx, hy]
      | tmul a b => simp [leg12_apply, comulFst]
    have h4 := h3 (TensorProduct.comm k H H R * R)
    have h5 : φ.lTensor H (∑ i, b i ⊗ₜ b' i) = ∑ i, b i ⊗ₜ φ (b' i) := by simp
    rw [hφ, ← hm, ← leg13_mul_leg12_mul_leg23 hR.toIsUniversalRMatrix, ← hφ, hb, h5,
      fusion_sum R b fun i => φ (b' i)] at h4
    have h6 := congrArg (fun z => TensorProduct.lid k B (f.rTensor B z))
      ((congrArg _ (fusion_sum R b b')).symm.trans h4)
    simpa [h2] using h6
  exact ⟨.ofLinearMap φ hone fun x y => LinearMap.congr_fun₂ (f := (LinearMap.mul k H).compr₂ φ)
    (g := (LinearMap.mul k B).compl₁₂ φ φ) (b'.ext fun i => b'.ext (hmul i)) x y, hφ⟩

end StatementNotions
