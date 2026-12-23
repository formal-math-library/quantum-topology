import Canon.Lemmas.BMW.TensorRep
import Canon.Lemmas.Links3.YangBaxter.KauffmanBraiding

/-!
# The Kauffman braiding of a braiding datum in coordinates

`BMW.Datum` lists the relations of a Kauffman braiding in coordinates.  In any basis of a vector
space the tensors with these coordinates form a Kauffman braiding.
-/

open TensorProduct

namespace Published3

section

variable {F ι V : Type*} [Field F] [AddCommGroup V] [Module F V] (b : Module.Basis ι F V)

/-- The tensor with the coordinates `C`. -/
noncomputable def cupOf [Fintype ι] (C : ι → ι → F) : V ⊗[F] V :=
  ∑ i, ∑ j, C i j • (b i ⊗ₜ[F] b j)

/-- The bilinear form with the matrix `D`, as a linear form on the tensor square. -/
noncomputable def capOf (D : ι → ι → F) : V ⊗[F] V →ₗ[F] F :=
  (b.tensorProduct b).constr F fun p => D p.1 p.2

/-- The value of `capOf b D` on a basis tensor. -/
theorem capOf_tmul (D : ι → ι → F) (i j : ι) : capOf b D (b i ⊗ₜ[F] b j) = D i j := by
  have h := (b.tensorProduct b).constr_basis F (fun p : ι × ι => D p.1 p.2) (i, j)
  rwa [Module.Basis.tensorProduct_apply] at h

end

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ι F V) (d : BMW.Datum F F ι)

/-- The operator `E` of a braiding datum is the cap followed by the cup. -/
theorem opE_apply (x : V ⊗[F] V) : d.opE b x = capOf b d.D x • cupOf b d.C := by
  have h : d.opE b = (capOf b d.D).smulRight (cupOf b d.C) := by
    refine (b.tensorProduct b).ext fun ⟨y, w⟩ => ?_
    rw [Module.Basis.tensorProduct_apply, BMW.Datum.opE, BMW.op₂_tmul, LinearMap.smulRight_apply,
      capOf_tmul, cupOf, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, BMW.Datum.matE, Matrix.of_apply, mul_comm]
  rw [h, LinearMap.smulRight_apply]

/-- The first snake identity of a braiding datum. -/
theorem capLeft_cupOf (v : V) :
    capLeft (capOf b d.D) ((TensorProduct.assoc F V V V).symm (v ⊗ₜ cupOf b d.C)) = v := by
  have h : capLeft (capOf b d.D) ∘ₗ (TensorProduct.assoc F V V V).symm.toLinearMap ∘ₗ
      (TensorProduct.mk F V (V ⊗[F] V)).flip (cupOf b d.C) = LinearMap.id := by
    refine b.ext fun i => ?_
    change capLeft (capOf b d.D) ((TensorProduct.assoc F V V V).symm (b i ⊗ₜ cupOf b d.C)) = b i
    simp only [cupOf, tmul_sum, map_sum, tmul_smul, map_smul,
      TensorProduct.assoc_symm_tmul, capLeft_tmul, capOf_tmul, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, d.snake_DC', ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  exact LinearMap.congr_fun h v

/-- The second snake identity of a braiding datum. -/
theorem capRight_cupOf (v : V) : capRight (capOf b d.D) (cupOf b d.C ⊗ₜ v) = v := by
  have h : capRight (capOf b d.D) ∘ₗ TensorProduct.mk F (V ⊗[F] V) V (cupOf b d.C) =
      LinearMap.id := by
    refine b.ext fun l => ?_
    change capRight (capOf b d.D) (cupOf b d.C ⊗ₜ b l) = b l
    simp only [cupOf, sum_tmul, map_sum, ← smul_tmul', map_smul, capRight_tmul, capOf_tmul,
      smul_smul, ← Finset.sum_smul, d.snake_CD, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  exact LinearMap.congr_fun h v

/-- The cap of a braiding datum slides across the braiding. -/
theorem cap_slide_ofDatum : capRight (capOf b d.D) ∘ₗ (d.opX b).rTensor V =
    capLeft (capOf b d.D) ∘ₗ YangBaxter.lTensorAssoc F V (d.opXinv b) := by
  refine ((b.tensorProduct b).tensorProduct b).ext fun ⟨⟨u, v⟩, t⟩ => ?_
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    YangBaxter.lTensorAssoc, LinearEquiv.coe_coe, TensorProduct.assoc_tmul, LinearMap.lTensor_tmul,
    BMW.Datum.opXinv, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    Module.End.one_apply, opE_apply, capOf_tmul]
  rw [tmul_add, tmul_sub, tmul_smul, tmul_smul, tmul_smul, map_add, map_sub, map_smul, map_smul,
    map_smul, map_add, map_sub, map_smul, map_smul, map_smul, capLeft_cupOf,
    TensorProduct.assoc_symm_tmul, capLeft_tmul, capOf_tmul, BMW.Datum.opX, BMW.op₂_tmul,
    BMW.op₂_tmul]
  simp only [BMW.Datum.matX, Matrix.of_apply, sum_tmul, tmul_sum, map_sum, ← smul_tmul', tmul_smul,
    map_smul, TensorProduct.assoc_symm_tmul, capLeft_tmul, capRight_tmul, capOf_tmul, smul_smul]
  have h1 : ∑ o, ∑ p, (d.X o p u v * d.D p t) • b o =
      ∑ o, (∑ p, d.D u p * d.X p o v t + (d.q - d.q⁻¹) • ((if o = u then d.D v t else 0) -
        (if o = t then d.D u v else 0))) • b o :=
    Finset.sum_congr rfl fun o _ => by rw [← Finset.sum_smul, d.slide_cap]
  rw [h1, Finset.sum_comm (f := fun p o => (d.X p o v t * d.D u p) • b o)]
  simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, smul_eq_mul, mul_sub (d.q - d.q⁻¹),
    sub_smul _ _ (b _), mul_ite, mul_zero, Finset.sum_sub_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_comm (d.D u _)]
  abel

/-- The Kauffman braiding with the coordinates of a braiding datum. -/
noncomputable def KauffmanBraiding.ofDatum :
    KauffmanBraiding F V (Units.mk0 d.q d.hq) (Units.mk0 d.a d.ha) where
  crossing := LinearEquiv.ofLinearMap (d.opX b) (d.opXinv b) (d.opX_mul_opXinv b)
    (d.opXinv_mul_opX b)
  cup := cupOf b d.C
  cap := capOf b d.D
  capLeft_cup := capLeft_cupOf b d
  capRight_cup := capRight_cupOf b d
  yang_baxter := by
    have h := d.opX_braid b
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc] at h
    exact h
  cap_slide := cap_slide_ofDatum b d
  skein x := by
    have h := LinearMap.congr_fun (d.opX_sub_opXinv b) x
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sub_apply, opE_apply,
      Module.End.one_apply] at h
    exact h
  crossing_cup := by
    change d.opX b (cupOf b d.C) = d.a⁻¹ • cupOf b d.C
    have h : ∀ c : ι → ι → F, cupOf b c = ∑ p : ι × ι, c p.1 p.2 • (b p.1 ⊗ₜ[F] b p.2) :=
      fun c => (Fintype.sum_prod_type fun p : ι × ι => c p.1 p.2 • (b p.1 ⊗ₜ[F] b p.2)).symm
    have h1 : ∀ p : ι × ι, d.opX b (b p.1 ⊗ₜ[F] b p.2) =
        ∑ s : ι × ι, d.X s.1 s.2 p.1 p.2 • (b s.1 ⊗ₜ[F] b s.2) := fun p => by
      rw [BMW.Datum.opX, BMW.op₂_tmul, ← Fintype.sum_prod_type fun s : ι × ι =>
        d.matX s p • (b s.1 ⊗ₜ[F] b s.2)]
      rfl
    rw [h, map_sum, Finset.smul_sum]
    simp only [map_smul, h1, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.sum_smul, Fintype.sum_prod_type, d.twist_cup', smul_eq_mul]

end Published3
