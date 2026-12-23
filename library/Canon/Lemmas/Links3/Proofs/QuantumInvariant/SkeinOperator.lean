import Canon.Lemmas.QuantumInvariant.TypeACabling.SkeinOperator
import Canon.Published3.YangBaxter.CloseStrands
import Canon.Published3.YangBaxter.HeckeRepresentation
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Braids, skein algebra and Hecke algebra acting through a matrix

An invertible matrix `c` that solves the Yang–Baxter equation lets the braid group, the skein
algebra of braids and the Hecke algebra act on the tensor powers of `V = ι → K`. In the proofs the
first letter of a braid acts first, so that products are reversed; officially the last letter acts
first. Transposing matrices reverses products as well: the actions in the proofs consist of the
transposed matrices of the official representations for the R-matrix with the matrix `cᵀ`.

## Main results

* `Published3.Links.SkeinOperator.yangBaxter_iff`: the two forms of the Yang–Baxter equation.
* `Published3.Links.SkeinOperator.braidOp_eq`, `skeinOp_eq`, `heckeOp_eq`: the actions.
* `Published3.Links.SkeinOperator.opTrace_eq`: the twisted trace closes all strands.
-/

open QuantumInvariant QuantumInvariant.IsLinkValue
open scoped TensorProduct

namespace Published3.Links.SkeinOperator

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

variable (K ι) in
/-- The basis of `V ⊗ V`, `V = ι → K`, by the tensor products of two standard basis vectors. -/
noncomputable abbrev pairBasis : Module.Basis (ι × ι) K ((ι → K) ⊗[K] (ι → K)) :=
  (Pi.basisFun K ι).tensorProduct (Pi.basisFun K ι)

variable (K ι) in
/-- The basis of a tensor power of `V = ι → K` by the pure tensors of standard basis vectors. -/
noncomputable abbrev powBasis (n : ℕ) : Module.Basis (Fin n → ι) K (⨂[K]^n (ι → K)) :=
  Basis.piTensorProduct fun _ => Pi.basisFun K ι

/-- Two values of a function replaced. -/
private theorem update_update_eq_iff {n : ℕ} {α : Type*} (g f : Fin n → α) {a b : Fin n}
    (h : a ≠ b) (x y : α) : Function.update (Function.update g a x) b y = f ↔
      (∀ j, j ≠ a → j ≠ b → f j = g j) ∧ x = f a ∧ y = f b := by
  constructor
  · rintro rfl
    exact ⟨fun j ha hb => by simp [ha, hb], by simp [h], by simp⟩
  · rintro ⟨hg, rfl, rfl⟩
    funext j
    rcases eq_or_ne j b with rfl | hb
    · simp
    rcases eq_or_ne j a with rfl | ha
    · simp [h]
    · simp [ha, hb, hg j ha hb]

/-- The matrix of an operator on two neighbouring factors of a tensor power. -/
theorem toMatrix_adjacentOperator {n : ℕ} (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    LinearMap.toMatrix (powBasis K ι n) (powBasis K ι n) (TensorPower.adjacentOperator K (ι → K) n i
      (Matrix.toLin (pairBasis K ι) (pairBasis K ι) X)) = siteOp i X := by
  ext f g
  have hi : (i : ℕ) + 1 < n := Nat.add_lt_of_lt_sub i.isLt
  let a : Fin n := ⟨i, Nat.lt_of_succ_lt hi⟩
  let b : Fin n := ⟨i + 1, hi⟩
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply,
    TensorPower.adjacentOperator_tprod i hab rfl rfl, ← Module.Basis.tensorProduct_apply,
    Matrix.toLin_self]
  have key (p : ι × ι) : (powBasis K ι n).repr (TensorPower.insertTwo hab
      (fun j => Pi.basisFun K ι (g j)) (pairBasis K ι p)) f =
      if (∀ j, j ≠ a → j ≠ b → f j = g j) ∧ p.1 = f a ∧ p.2 = f b then 1 else 0 := by
    have h : Function.update (Function.update (fun j => Pi.basisFun K ι (g j)) a
        (Pi.basisFun K ι p.1)) b (Pi.basisFun K ι p.2) =
        fun j => Pi.basisFun K ι (Function.update (Function.update g a p.1) b p.2 j) := by
      funext j
      rcases eq_or_ne j b with rfl | hb
      · simp
      rcases eq_or_ne j a with rfl | ha
      · simp [hab]
      · simp [ha, hb]
    rw [Module.Basis.tensorProduct_apply, TensorPower.insertTwo_tmul, h,
      ← Basis.piTensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [update_update_eq_iff g f hab]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul,
    Pi.smul_apply, key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hcond : (∀ j : Fin n, j ≠ a → j ≠ b → f j = g j) ↔
      ∀ j : Fin n, j.val ≠ i.val → j.val ≠ i.val.succ → f j = g j := by
    simp only [ne_eq, a, b, Fin.ext_iff, Nat.succ_eq_add_one]
  simp only [siteOp, Matrix.of_apply, ← hcond]
  by_cases hfg : ∀ j, j ≠ a → j ≠ b → f j = g j
  · rw [if_pos hfg, Fintype.sum_eq_single (f a, f b)]
    · exact if_pos ⟨hfg, rfl, rfl⟩
    · exact fun p hp => if_neg fun h => hp (Prod.ext h.2.1 h.2.2)
  · rw [if_neg hfg]
    exact Finset.sum_eq_zero fun p _ => if_neg fun h => hfg h.1

section YangBaxter

variable (K ι) in
/-- The basis of `V ⊗ (V ⊗ V)` by the tensor products of three standard basis vectors. -/
private noncomputable abbrev tripleBasis :
    Module.Basis (ι × ι × ι) K ((ι → K) ⊗[K] ((ι → K) ⊗[K] (ι → K))) :=
  (Pi.basisFun K ι).tensorProduct (pairBasis K ι)

variable (ι) in
/-- Three labels as a function. -/
private def labels : ι × ι × ι ≃ (Fin 3 → ι) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun f := (f 0, f 1, f 2)
  left_inv _ := rfl
  right_inv f := by
    funext j
    fin_cases j <;> rfl

/-- The expansion of the image of a tensor product of basis vectors. -/
private theorem repr_toLin (X : Matrix (ι × ι) (ι × ι) K) (p q : ι × ι) :
    (pairBasis K ι).repr (Matrix.toLin (pairBasis K ι) (pairBasis K ι) X (pairBasis K ι q)) p =
      X p q := by
  rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_toLin]

/-- The matrix of `id ⊗ X`. -/
private theorem toMatrix_lTensor (X : Matrix (ι × ι) (ι × ι) K) :
    LinearMap.toMatrixAlgEquiv (tripleBasis K ι)
        ((Matrix.toLin (pairBasis K ι) (pairBasis K ι) X).lTensor (ι → K)) =
      Matrix.reindexAlgEquiv K K (labels ι).symm (siteOp (n := 3) 1 X) := by
  ext ⟨x', y', z'⟩ ⟨x, y, z⟩
  have h : siteOp (n := 3) 1 X (labels ι (x', y', z')) (labels ι (x, y, z)) =
      if x' = x then X (y', z') (y, z) else 0 :=
    if_congr ⟨fun h => h 0 (by decide) (by decide), fun h j => by
      fin_cases j
      exacts [fun _ _ => h, fun h1 => absurd rfl h1, fun _ h2 => absurd rfl h2]⟩ rfl rfl
  refine Eq.trans ?_ h.symm
  rw [LinearMap.toMatrixAlgEquiv_apply, Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, repr_toLin, Module.Basis.repr_self,
    Finsupp.single_apply]
  simp [eq_comm]

/-- The matrix of `X ⊗ id`. -/
private theorem toMatrix_rTensor (X : Matrix (ι × ι) (ι × ι) K) :
    LinearMap.toMatrixAlgEquiv (tripleBasis K ι)
        ((TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj
          ((Matrix.toLin (pairBasis K ι) (pairBasis K ι) X).rTensor (ι → K))) =
      Matrix.reindexAlgEquiv K K (labels ι).symm (siteOp (n := 3) 0 X) := by
  ext ⟨x', y', z'⟩ ⟨x, y, z⟩
  have h : siteOp (n := 3) 0 X (labels ι (x', y', z')) (labels ι (x, y, z)) =
      if z' = z then X (x', y') (x, y) else 0 :=
    if_congr ⟨fun h => h 2 (by decide) (by decide), fun h j => by
      fin_cases j
      exacts [fun h0 => absurd rfl h0, fun _ h1 => absurd rfl h1, fun _ _ => h]⟩ rfl rfl
  have hrepr (t : (ι → K) ⊗[K] (ι → K)) (v : ι → K) : (tripleBasis K ι).repr
      (TensorProduct.assoc K (ι → K) (ι → K) (ι → K) (t ⊗ₜ[K] v)) (x', y', z') =
        (pairBasis K ι).repr t (x', y') * v z' := by
    induction t using TensorProduct.induction_on with
    | zero =>
      rw [TensorProduct.zero_tmul, LinearEquiv.map_zero, LinearEquiv.map_zero, LinearEquiv.map_zero]
      exact (zero_mul _).symm
    | tmul u w =>
      rw [TensorProduct.assoc_tmul, Module.Basis.tensorProduct_repr_tmul_apply,
        Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_repr_tmul_apply]
      simp only [Pi.basisFun_repr, smul_eq_mul]
      ring
    | add t t' ht ht' =>
      rw [TensorProduct.add_tmul, LinearEquiv.map_add, LinearEquiv.map_add, LinearEquiv.map_add,
        Finsupp.add_apply, Finsupp.add_apply, ht, ht', add_mul]
  refine Eq.trans ?_ h.symm
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearEquiv.conj_apply_apply,
    Module.Basis.tensorProduct_apply, Module.Basis.tensorProduct_apply,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, hrepr,
    ← Module.Basis.tensorProduct_apply, repr_toLin]
  simp [Pi.single_apply]

/-- The Yang–Baxter equation for an operator on `V ⊗ V` is the braid relation for its matrix on
three strands. -/
theorem yangBaxter_iff (X : Matrix (ι × ι) (ι × ι) K) :
    let R := Matrix.toLin (pairBasis K ι) (pairBasis K ι) X
    let α := (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj (R.rTensor (ι → K))
    let β := R.lTensor (ι → K)
    α * β * α = β * α * β ↔
      siteOp (n := 3) 0 X * siteOp (n := 3) 1 X * siteOp (n := 3) 0 X =
        siteOp (n := 3) 1 X * siteOp (n := 3) 0 X * siteOp (n := 3) 1 X := by
  intro R α β
  rw [← (LinearMap.toMatrixAlgEquiv (tripleBasis K ι)).injective.eq_iff]
  simp only [map_mul, α, β, R, toMatrix_lTensor, toMatrix_rTensor]
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, EmbeddingLike.apply_eq_iff_eq]

end YangBaxter

open Matrix in
omit [Fintype ι] in
/-- The transposed matrix on two neighbouring factors. -/
private theorem transpose_siteOp {n : ℕ} (i : Fin (n - 1)) (X : Matrix (ι × ι) (ι × ι) K) :
    (siteOp i X)ᵀ = siteOp i Xᵀ := by
  ext f g
  exact if_congr (by simp only [eq_comm]) rfl rfl

variable (K ι) in
/-- The matrices of the operators on a tensor power, transposed, so that the order of products is
reversed. -/
noncomputable def transposedMatrix (n : ℕ) :
    Module.End K (⨂[K]^n (ι → K)) ≃ₐ[K] (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ :=
  (LinearMap.toMatrixAlgEquiv (powBasis K ι n)).trans (Matrix.transposeAlgEquiv (Fin n → ι) K K)

/-- The transposed matrix of an operator on two neighbouring factors. -/
private theorem transposedMatrix_adjacentOperator {n : ℕ} (i : Fin (n - 1))
    (X : Matrix (ι × ι) (ι × ι) K) :
    transposedMatrix K ι n (TensorPower.adjacentOperator K (ι → K) n i
      (Matrix.toLin (pairBasis K ι) (pairBasis K ι) X.transpose)) = MulOpposite.op (siteOp i X) := by
  refine congrArg MulOpposite.op ?_
  refine (congrArg Matrix.transpose (toMatrix_adjacentOperator i X.transpose)).trans ?_
  rw [transpose_siteOp, Matrix.transpose_transpose]

variable (c : Matrix (ι × ι) (ι × ι) K) (hc : IsUnit c.det)

/-- The automorphism of `V ⊗ V` whose matrix is the transpose of `c`. -/
noncomputable def rMatrix : (ι → K) ⊗[K] (ι → K) ≃ₗ[K] (ι → K) ⊗[K] (ι → K) :=
  Matrix.toLinearEquiv (pairBasis K ι) c.transpose (by rwa [Matrix.det_transpose])

variable (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)

include hybe in
/-- The automorphism satisfies the Yang–Baxter equation. -/
theorem yangBaxter_rMatrix :
    let R := (rMatrix c hc).toLinearMap
    let α := (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj (R.rTensor (ι → K))
    let β := R.lTensor (ι → K)
    α * β * α = β * α * β := by
  refine (yangBaxter_iff c.transpose).2 ?_
  simp only [← transpose_siteOp, ← Matrix.transpose_mul]
  rw [← Matrix.mul_assoc, hybe, Matrix.mul_assoc]

/-- **The braid group** acts by the transposed matrices of its official representation for the
R-matrix `rMatrix c`. -/
theorem braidOp_eq {n : ℕ} (β : Braid.BraidGroup n) :
    braidOp c hc hybe n β = transposedMatrix K ι n (QuantumGroup.braidGroupRepresentation
      (rMatrix c hc) n (TuraevBraid.yangBaxterArtin _ (yangBaxter_rMatrix c hc hybe) n)
        (BraidGroup.ofArtin n β)).toLinearMap := by
  let φ : Braid.BraidGroup n →* (Matrix (Fin n → ι) (Fin n → ι) K)ᵐᵒᵖ :=
    ((transposedMatrix K ι n : _ →* _).comp LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp
      ((QuantumGroup.braidGroupRepresentation (rMatrix c hc) n
        (TuraevBraid.yangBaxterArtin _ (yangBaxter_rMatrix c hc hybe) n)).comp
          (BraidGroup.ofArtin n))
  have h : (braidOp c hc hybe n).toHomUnits = φ.toHomUnits :=
    Braid.BraidGroup.hom_ext fun i => Units.ext <| by
      refine (braidOp_σ c hc hybe i).trans ?_
      refine (transposedMatrix_adjacentOperator i c).symm.trans
        (congrArg (transposedMatrix K ι n) ?_)
      have h := (YangBaxter.braidGroupRepresentation_sigma (rMatrix c hc) n
        (TuraevBraid.yangBaxterArtin _ (yangBaxter_rMatrix c hc hybe) n) i).1
      rw [← BraidGroup.ofArtin_σ] at h
      exact h.symm
  exact congrArg Units.val (DFunLike.congr_fun h β)

variable {x s : Kˣ}
  (hquad : (x : K)⁻¹ • c - (x : K) • c⁻¹ = ((s : K) - (s : K)⁻¹) • 1)

include hquad in
/-- The automorphism satisfies the skein relation. -/
theorem skein_rMatrix : (x : K)⁻¹ • (rMatrix c hc).toLinearMap -
    ((x : K)⁻¹)⁻¹ • (rMatrix c hc).symm.toLinearMap = ((s : K) - (s : K)⁻¹) • LinearMap.id := by
  have h := congrArg (fun M => Matrix.toLin (pairBasis K ι) (pairBasis K ι) M.transpose) hquad
  simp only [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, map_sub, map_smul,
    Matrix.toLin_one, Matrix.transpose_nonsing_inv] at h
  rw [inv_inv]
  exact h

/-- The official representation of the skein algebra on the class of a braid. -/
private theorem skeinRepresentation_ofBraid {V : Type*} [AddCommGroup V] [Module K V]
    (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) (hR) {t z : K} (ht) {n : ℕ} (β : Braid.BraidGroup n) :
    YangBaxter.skeinRepresentation (t := t) (x := z) R hR ht n
        (Homfly.SkeinAlgebra.ofBraid t z β) =
      (QuantumGroup.braidGroupRepresentation R n (TuraevBraid.yangBaxterArtin R hR n)
        (BraidGroup.ofArtin n β)).toLinearMap :=
  Homfly.SkeinAlgebra.lift_ofBraid t z _ _ β

/-- **The skein algebra of braids** acts by the transposed matrices of its official
representation. -/
theorem skeinOp_eq {n : ℕ} (u : Homfly.SkeinAlgebra K (x : K)⁻¹ ((s : K) - (s : K)⁻¹) n) :
    skeinOp c hc hybe hquad n u = transposedMatrix K ι n (YangBaxter.skeinRepresentation
      (rMatrix c hc) (yangBaxter_rMatrix c hc hybe) (skein_rMatrix c hc hquad) n u) := by
  have h : skeinOp c hc hybe hquad n =
      (transposedMatrix K ι n).toAlgHom.comp (YangBaxter.skeinRepresentation (rMatrix c hc)
        (yangBaxter_rMatrix c hc hybe) (skein_rMatrix c hc hquad) n) := by
    refine Homfly.SkeinAlgebra.algHom_ext _ _ fun i => ?_
    rw [skeinOp_ofBraid, braidOp_eq]
    exact congrArg (transposedMatrix K ι n) (skeinRepresentation_ofBraid _ _ _ _).symm
  exact DFunLike.congr_fun h u

include hybe in
/-- The automorphism divided by `x` satisfies the Yang–Baxter equation. -/
theorem yangBaxter_smul_rMatrix :
    let R := (x : K)⁻¹ • (rMatrix c hc).toLinearMap
    let α := (TensorProduct.assoc K (ι → K) (ι → K) (ι → K)).conj (R.rTensor (ι → K))
    let β := R.lTensor (ι → K)
    α * β * α = β * α * β := by
  simp only [LinearMap.rTensor_smul, LinearMap.lTensor_smul, map_smul, smul_mul_assoc,
    mul_smul_comm, yangBaxter_rMatrix c hc hybe]

include hquad in
/-- The automorphism divided by `x` satisfies the quadratic relation of the Hecke algebra. -/
theorem quadratic_smul_rMatrix : (x : K)⁻¹ • (rMatrix c hc).toLinearMap *
    (x : K)⁻¹ • (rMatrix c hc).toLinearMap = ((s : K) - (s : K)⁻¹) •
      (x : K)⁻¹ • (rMatrix c hc).toLinearMap + (1 : K) • 1 := by
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun (skein_rMatrix c hc hquad) ((x : K)⁻¹ • rMatrix c hc v)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, LinearMap.id_apply]
    at h
  rw [sub_eq_iff_eq_add, (rMatrix c hc).symm.map_smul, LinearEquiv.symm_apply_apply,
    inv_smul_smul₀ (inv_ne_zero x.ne_zero)] at h
  exact h.trans (congrArg _ (one_smul K v).symm)

/-- **The Hecke algebra** acts by the transposed matrices of its official representation for the
R-matrix divided by `x`. -/
theorem heckeOp_eq {n : ℕ} (u : HeckeAlgebraB K ((s : K) - (s : K)⁻¹) 1 n) :
    heckeOp c hc hybe hquad n u = transposedMatrix K ι n (YangBaxter.heckeRepresentation
      ((x : K)⁻¹ • (rMatrix c hc).toLinearMap) (yangBaxter_smul_rMatrix c hc hybe)
        (quadratic_smul_rMatrix c hc hquad) n u) := by
  have h : heckeOp c hc hybe hquad n = (transposedMatrix K ι n).toAlgHom.comp
      (YangBaxter.heckeRepresentation ((x : K)⁻¹ • (rMatrix c hc).toLinearMap)
        (yangBaxter_smul_rMatrix c hc hybe) (quadratic_smul_rMatrix c hc hquad) n) := by
    refine HeckeAlgebraB.algHom_ext _ _ fun i => ?_
    rw [heckeOp, HeckeAlgebraB.lift_T, braidOp_σ, ← transposedMatrix_adjacentOperator, ← map_smul]
    refine congrArg (transposedMatrix K ι n) (Eq.trans ?_ (HeckeAlgebraB.lift_T ..).symm)
    exact (map_smul (YangBaxter.adjacentHom K (ι → K) n i) _ _).symm
  exact DFunLike.congr_fun h u

/-- **The twisted trace** is the official operation that closes all strands, each of them with the
matrix `G`. -/
theorem opTrace_eq (G : Matrix ι ι K) {n : ℕ} (M : Matrix (Fin n → ι) (Fin n → ι) K)
    (a b : Fin 0 → ι) :
    opTrace G n (MulOpposite.op M) = YangBaxter.closeStrands (fun _ => G)
      (M.submatrix (fun f i => f (Fin.natAdd 0 i)) fun f i => f (Fin.natAdd 0 i)) a b := by
  rw [opTrace_apply, MulOpposite.unop_op, Matrix.trace_mul_comm]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  simp only [Matrix.submatrix_apply, Fin.append_right]
  rfl

end Published3.Links.SkeinOperator
