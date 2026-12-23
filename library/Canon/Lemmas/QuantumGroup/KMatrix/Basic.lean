/-
Operators given by weights and Lusztig's operators on the objects of `O_int`.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.KMatrix.Integrable
import Canon.QuantumGroup.WeightBraiding
import Canon.QuantumGroup.DividedPower

/-!
# Operators given by weights on `O_int`

The weight spaces of an object of `O_int` are independent, so a function on the weight lattice
gives an operator on it, natural in the object, and a function of two weights gives one on a
tensor product.

## Main definitions

* `QuantumGroup.OIntRep.diag M f`: the operator `f x` on the vectors of weight `x`.
* `QuantumGroup.OIntRep.diagTwo M N g`: the operator `g x y` on the tensors of vectors of
  weights `x` and `y`.
* `QuantumGroup.OIntRep.diagonal`, `QuantumGroup.OIntRep.diagonalTwo`: the same as
  elements of the completions.
* `QuantumGroup.OIntRep.braidOp M i`, `QuantumGroup.OIntRep.wordOp M w`: Lusztig's
  operator `T''_(i,1)` on `M`, and the product of these along a word.

## Main results

* `QuantumGroup.OIntRep.iSupIndep_weightPiece`, `isInternal_weightPiece`: the weight
  decomposition.
* `QuantumGroup.OIntRep.ext_weightPiece`, `QuantumGroup.OIntRep.ext_tmul`: linear
  maps are determined on the weight vectors and on their tensors.
* `QuantumGroup.OIntRep.isUnit_completion`: an element of the completion is a unit when all its
  operators are.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup.OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType]
    [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

omit [DecidableEq I] in
/-- A homomorphism of representations preserves the weights. -/
theorem apply_mem_weightPiece_of_isRepHom {M N : OIntRep C q} {f : M.V →ₗ[k] N.V}
    (hf : Hopf.IsRepHom M.ρ N.ρ f) {x : I → ℤ} {v : M.V} (hv : v ∈ M.weightPiece x) :
    f v ∈ N.weightPiece x := fun μ => by
  change N.ρ (Uq.K k q _ μ) (f v) = _
  have h := LinearMap.congr_fun (hf (Uq.K k q _ μ)) v
  simp only [LinearMap.comp_apply] at h
  rw [← h, mem_weightPiece.1 hv μ, map_smul]
  rfl

omit [DecidableEq I] in
/-- Linear maps that agree on the weight vectors are equal. -/
theorem ext_weightPiece {M : OIntRep C q} {W : Type*} [AddCommGroup W] [Module k W]
    {f g : M.V →ₗ[k] W} (h : ∀ x, ∀ v ∈ M.weightPiece x, f v = g v) : f = g := by
  refine LinearMap.ext fun v => ?_
  have hv : v ∈ ⨆ x, M.weightPiece x := by
    rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb]
  | mem x v hv => exact h x v hv

omit [DecidableEq I] in
/-- Linear maps that agree on the tensors of weight vectors are equal. -/
theorem ext_tmul {M N : OIntRep C q} {W : Type*} [AddCommGroup W] [Module k W]
    {f g : M.V ⊗[k] N.V →ₗ[k] W}
    (h : ∀ x y, ∀ v ∈ M.weightPiece x, ∀ w ∈ N.weightPiece y,
      f (v ⊗ₜ[k] w) = g (v ⊗ₜ[k] w)) : f = g :=
  TensorProduct.ext <| ext_weightPiece fun x v hv => ext_weightPiece fun y w hw => h x y v hv w hw

omit [DecidableEq I] in
/-- An element of `𝒰` is a unit when all its operators are. -/
theorem isUnit_completion {X : completion C q} (h : ∀ M, IsUnit (X.1 M)) : IsUnit X := by
  have hinv : (fun M => Ring.inverse (X.1 M)) ∈ completion C q := fun M N f hf => by
    refine LinearMap.ext fun v => ?_
    have h1 : X.1 M (Ring.inverse (X.1 M) v) = v :=
      LinearMap.congr_fun (Ring.mul_inverse_cancel _ (h M)) v
    have h2 : ∀ x, Ring.inverse (X.1 N) (X.1 N x) = x := fun x =>
      LinearMap.congr_fun (Ring.inverse_mul_cancel _ (h N)) x
    have h3 := LinearMap.congr_fun (X.2 M N f hf) (Ring.inverse (X.1 M) v)
    simp only [LinearMap.comp_apply] at h3 ⊢
    rw [h1] at h3
    rw [h3, h2]
  exact isUnit_iff_exists.2 ⟨⟨_, hinv⟩,
    Subtype.ext (funext fun M => Ring.mul_inverse_cancel _ (h M)),
    Subtype.ext (funext fun M => Ring.inverse_mul_cancel _ (h M))⟩

section NotRoot


omit [DecidableEq I] in
/-- The weight spaces of an object of `O_int` are independent. -/
theorem iSupIndep_weightPiece (M : OIntRep C q) : iSupIndep M.weightPiece := by
  have hwinj : Function.Injective C.weight := fun x y hxy => by
    funext i
    have h := DFunLike.congr_fun hxy (Finsupp.single i 1)
    simpa [CartanDatum.weight, (C.d_pos i).ne'] using h
  exact (iSupIndep_weightSpace (q := q) (R := RootDatum.rootLattice C)
    (V := RepModule M.ρ) hq.out).comp hwinj

omit [DecidableEq I] in
/-- An object of `O_int` is the direct sum of its weight spaces. -/
theorem isInternal_weightPiece [DecidableEq (I → ℤ)] (M : OIntRep C q) :
    DirectSum.IsInternal M.weightPiece :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_weightPiece M, M.iSup_weightSpace⟩

open Classical in
/-- The components of a vector in the weight spaces. -/
noncomputable def decomp (M : OIntRep C q) :
    M.V ≃ₗ[k] DirectSum (I → ℤ) fun x => M.weightPiece x :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap M.weightPiece)
    (show Function.Bijective (DirectSum.coeLinearMap M.weightPiece) from
      isInternal_weightPiece M)).symm

open Classical in
omit [DecidableEq I] in
/-- A weight vector has a single component. -/
theorem decomp_apply {M : OIntRep C q} {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) :
    decomp M v = DirectSum.lof k _ (fun x => M.weightPiece x) x ⟨v, hv⟩ := by
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  exact (DirectSum.coeLinearMap_of M.weightPiece x ⟨v, hv⟩).symm

open Classical in
/-- The operator that multiplies the vectors of weight `x` by `f x`. -/
noncomputable def diag (M : OIntRep C q) (f : (I → ℤ) → k) : Module.End k M.V :=
  DirectSum.toModule k _ M.V (fun x => f x • (M.weightPiece x).subtype) ∘ₗ
    (decomp M).toLinearMap

omit [DecidableEq I] in
/-- The values of `diag` on the weight vectors. -/
theorem diag_apply {M : OIntRep C q} (f : (I → ℤ) → k) {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) : diag M f v = f x • v := by
  classical
  rw [diag, LinearMap.comp_apply, LinearEquiv.coe_coe, decomp_apply hv, DirectSum.toModule_lof]
  rfl

omit [DecidableEq I] in
/-- `diag` is multiplicative. -/
theorem diag_mul (M : OIntRep C q) (f g : (I → ℤ) → k) :
    diag M f * diag M g = diag M (f * g) :=
  ext_weightPiece fun x v hv => by
    rw [Module.End.mul_apply, diag_apply g hv, map_smul, diag_apply f hv, diag_apply _ hv,
      smul_smul, Pi.mul_apply, mul_comm]

omit [DecidableEq I] in
/-- `diag` of the constant `1` is the identity. -/
theorem diag_one (M : OIntRep C q) : diag M 1 = 1 :=
  ext_weightPiece fun x v hv => by
    rw [diag_apply _ hv, Pi.one_apply, one_smul, Module.End.one_apply]

variable (C q) in
/-- The element of `𝒰` that multiplies the vectors of weight `x` by `f x`. -/
noncomputable def diagonal (f : (I → ℤ) → k) : completion C q :=
  ⟨fun M => diag M f, fun M N φ hφ => ext_weightPiece fun x v hv => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, diag_apply f hv, map_smul,
      diag_apply f (apply_mem_weightPiece_of_isRepHom hφ hv)]⟩

omit [DecidableEq I] in
/-- `diagonal` is a unit when no value is zero. -/
theorem isUnit_diagonal {f : (I → ℤ) → k} (hf : ∀ x, f x ≠ 0) :
    IsUnit (diagonal C q f) := by
  refine isUnit_iff_exists.2 ⟨diagonal C q fun x => (f x)⁻¹, ?_, ?_⟩
  · refine Subtype.ext (funext fun M => ?_)
    change diag M f * diag M (fun x => (f x)⁻¹) = 1
    rw [diag_mul, ← diag_one M]
    congr 1
    funext x
    exact mul_inv_cancel₀ (hf x)
  · refine Subtype.ext (funext fun M => ?_)
    change diag M (fun x => (f x)⁻¹) * diag M f = 1
    rw [diag_mul, ← diag_one M]
    congr 1
    funext x
    exact inv_mul_cancel₀ (hf x)

open Classical in
/-- The operator that multiplies the tensors of vectors of weights `x` and `y` by `g x y`. -/
noncomputable def diagTwo (M N : OIntRep C q) (g : (I → ℤ) → (I → ℤ) → k) :
    Module.End k (M.V ⊗[k] N.V) :=
  TensorProduct.lift
    (DirectSum.toModule k _ (N.V →ₗ[k] M.V ⊗[k] N.V)
        (fun x => ((TensorProduct.mk k M.V N.V).compl₂ (diag N (g x))) ∘ₗ
          (M.weightPiece x).subtype) ∘ₗ
      (decomp M).toLinearMap)

omit [DecidableEq I] in
/-- The values of `diagTwo` on a tensor with first factor a weight vector. -/
theorem diagTwo_apply_left {M N : OIntRep C q} (g : (I → ℤ) → (I → ℤ) → k) {x : I → ℤ}
    {v : M.V} (hv : v ∈ M.weightPiece x) (w : N.V) :
    diagTwo M N g (v ⊗ₜ[k] w) = v ⊗ₜ[k] diag N (g x) w := by
  classical
  rw [diagTwo, TensorProduct.lift.tmul, LinearMap.comp_apply, LinearEquiv.coe_coe,
    decomp_apply hv, DirectSum.toModule_lof]
  rfl

omit [DecidableEq I] in
/-- The values of `diagTwo` on the tensors of weight vectors. -/
theorem diagTwo_apply {M N : OIntRep C q} (g : (I → ℤ) → (I → ℤ) → k) {x y : I → ℤ}
    {v : M.V} (hv : v ∈ M.weightPiece x) {w : N.V} (hw : w ∈ N.weightPiece y) :
    diagTwo M N g (v ⊗ₜ[k] w) = g x y • (v ⊗ₜ[k] w) := by
  rw [diagTwo_apply_left g hv, diag_apply _ hw, TensorProduct.tmul_smul]

variable (C q) in
/-- The element of `𝒰⁽²⁾` that multiplies the tensors of vectors of weights `x` and `y` by
`g x y`. -/
noncomputable def diagonalTwo (g : (I → ℤ) → (I → ℤ) → k) : completionTwo C q :=
  ⟨fun M N => diagTwo M N g, fun M N M' N' φ ψ hφ hψ => ext_tmul fun x y v hv w hw => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, diagTwo_apply g hv hw, map_smul,
      TensorProduct.map_tmul,
      diagTwo_apply g (apply_mem_weightPiece_of_isRepHom hφ hv)
        (apply_mem_weightPiece_of_isRepHom hψ hw)]⟩

/-- Lusztig's operator `T''_(i,1)` on an object of `O_int`: the braid element of the quantum
`sl₂` of the index `i` with the weight projections of that index. -/
noncomputable def braidOp (M : OIntRep C q) (i : I) : Module.End k M.V :=
  braidElt (q ^ C.d i)
    (dividedPowerB (q ^ C.d i) (M.ρ (Uq.E k q (RootDatum.rootLattice C) i)))
    (dividedPowerB (q ^ C.d i) (M.ρ (Uq.F k q (RootDatum.rootLattice C) i)))
    fun n => diag M fun x => if x i = n then 1 else 0

/-- The product of Lusztig's operators along a word. -/
noncomputable def wordOp (M : OIntRep C q) (w : List I) : Module.End k M.V :=
  (w.map (braidOp M)).prod

omit [DecidableEq I] in
/-- The operator of the empty word. -/
theorem wordOp_nil (M : OIntRep C q) : wordOp M [] = 1 :=
  rfl

omit [DecidableEq I] in
/-- The operator of a word with a first letter split off. -/
theorem wordOp_cons (M : OIntRep C q) (i : I) (w : List I) :
    wordOp M (i :: w) = braidOp M i * wordOp M w := by
  rw [wordOp, wordOp, List.map_cons, List.prod_cons]

end NotRoot

end QuantumGroup.OIntRep
