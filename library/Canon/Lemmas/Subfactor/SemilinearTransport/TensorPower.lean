import Canon.Lemmas.Subfactor.TensorPower
import Canon.Topology.VectorBundle.Classical.Operations

/-!
# Tensor powers along a conjugate-linear isomorphism of algebras

A ring isomorphism `φ : M ≃+* M'` of complex algebras with `φ (c • x) = conj c • φ x` that carries
a subalgebra `N` onto a subalgebra `N'` induces conjugate-linear bijections of the tensor powers
`M ⊗_N ⋯ ⊗_N M` and `M' ⊗_N' ⋯ ⊗_N' M'`, semilinear for the isomorphism of enveloping rings
that `φ` induces.

* `Subfactor.SemilinearTransport.powEquiv`: the bijection of tensor powers.
* `Subfactor.SemilinearTransport.envEquiv`: the isomorphism of enveloping rings.
* `Subfactor.SemilinearTransport.powEquiv_smul`: the semilinearity.
-/

open scoped TensorProduct ComplexConjugate
open MulOpposite

namespace Subfactor.SemilinearTransport

universe u u'

variable {M : Type u} [Ring M] [Algebra ℂ M] {M' : Type u'} [Ring M'] [Algebra ℂ M']
  (φ : M ≃+* M') (hφ : ∀ (c : ℂ) (x : M), φ (c • x) = conj c • φ x)

include hφ in
/-- The inverse of a conjugate-linear isomorphism is conjugate-linear. -/
theorem ringEquiv_symm_smul (c : ℂ) (y : M') : φ.symm (c • y) = conj c • φ.symm y := by
  apply φ.injective
  rw [hφ, φ.apply_symm_apply, φ.apply_symm_apply, Complex.conj_conj]

/-- If `φ` carries `P` onto `P'`, its inverse carries `P'` onto `P`. -/
theorem ringEquiv_symm_mem_iff {P : Subalgebra ℂ M} {P' : Subalgebra ℂ M'}
    (hP : ∀ x, φ x ∈ P' ↔ x ∈ P) (y : M') : φ.symm y ∈ P ↔ y ∈ P' := by
  rw [← hP, φ.apply_symm_apply]

/-! ### Tensor powers -/

variable {N : Subalgebra ℂ M} {N' : Subalgebra ℂ M'} (hN : ∀ x, φ x ∈ N' ↔ x ∈ N)

/-- `m ↦ φ (m 0) ⊗ ⋯ ⊗ φ (m k)`, as a multilinear map into the conjugate of the target. -/
noncomputable def powMultilinear (k : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (k + 1) => M) (ConjugateSpace (TensorPowerSucc N' k)) where
  toFun m := ConjugateSpace.toConj (TensorPowerSucc.mk N' k (FreePower.tprod k fun j => φ (m j)))
  map_update_add' m i x y := by
    have h : ∀ z, (fun j => φ (Function.update m i z j)) =
        Function.update (fun j => φ (m j)) i (φ z) := fun z =>
      funext fun j => Function.apply_update (fun _ => φ) m i z j
    simp only [h, map_add, FreePower.tprod, MultilinearMap.map_update_add]
    rfl
  map_update_smul' m i c x := by
    have h : ∀ z, (fun j => φ (Function.update m i z j)) =
        Function.update (fun j => φ (m j)) i (φ z) := fun z =>
      funext fun j => Function.apply_update (fun _ => φ) m i z j
    simp only [h, hφ, FreePower.tprod, MultilinearMap.map_update_smul]
    exact congrArg ConjugateSpace.toConj
      (((TensorPowerSucc.mk N' k).restrictScalars ℂ).map_smul (conj c) _)

/-- The map of tensor powers `m 0 ⊗ ⋯ ⊗ m k ↦ φ (m 0) ⊗ ⋯ ⊗ φ (m k)`. -/
noncomputable def powMap (k : ℕ) : TensorPowerSucc N k →ₗ⋆[ℂ] TensorPowerSucc N' k :=
  let f := TensorPowerSucc.lift N k (powMultilinear φ hφ k) fun m i n => by
    have h1 : (fun j => φ (Function.update m i.castSucc (m i.castSucc * n) j)) =
        Function.update (fun j => φ (m j)) i.castSucc (φ (m i.castSucc) * φ n) := by
      funext j
      rw [Function.apply_update (fun _ => φ) m, map_mul]
    have h2 : (fun j => φ (Function.update m i.succ (n * m i.succ) j)) =
        Function.update (fun j => φ (m j)) i.succ (φ n * φ (m i.succ)) := by
      funext j
      rw [Function.apply_update (fun _ => φ) m, map_mul]
    show ConjugateSpace.toConj (TensorPowerSucc.mk N' k (FreePower.tprod k fun j =>
        φ (Function.update m i.castSucc (m i.castSucc * n) j))) = ConjugateSpace.toConj _
    rw [h1, h2]
    exact congrArg ConjugateSpace.toConj
      (TensorPowerSucc.mk_tprod_update_mul N' k (fun j => φ (m j)) i ⟨φ n, (hN n).2 n.2⟩)
  { toFun := fun x => ConjugateSpace.toConj.symm (f x)
    map_add' := fun x y => f.map_add x y
    map_smul' := fun c x => f.map_smul c x }

/-- The value of `powMap` on the class of a pure tensor. -/
theorem powMap_mk_tprod (k : ℕ) (m : Fin (k + 1) → M) :
    powMap φ hφ hN k (TensorPowerSucc.mk N k (FreePower.tprod k m)) =
      TensorPowerSucc.mk N' k (FreePower.tprod k fun j => φ (m j)) :=
  congrArg ConjugateSpace.toConj.symm (TensorPowerSucc.lift_mk_tprod N k _ _ m)

/-- The conjugate-linear bijection of tensor powers induced by `φ`. -/
noncomputable def powEquiv (k : ℕ) : TensorPowerSucc N k ≃+ TensorPowerSucc N' k where
  toFun := powMap φ hφ hN k
  invFun := powMap φ.symm (ringEquiv_symm_smul φ hφ) (ringEquiv_symm_mem_iff φ hN) k
  map_add' := map_add _
  left_inv x := by
    induction x using TensorPowerSucc.induction_on with
    | tprod m => simp [powMap_mk_tprod]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv y := by
    induction y using TensorPowerSucc.induction_on with
    | tprod m => simp [powMap_mk_tprod]
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The bijection of tensor powers is conjugate-linear. -/
theorem powEquiv_conj_smul (k : ℕ) (c : ℂ) (x : TensorPowerSucc N k) :
    powEquiv φ hφ hN k (c • x) = conj c • powEquiv φ hφ hN k x :=
  (powMap φ hφ hN k).map_smulₛₗ c x

/-- The bijection of tensor powers sends the class of `1 ⊗ ⋯ ⊗ 1` to that of `1 ⊗ ⋯ ⊗ 1`. -/
theorem powEquiv_mk_one (k : ℕ) :
    powEquiv φ hφ hN k (TensorPowerSucc.mk N k 1) = TensorPowerSucc.mk N' k 1 := by
  have h1 : (1 : FreePower M k) = FreePower.tprod k fun _ => 1 := rfl
  have h2 : (1 : FreePower M' k) = FreePower.tprod k fun _ => 1 := rfl
  rw [h1, h2]
  refine (powMap_mk_tprod φ hφ hN k _).trans ?_
  congr 2
  funext j
  exact map_one φ

/-- The bijection of tensor powers takes `a x b` to `φ a · (image of x) · φ b`. -/
theorem powEquiv_tmul_smul (k : ℕ) (a b : M) (x : TensorPowerSucc N k) :
    powEquiv φ hφ hN k ((a ⊗ₜ[ℂ] op b) • x) =
      (φ a ⊗ₜ[ℂ] op (φ b)) • powEquiv φ hφ hN k x := by
  induction x using TensorPowerSucc.induction_on with
  | tprod m =>
    show powMap φ hφ hN k _ = _ • powMap φ hφ hN k _
    rw [TensorPowerSucc.tmul_smul_mk_tprod, powMap_mk_tprod, powMap_mk_tprod,
      TensorPowerSucc.tmul_smul_mk_tprod]
    congr 2
    funext j
    simp only [Function.apply_update (fun _ => φ), map_mul]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-! ### Enveloping rings -/

variable {P Q : Subalgebra ℂ M} {P' Q' : Subalgebra ℂ M'} (hP : ∀ x, φ x ∈ P' ↔ x ∈ P)
  (hQ : ∀ x, φ x ∈ Q' ↔ x ∈ Q)

/-- The conjugate-linear map `P → P'` given by `φ`. -/
def subalgebraMap : P →ₗ⋆[ℂ] P' where
  toFun x := ⟨φ x, (hP x).2 x.2⟩
  map_add' x y := Subtype.ext (map_add φ (x : M) y)
  map_smul' c x := Subtype.ext (hφ c x)

/-- The conjugate-linear map `Pᵐᵒᵖ → P'ᵐᵒᵖ` given by `φ`. -/
def opMap : (↥P)ᵐᵒᵖ →ₗ⋆[ℂ] (↥P')ᵐᵒᵖ where
  toFun x := op (subalgebraMap φ hφ hP (unop x))
  map_add' x y := congrArg op (map_add (subalgebraMap φ hφ hP) (unop x) (unop y))
  map_smul' c x := congrArg op ((subalgebraMap φ hφ hP).map_smulₛₗ c (unop x))

/-- The conjugate-linear map of enveloping rings given by `φ`. -/
noncomputable def envMap : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ →ₗ⋆[ℂ] ↥P' ⊗[ℂ] (↥Q')ᵐᵒᵖ :=
  TensorProduct.map (subalgebraMap φ hφ hP) (opMap φ hφ hQ)

/-- The map of enveloping rings is multiplicative. -/
theorem envMap_mul (c d : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) :
    envMap φ hφ hP hQ (c * d) = envMap φ hφ hP hQ c * envMap φ hφ hP hQ d := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | tmul p q =>
    induction d using TensorProduct.induction_on with
    | zero => simp
    | tmul p' q' =>
      have h1 : subalgebraMap φ hφ hP (p * p') =
          subalgebraMap φ hφ hP p * subalgebraMap φ hφ hP p' :=
        Subtype.ext (map_mul φ (p : M) p')
      have h2 : opMap φ hφ hQ (q * q') = opMap φ hφ hQ q * opMap φ hφ hQ q' :=
        congrArg op (Subtype.ext (map_mul φ ((unop q' : Q) : M) (unop q : Q)))
      simp only [envMap, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.map_tmul, h1, h2]
    | add x y hx hy => rw [mul_add, map_add, hx, hy, map_add, mul_add]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, add_mul]

/-- The isomorphism of enveloping rings given by `φ`. -/
noncomputable def envEquiv : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ ≃+* ↥P' ⊗[ℂ] (↥Q')ᵐᵒᵖ where
  toFun := envMap φ hφ hP hQ
  invFun := envMap φ.symm (ringEquiv_symm_smul φ hφ) (ringEquiv_symm_mem_iff φ hP)
    (ringEquiv_symm_mem_iff φ hQ)
  left_inv c := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      exact congrArg₂ (fun (a : P) (b : Q) => a ⊗ₜ[ℂ] op b)
        (Subtype.ext (φ.symm_apply_apply (p : M)))
        (Subtype.ext (φ.symm_apply_apply ((unop q : Q) : M)))
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv c := by
    induction c using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      exact congrArg₂ (fun (a : P') (b : Q') => a ⊗ₜ[ℂ] op b)
        (Subtype.ext (φ.apply_symm_apply (p : M')))
        (Subtype.ext (φ.apply_symm_apply ((unop q : Q') : M')))
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  map_mul' := envMap_mul φ hφ hP hQ
  map_add' := map_add _

/-- The bijection of tensor powers is semilinear for the isomorphism of enveloping rings. -/
theorem powEquiv_smul (k : ℕ) (c : ↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) (x : TensorPowerSucc N k) :
    powEquiv φ hφ hN k (c • x) = envEquiv φ hφ hP hQ c • powEquiv φ hφ hN k x := by
  induction c using TensorProduct.induction_on with
  | zero =>
    have h1 := zero_smul (↥P ⊗[ℂ] (↥Q)ᵐᵒᵖ) x
    have h2 := zero_smul (↥P' ⊗[ℂ] (↥Q')ᵐᵒᵖ) (powEquiv φ hφ hN k x)
    rw [h1, map_zero, map_zero, h2]
  | tmul p q => exact powEquiv_tmul_smul φ hφ hN k (p : M) ((unop q : Q) : M) x
  | add c d hc hd =>
    have h3 := add_smul c d x
    have h4 := add_smul (envEquiv φ hφ hP hQ c) (envEquiv φ hφ hP hQ d) (powEquiv φ hφ hN k x)
    rw [h3, map_add, map_add, h4, hc, hd]

end Subfactor.SemilinearTransport
