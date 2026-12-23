import Mathlib.RingTheory.HopfAlgebra.Convolution

open TensorProduct

namespace HopfAlgebra

variable {k : Type*} {H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

namespace DrinfeldCalculus

/-- `R₁₃` in `(H ⊗ H) ⊗ H`. -/
abbrev leg13 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := k)) (AlgHom.id k H) X

/-- `R₂₃` in `(H ⊗ H) ⊗ H`. -/
abbrev leg23 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H :=
  Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id k H) X

/-- `R₁₂` in `(H ⊗ H) ⊗ H`. -/
abbrev leg12 (X : H ⊗[k] H) : (H ⊗[k] H) ⊗[k] H := Algebra.TensorProduct.includeLeft (S := k) X

/-- `∑ ε(aᵢ) bᵢ`. -/
def counitL : H ⊗[k] H →ₗ[k] H := TensorProduct.lid k H ∘ₗ LinearMap.rTensor H Coalgebra.counit

/-- `∑ aᵢ ε(bᵢ)`. -/
def counitR : H ⊗[k] H →ₗ[k] H := TensorProduct.rid k H ∘ₗ LinearMap.lTensor H Coalgebra.counit

/-- `counitL (a ⊗ b) = ε(a) b`. -/
@[simp] theorem counitL_tmul (a b : H) :
    counitL (k := k) (a ⊗ₜ b) = Coalgebra.counit (R := k) a • b := by
  simp [counitL]

/-- `counitR (a ⊗ b) = ε(b) a`. -/
@[simp] theorem counitR_tmul (a b : H) :
    counitR (k := k) (a ⊗ₜ b) = Coalgebra.counit (R := k) b • a := by
  simp [counitR]

/-- `(ε ⊗ id) Δ(a) = a`. -/
theorem counitL_comul (a : H) : counitL (k := k) (Coalgebra.comul a) = a := by
  simp [counitL, Coalgebra.rTensor_counit_comul]

/-- `(id ⊗ ε) Δ(a) = a`. -/
theorem counitR_comul (a : H) : counitR (k := k) (Coalgebra.comul a) = a := by
  simp [counitR, Coalgebra.lTensor_counit_comul]

/-- `(x ⊗ y) ⊗ z ↦ ε(x) (y ⊗ z)`. -/
def contr1 : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.lid k (H ⊗[k] H) ∘ₗ LinearMap.rTensor _ Coalgebra.counit ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap

/-- `contr1 ((x ⊗ y) ⊗ z) = ε(x) (y ⊗ z)`. -/
@[simp] theorem contr1_tmul (x y z : H) :
    contr1 (k := k) ((x ⊗ₜ y) ⊗ₜ z) = Coalgebra.counit (R := k) x • (y ⊗ₜ z) := by
  simp [contr1]

/-- `contr1 (X ⊗ z) = counitL X ⊗ z`. -/
theorem contr1_tmul' (x : H ⊗[k] H) (z : H) : contr1 (x ⊗ₜ[k] z) = counitL x ⊗ₜ z := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]
  | tmul a b => simp [smul_tmul']

/-- `contr1 (X₁₃ Y₂₃) = (1 ⊗ counitL X) Y`. -/
theorem contr1_leg13_mul_leg23 (X Y : H ⊗[k] H) :
    contr1 (leg13 X * leg23 Y) = (1 ⊗ₜ counitL X) * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, tmul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d =>
      simp [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul']

/-- `contr1 ((Δ ⊗ id) X) = X`. -/
theorem contr1_map_comul (X : H ⊗[k] H) :
    contr1 (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) X) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp [contr1_tmul', counitL_comul]

/-- `(x ⊗ y) ⊗ z ↦ ε(z) (x ⊗ y)`. -/
def contr3 : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.rid k (H ⊗[k] H) ∘ₗ LinearMap.lTensor _ Coalgebra.counit

/-- `contr3 (X ⊗ z) = ε(z) X`. -/
@[simp] theorem contr3_tmul (x : H ⊗[k] H) (z : H) :
    contr3 (x ⊗ₜ[k] z) = Coalgebra.counit (R := k) z • x := by
  simp [contr3]

/-- `contr3 (X₁₃ Y₁₂) = (counitR X ⊗ 1) Y`. -/
theorem contr3_leg13_mul_leg12 (X Y : H ⊗[k] H) :
    contr3 (leg13 X * leg12 Y) = (counitR X ⊗ₜ 1) * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, add_tmul]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, smul_tmul']

/-- `contr3` of `a ⊗ X`, reassociated, is `a ⊗ counitR X`. -/
theorem contr3_assoc_symm_tmul (a : H) (x : H ⊗[k] H) :
    contr3 ((TensorProduct.assoc k H H H).symm (a ⊗ₜ x)) = a ⊗ₜ counitR x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
  | tmul c d => simp [smul_tmul']

/-- `(A ⊗ B) ⊗ C ≃ A ⊗ (B ⊗ C)` for `H`, as in `(id ⊗ Δ) R = R₁₃ R₁₂`. -/
abbrev assocH : (H ⊗[k] H) ⊗[k] H ≃ₐ[k] H ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.assoc (R := k) (S := k) (T := k) (A := H) (C := H) (D := H)

/-- The linear and the algebra associators are inverse to each other. -/
theorem assoc_assocH_symm (x : H ⊗[k] (H ⊗[k] H)) :
    TensorProduct.assoc k H H H (assocH.symm x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul c d => simp

/-- `contr3 ((id ⊗ Δ) X) = X`, after reassociating. -/
theorem contr3_map_comul (X : H ⊗[k] H) :
    contr3 (assocH.symm
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) = X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Bialgebra.comulAlgHom_apply, AlgHom.coe_id, id_eq]
    exact (contr3_assoc_symm_tmul a _).trans (by rw [counitR_comul])

variable {R : H ⊗[k] H}

/-- `1 ⊗ e = 1` forces `e = 1`. -/
theorem one_tmul_eq_one {e : H} (h : (1 : H) ⊗ₜ[k] e = 1) : e = 1 := by
  have := congrArg (counitL (k := k)) h
  simpa [Algebra.TensorProduct.one_def] using this

/-- `e ⊗ 1 = 1` forces `e = 1`. -/
theorem tmul_one_eq_one {e : H} (h : e ⊗ₜ[k] (1 : H) = 1) : e = 1 := by
  have := congrArg (counitR (k := k)) h
  simpa [Algebra.TensorProduct.one_def] using this

/-- `(x ⊗ y) ⊗ z ↦ S(x) y ⊗ z`. -/
def contrS : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  LinearMap.rTensor H (LinearMap.mul' k H ∘ₗ LinearMap.rTensor H (antipode k))

/-- `contrS (X₁₃ Y₂₃) = (S ⊗ id)(X) Y`. -/
theorem contrS_leg13_mul_leg23 (X Y : H ⊗[k] H) :
    contrS (leg13 X * leg23 Y) = LinearMap.rTensor H (antipode k) X * Y := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul c d => simp [contrS, Algebra.TensorProduct.tmul_mul_tmul]

/-- `contrS ((Δ ⊗ id) X) = 1 ⊗ counitL X`. -/
theorem contrS_map_comul (X : H ⊗[k] H) :
    contrS (Algebra.TensorProduct.map (Bialgebra.comulAlgHom k H) (AlgHom.id k H) X) =
      1 ⊗ₜ counitL X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, tmul_add, hy]
  | tmul a b =>
    simp [contrS, HopfAlgebra.mul_antipode_rTensor_comul_apply, Algebra.algebraMap_eq_smul_one,
      smul_tmul']

/-- `(S ⊗ S)(x)`. -/
abbrev mapSS (x : H ⊗[k] H) : H ⊗[k] H := TensorProduct.map (antipode k) (antipode k) x

/-- `S ⊗ S` reverses products in `H ⊗ H`. -/
theorem mapSS_mul (x y : H ⊗[k] H) : mapSS (x * y) = mapSS y * mapSS x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx', mul_add]
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy', add_mul]
    | tmul c d => simp [Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

/-- `(x ⊗ y) ⊗ z ↦ S(x) ⊗ y S(z)`. -/
def contrT : (H ⊗[k] H) ⊗[k] H →ₗ[k] H ⊗[k] H :=
  TensorProduct.map (antipode k) (LinearMap.mul' k H ∘ₗ LinearMap.lTensor H (antipode k)) ∘ₗ
    (TensorProduct.assoc k H H H).toLinearMap

/-- `contrT (X₁₃ Y₁₂) = (S ⊗ id)(Y) (S ⊗ S)(X)`. -/
theorem contrT_leg13_mul_leg12 (X Y : H ⊗[k] H) :
    contrT (leg13 X * leg12 Y) = LinearMap.rTensor H (antipode k) Y * mapSS X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy, mul_add]
  | tmul a b =>
    induction Y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy, add_mul]
    | tmul c d =>
      simp [contrT, Algebra.TensorProduct.tmul_mul_tmul, antipode_mul_antidistrib]

/-- `contrT ((id ⊗ Δ) X) = S(counitR X) ⊗ 1`, after reassociating. -/
theorem contrT_map_comul (X : H ⊗[k] H) :
    contrT (assocH.symm
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.comulAlgHom k H) X)) =
      antipode k (counitR X) ⊗ₜ 1 := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_tmul]
  | tmul a b =>
    simp [contrT, assoc_assocH_symm, HopfAlgebra.mul_antipode_lTensor_comul_apply,
      Algebra.algebraMap_eq_smul_one,
      smul_tmul']

/-- `ε ⊗ id` is multiplicative. -/
theorem counitL_mul (x y : H ⊗[k] H) : counitL (k := k) (x * y) = counitL x * counitL y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' => simp only [add_mul, map_add, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [mul_add, map_add, hy, hy']
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, counitL_tmul, counitL_tmul, counitL_tmul,
        ← Bialgebra.counitAlgHom_apply, map_mul, Bialgebra.counitAlgHom_apply,
        Bialgebra.counitAlgHom_apply, smul_mul_smul_comm]

/-- `(ε ⊗ id) ∘ τ = id ⊗ ε`. -/
theorem counitL_comm (x : H ⊗[k] H) :
    counitL (k := k) (TensorProduct.comm k H H x) = counitR x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a b => simp

end DrinfeldCalculus

end HopfAlgebra
