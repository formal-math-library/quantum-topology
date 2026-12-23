import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Basis.Defs

open TensorProduct

noncomputable section

namespace SweedlerTriangularModel

/-- An element `a + b g + c x + d gx` of Sweedler's algebra `H₄` over `ℚ`. -/
@[ext]
structure H4 where
  /-- coefficient of `1` -/
  a : ℚ
  /-- coefficient of `g` -/
  b : ℚ
  /-- coefficient of `x` -/
  c : ℚ
  /-- coefficient of `gx` -/
  d : ℚ

namespace H4

instance : Zero H4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One H4 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add H4 := ⟨fun p q => ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩⟩
instance : Neg H4 := ⟨fun p => ⟨-p.a, -p.b, -p.c, -p.d⟩⟩
instance : Sub H4 := ⟨fun p q => ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩⟩
instance : SMul ℚ H4 := ⟨fun r p => ⟨r * p.a, r * p.b, r * p.c, r * p.d⟩⟩
instance : Mul H4 := ⟨fun p q => ⟨p.a * q.a + p.b * q.b, p.a * q.b + p.b * q.a,
  p.a * q.c + p.c * q.a + p.b * q.d - p.d * q.b, p.a * q.d + p.d * q.a + p.b * q.c - p.c * q.b⟩⟩

theorem zero_def : (0 : H4) = ⟨0, 0, 0, 0⟩ := rfl
theorem one_def : (1 : H4) = ⟨1, 0, 0, 0⟩ := rfl
theorem add_def (p q : H4) : p + q = ⟨p.a + q.a, p.b + q.b, p.c + q.c, p.d + q.d⟩ := rfl
theorem neg_def (p : H4) : -p = ⟨-p.a, -p.b, -p.c, -p.d⟩ := rfl
theorem sub_def (p q : H4) : p - q = ⟨p.a - q.a, p.b - q.b, p.c - q.c, p.d - q.d⟩ := rfl
theorem smul_def (r : ℚ) (p : H4) : r • p = ⟨r * p.a, r * p.b, r * p.c, r * p.d⟩ := rfl
theorem mul_def (p q : H4) : p * q = ⟨p.a * q.a + p.b * q.b, p.a * q.b + p.b * q.a,
    p.a * q.c + p.c * q.a + p.b * q.d - p.d * q.b,
    p.a * q.d + p.d * q.a + p.b * q.c - p.c * q.b⟩ := rfl

instance : AddCommGroup H4 where
  add_assoc p q r := by ext <;> simp [add_def] <;> ring
  zero_add p := by ext <;> simp [add_def, zero_def]
  add_zero p := by ext <;> simp [add_def, zero_def]
  add_comm p q := by ext <;> simp [add_def] <;> ring
  neg_add_cancel p := by ext <;> simp [add_def, neg_def, zero_def]
  sub_eq_add_neg p q := by ext <;> simp [add_def, neg_def, sub_def] <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℚ H4 where
  one_smul p := by ext <;> simp [smul_def]
  mul_smul r s p := by ext <;> simp [smul_def] <;> ring
  smul_zero r := by ext <;> simp [smul_def, zero_def]
  smul_add r p q := by ext <;> simp [smul_def, add_def] <;> ring
  add_smul r s p := by ext <;> simp [smul_def, add_def] <;> ring
  zero_smul p := by ext <;> simp [smul_def, zero_def]

instance : Ring H4 where
  __ := (inferInstance : AddCommGroup H4)
  mul_assoc p q r := by ext <;> simp [mul_def] <;> ring
  one_mul p := by ext <;> simp [mul_def, one_def]
  mul_one p := by ext <;> simp [mul_def, one_def]
  zero_mul p := by ext <;> simp [mul_def, zero_def]
  mul_zero p := by ext <;> simp [mul_def, zero_def]
  left_distrib p q r := by ext <;> simp [mul_def, add_def] <;> ring
  right_distrib p q r := by ext <;> simp [mul_def, add_def] <;> ring

instance : Algebra ℚ H4 := Algebra.ofModule
  (fun r p q => by ext <;> simp [smul_def, mul_def] <;> ring)
  (fun r p q => by ext <;> simp [smul_def, mul_def] <;> ring)

/-- The grouplike generator `g`. -/
def G : H4 := ⟨0, 1, 0, 0⟩
/-- The skew-primitive generator `x`. -/
def X : H4 := ⟨0, 0, 1, 0⟩
/-- The basis element `gx`. -/
def GX : H4 := ⟨0, 0, 0, 1⟩

@[simp] theorem G_mul_G : G * G = 1 := by ext <;> simp [mul_def, G, one_def]
@[simp] theorem G_mul_X : G * X = GX := by ext <;> simp [mul_def, G, X, GX]
@[simp] theorem G_mul_GX : G * GX = X := by ext <;> simp [mul_def, G, X, GX]
@[simp] theorem X_mul_G : X * G = -GX := by ext <;> simp [mul_def, G, X, GX, neg_def]
@[simp] theorem X_mul_X : X * X = 0 := by ext <;> simp [mul_def, X, zero_def]
@[simp] theorem X_mul_GX : X * GX = 0 := by ext <;> simp [mul_def, X, GX, zero_def]
@[simp] theorem GX_mul_G : GX * G = -X := by ext <;> simp [mul_def, G, X, GX, neg_def]
@[simp] theorem GX_mul_X : GX * X = 0 := by ext <;> simp [mul_def, X, GX, zero_def]
@[simp] theorem GX_mul_GX : GX * GX = 0 := by ext <;> simp [mul_def, GX, zero_def]

theorem eq_sum (p : H4) : p = p.a • (1 : H4) + p.b • G + p.c • X + p.d • GX := by
  ext <;> simp [smul_def, add_def, one_def, G, X, GX]

/-- `H₄` is not commutative: `g x ≠ x g`. -/
theorem G_mul_X_ne : G * X ≠ X * G := by
  intro h
  have := congrArg H4.d h
  simp [mul_def, G, X] at this
  norm_num at this

/-- Linear maps out of `H₄` agree when they agree on the basis `1, g, x, gx`. -/
theorem lhom_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f f' : H4 →ₗ[ℚ] M}
    (h1 : f 1 = f' 1) (hG : f G = f' G) (hX : f X = f' X) (hGX : f GX = f' GX) : f = f' := by
  ext p
  rw [eq_sum p]
  simp only [map_add, map_smul, h1, hG, hX, hGX]

/-- The comultiplication: `Δ(g) = g ⊗ g`, `Δ(x) = x ⊗ g + 1 ⊗ x`, `Δ(gx) = gx ⊗ 1 + g ⊗ gx`. -/
def comulL : H4 →ₗ[ℚ] H4 ⊗[ℚ] H4 where
  toFun p := p.a • ((1 : H4) ⊗ₜ (1 : H4)) + p.b • (G ⊗ₜ G) + p.c • (X ⊗ₜ G + 1 ⊗ₜ X) +
    p.d • (GX ⊗ₜ 1 + G ⊗ₜ GX)
  map_add' p q := by simp only [add_def, add_smul]; abel
  map_smul' r p := by simp only [smul_def, mul_smul, smul_add, RingHom.id_apply]

/-- The counit `ε(a + b g + c x + d gx) = a + b`. -/
def counitL : H4 →ₗ[ℚ] ℚ where
  toFun p := p.a + p.b
  map_add' p q := by simp only [add_def]; ring
  map_smul' r p := by simp only [smul_def, smul_eq_mul, RingHom.id_apply]; ring

/-- The antipode: `S(g) = g`, `S(x) = gx`, `S(gx) = -x`. -/
def antipodeL : H4 →ₗ[ℚ] H4 where
  toFun p := ⟨p.a, p.b, -p.d, p.c⟩
  map_add' p q := by ext <;> simp [add_def]; ring
  map_smul' r p := by ext <;> simp [smul_def]

/-- The inverse antipode: `S⁻¹(g) = g`, `S⁻¹(x) = -gx`, `S⁻¹(gx) = x`. -/
def antipodeInvL : H4 →ₗ[ℚ] H4 where
  toFun p := ⟨p.a, p.b, p.d, -p.c⟩
  map_add' p q := by ext <;> simp [add_def]; ring
  map_smul' r p := by ext <;> simp [smul_def]

@[simp] theorem comulL_one : comulL 1 = (1 : H4) ⊗ₜ (1 : H4) := by
  simp [comulL, one_def]
@[simp] theorem comulL_G : comulL G = G ⊗ₜ G := by simp [comulL, G]
@[simp] theorem comulL_X : comulL X = X ⊗ₜ G + 1 ⊗ₜ X := by simp [comulL, X]
@[simp] theorem comulL_GX : comulL GX = GX ⊗ₜ 1 + G ⊗ₜ GX := by simp [comulL, GX]

@[simp] theorem counitL_one : counitL 1 = 1 := by simp [counitL, one_def]
@[simp] theorem counitL_G : counitL G = 1 := by simp [counitL, G]
@[simp] theorem counitL_X : counitL X = 0 := by simp [counitL, X]
@[simp] theorem counitL_GX : counitL GX = 0 := by simp [counitL, GX]

@[simp] theorem antipodeL_one : antipodeL 1 = 1 := by ext <;> simp [antipodeL, one_def]
@[simp] theorem antipodeL_G : antipodeL G = G := by ext <;> simp [antipodeL, G]
@[simp] theorem antipodeL_X : antipodeL X = GX := by ext <;> simp [antipodeL, X, GX]
@[simp] theorem antipodeL_GX : antipodeL GX = -X := by
  ext <;> simp [antipodeL, X, GX, neg_def]

@[simp] theorem antipodeInvL_one : antipodeInvL 1 = 1 := by
  ext <;> simp [antipodeInvL, one_def]
@[simp] theorem antipodeInvL_G : antipodeInvL G = G := by ext <;> simp [antipodeInvL, G]
@[simp] theorem antipodeInvL_X : antipodeInvL X = -GX := by
  ext <;> simp [antipodeInvL, X, GX, neg_def]
@[simp] theorem antipodeInvL_GX : antipodeInvL GX = X := by
  ext <;> simp [antipodeInvL, X, GX]

instance : Coalgebra ℚ H4 where
  comul := comulL
  counit := counitL
  coassoc := lhom_ext (by simp) (by simp) (by simp [add_tmul, tmul_add]; abel)
    (by simp [add_tmul, tmul_add]; abel)
  rTensor_counit_comp_comul := lhom_ext (by simp) (by simp) (by simp) (by simp)
  lTensor_counit_comp_comul := lhom_ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem comul_eq : Coalgebra.comul (R := ℚ) (A := H4) = comulL := rfl
@[simp] theorem counit_eq : Coalgebra.counit (R := ℚ) (A := H4) = counitL := rfl

theorem counitL_mul (p q : H4) : counitL (p * q) = counitL p * counitL q := by
  simp [counitL, mul_def]; ring

theorem comulL_mul (p q : H4) : comulL (p * q) = comulL p * comulL q := by
  have key : (LinearMap.mul ℚ H4).compr₂ comulL =
      (LinearMap.mul ℚ (H4 ⊗[ℚ] H4)).compl₁₂ comulL comulL := by
    refine lhom_ext ?_ ?_ ?_ ?_ <;> refine lhom_ext ?_ ?_ ?_ ?_
    all_goals simp [mul_add, Algebra.TensorProduct.tmul_mul_tmul, neg_tmul, tmul_neg,
      ← Algebra.TensorProduct.one_def]
    all_goals abel
  exact congrArg (fun f => f p q) key

instance : Bialgebra ℚ H4 := Bialgebra.mk' ℚ H4 (by simp) (fun {p q} => counitL_mul p q)
  (by simp [Algebra.TensorProduct.one_def]) (fun {p q} => comulL_mul p q)

instance : HopfAlgebra ℚ H4 where
  antipode := antipodeL
  mul_antipode_rTensor_comul := lhom_ext (by simp) (by simp) (by simp) (by simp)
  mul_antipode_lTensor_comul := lhom_ext (by simp) (by simp) (by simp) (by simp)

@[simp] theorem antipode_eq : HopfAlgebra.antipode ℚ (A := H4) = antipodeL := rfl

/-- EGNO Example 8.3.7:
`R_α = ½(1⊗1 + 1⊗g + g⊗1 − g⊗g) + (α/2)(x⊗x + x⊗gx − gx⊗x + gx⊗gx)`. -/
def rMatrix (α : ℚ) : H4 ⊗[ℚ] H4 :=
  (1 / 2 : ℚ) • ((1 : H4) ⊗ₜ (1 : H4) + (1 : H4) ⊗ₜ G + G ⊗ₜ (1 : H4) - G ⊗ₜ G) +
    (α / 2) • (X ⊗ₜ X + X ⊗ₜ GX - GX ⊗ₜ X + GX ⊗ₜ GX)

/-- `R₂₁` for `R_α`. -/
def rMatrix21 (α : ℚ) : H4 ⊗[ℚ] H4 :=
  (1 / 2 : ℚ) • ((1 : H4) ⊗ₜ (1 : H4) + G ⊗ₜ (1 : H4) + (1 : H4) ⊗ₜ G - G ⊗ₜ G) +
    (α / 2) • (X ⊗ₜ X + GX ⊗ₜ X - X ⊗ₜ GX + GX ⊗ₜ GX)

theorem comm_rMatrix (α : ℚ) : TensorProduct.comm ℚ H4 H4 (rMatrix α) = rMatrix21 α := by
  simp only [rMatrix, rMatrix21, map_add, map_sub, map_smul, comm_tmul]

theorem comm_rMatrix21 (α : ℚ) : TensorProduct.comm ℚ H4 H4 (rMatrix21 α) = rMatrix α := by
  rw [← comm_rMatrix, TensorProduct.comm_comm]

theorem rMatrix_mul_rMatrix21 (α : ℚ) : rMatrix α * rMatrix21 α = 1 := by
  simp only [rMatrix, rMatrix21, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, G_mul_G, G_mul_X, G_mul_GX, X_mul_G,
    X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X, GX_mul_GX, neg_tmul, tmul_neg, tmul_zero,
    Algebra.TensorProduct.one_def]
  module

theorem rMatrix21_mul_rMatrix (α : ℚ) : rMatrix21 α * rMatrix α = 1 := by
  simp only [rMatrix, rMatrix21, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, G_mul_G, G_mul_X, G_mul_GX, X_mul_G,
    X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X, GX_mul_GX, neg_tmul, tmul_neg, tmul_zero,
    Algebra.TensorProduct.one_def]
  module

theorem comul_op_rMatrix (α : ℚ) (h : H4) :
    TensorProduct.comm ℚ H4 H4 (Coalgebra.comul h) * rMatrix α = rMatrix α * Coalgebra.comul h := by
  have key : LinearMap.mulRight ℚ (rMatrix α) ∘ₗ
      (TensorProduct.comm ℚ H4 H4).toLinearMap ∘ₗ comulL =
      LinearMap.mulLeft ℚ (rMatrix α) ∘ₗ comulL := by
    refine lhom_ext ?_ ?_ ?_ ?_ <;>
      simp only [rMatrix, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.mulRight_apply,
        LinearMap.mulLeft_apply, comulL_one, comulL_G, comulL_X, comulL_GX, map_add, comm_tmul,
        add_mul, mul_add, sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, G_mul_G, G_mul_X, G_mul_GX,
        X_mul_G, X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X, GX_mul_GX, neg_tmul, tmul_neg,
        zero_tmul, tmul_zero] <;>
      module
  exact LinearMap.congr_fun key h

theorem comul_left_rMatrix (α : ℚ) :
    Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ H4) (AlgHom.id ℚ H4) (rMatrix α) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
        (rMatrix α) *
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4)
        (rMatrix α) := by
  simp only [rMatrix, map_add, map_sub, map_smul, Algebra.TensorProduct.map_tmul,
    Bialgebra.comulAlgHom_apply, comul_eq, comulL_one, comulL_G, comulL_X, comulL_GX,
    AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply,
    Algebra.TensorProduct.includeRight_apply, add_mul, mul_add, sub_mul, mul_sub,
    smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, G_mul_G, G_mul_X,
    G_mul_GX, X_mul_G, X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X, GX_mul_GX, tmul_neg,
    tmul_zero, add_tmul]
  module

theorem comul_right_rMatrix (α : ℚ) :
    (Algebra.TensorProduct.assoc (R := ℚ) (S := ℚ) (T := ℚ) (A := H4) (C := H4)
      (D := H4)).symm (Algebra.TensorProduct.map (AlgHom.id ℚ H4)
        (Bialgebra.comulAlgHom ℚ H4) (rMatrix α)) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
        (rMatrix α) * Algebra.TensorProduct.includeLeft (S := ℚ) (rMatrix α) := by
  simp only [rMatrix, map_add, map_sub, map_smul, Algebra.TensorProduct.map_tmul,
    Bialgebra.comulAlgHom_apply, comul_eq, comulL_one, comulL_G, comulL_X, comulL_GX,
    AlgHom.id_apply, Algebra.TensorProduct.includeLeft_apply, tmul_add,
    Algebra.TensorProduct.assoc_symm_tmul, add_mul, mul_add, sub_mul, mul_sub,
    smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, G_mul_G, G_mul_X,
    G_mul_GX, X_mul_G, X_mul_X, X_mul_GX, GX_mul_G, GX_mul_X, GX_mul_GX, neg_tmul,
    zero_tmul]
  module

/-- The flip of `H₄ ⊗ H₄` as an algebra map is the flip as a linear map. -/
theorem algComm_apply (x : H4 ⊗[ℚ] H4) :
    Algebra.TensorProduct.comm ℚ H4 H4 x = TensorProduct.comm ℚ H4 H4 x := rfl

/-- `(τ ⊗ id) R₁₃ = R₂₃`. -/
theorem map_comm_map_includeLeft (x : H4 ⊗[ℚ] H4) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.comm ℚ H4 H4).toAlgHom (AlgHom.id ℚ H4)
        (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
          x) =
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- `(τ ⊗ id) R₂₃ = R₁₃`. -/
theorem map_comm_map_includeRight (x : H4 ⊗[ℚ] H4) :
    Algebra.TensorProduct.map (Algebra.TensorProduct.comm ℚ H4 H4).toAlgHom (AlgHom.id ℚ H4)
        (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4) x) =
      Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
        x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- `R₁₂ (Δ ⊗ id)(x) = (Δᵒᵖ ⊗ id)(x) R₁₂` for `R = R_α`. -/
theorem includeLeft_mul_map_comul (α : ℚ) (x : H4 ⊗[ℚ] H4) :
    Algebra.TensorProduct.includeLeft (S := ℚ) (rMatrix α) *
        Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ H4) (AlgHom.id ℚ H4) x =
      Algebra.TensorProduct.map (Algebra.TensorProduct.comm ℚ H4 H4).toAlgHom (AlgHom.id ℚ H4)
          (Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℚ H4) (AlgHom.id ℚ H4) x) *
        Algebra.TensorProduct.includeLeft (S := ℚ) (rMatrix α) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Bialgebra.comulAlgHom_apply,
      AlgHom.id_apply]
    rw [← comul_op_rMatrix α a]
    rfl
  | add x y hx hy => rw [map_add, mul_add, hx, hy, map_add, add_mul]

/-- The quantum Yang–Baxter equation `R₁₂ R₁₃ R₂₃ = R₂₃ R₁₃ R₁₂` for `R = R_α`. -/
theorem yangBaxter_rMatrix (α : ℚ) :
    Algebra.TensorProduct.includeLeft (S := ℚ) (rMatrix α) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
          (rMatrix α) *
        Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4)
          (rMatrix α) =
      Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4) (rMatrix α) *
        Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft (S := ℚ)) (AlgHom.id ℚ H4)
          (rMatrix α) *
        Algebra.TensorProduct.includeLeft (S := ℚ) (rMatrix α) := by
  rw [mul_assoc, ← comul_left_rMatrix, includeLeft_mul_map_comul, comul_left_rMatrix, map_mul,
    map_comm_map_includeLeft, map_comm_map_includeRight]

/-- `assoc ((1 ⊗ a) ⊗ b) = 1 ⊗ (a ⊗ b)`: the leg `x₂₃` read in `H₄ ⊗ (H₄ ⊗ H₄)`. -/
theorem assoc_map_includeRight (x : H4 ⊗[ℚ] H4) :
    Algebra.TensorProduct.assoc ℚ ℚ ℚ H4 H4 H4
        (Algebra.TensorProduct.map Algebra.TensorProduct.includeRight (AlgHom.id ℚ H4) x) =
      Algebra.TensorProduct.includeRight x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Algebra.TensorProduct.assoc_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

/-- The coordinate pairing `p ⊗ q ↦ p_x q_gx` (the `x ⊗ gx` coordinate). -/
def pairXGX : H4 ⊗[ℚ] H4 →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun p q => p.c * q.d)
    (fun p p' q => by simp [add_def]; ring) (fun r p q => by simp [smul_def]; ring)
    (fun p q q' => by simp [add_def]; ring) (fun r p q => by simp [smul_def]; ring))

/-- `R₁` is neither symmetric nor an involution: the `x ⊗ gx` coordinates of `R₁`, `(R₁)₂₁`,
`R₁²` and `1 ⊗ 1` are `½`, `-½`, `1` and `0`. -/
theorem rMatrix_one_asymm : rMatrix21 1 ≠ rMatrix 1 ∧ rMatrix 1 * rMatrix 1 ≠ 1 := by
  constructor
  · intro h
    have := congrArg pairXGX h
    simp [pairXGX, rMatrix, rMatrix21, G, X, GX, one_def] at this
    norm_num at this
  · intro h
    have := congrArg pairXGX h
    simp only [rMatrix, add_mul, mul_add, sub_mul, mul_sub, smul_mul_smul_comm,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Algebra.TensorProduct.one_def,
      map_add, map_sub, map_smul, pairXGX, TensorProduct.lift.tmul, LinearMap.mk₂_apply, G, X, GX,
      one_def, mul_def] at this
    norm_num at this

theorem antipodeL_antipodeInvL (p : H4) : antipodeL (antipodeInvL p) = p := by
  ext <;> simp [antipodeL, antipodeInvL]

theorem antipodeInvL_antipodeL (p : H4) : antipodeInvL (antipodeL p) = p := by
  ext <;> simp [antipodeL, antipodeInvL]

theorem antipodeL_bijective : Function.Bijective antipodeL :=
  Function.bijective_iff_has_inverse.mpr ⟨antipodeInvL, antipodeInvL_antipodeL,
    antipodeL_antipodeInvL⟩

theorem antipodeInvL_bijective : Function.Bijective antipodeInvL :=
  Function.bijective_iff_has_inverse.mpr ⟨antipodeL, antipodeL_antipodeInvL,
    antipodeInvL_antipodeL⟩

/-- The opposite coproduct `Δᵒᵖ = τ ∘ Δ` of `H₄`. -/
def comulOpL : H4 →ₗ[ℚ] H4 ⊗[ℚ] H4 := (TensorProduct.comm ℚ H4 H4).toLinearMap ∘ₗ comulL

@[simp] theorem comulOpL_apply (p : H4) :
    comulOpL p = TensorProduct.comm ℚ H4 H4 (comulL p) := rfl

/-- The coordinate pairing `p ⊗ q ↦ p_x q_g` (the `x ⊗ g` coordinate). -/
def pairXG : H4 ⊗[ℚ] H4 →ₗ[ℚ] ℚ :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun p q => p.c * q.b)
    (fun p p' q => by simp [add_def]; ring) (fun r p q => by simp [smul_def]; ring)
    (fun p q q' => by simp [add_def]; ring) (fun r p q => by simp [smul_def]; ring))

/-- `H₄` is not cocommutative: `Δᵒᵖ(x) = g ⊗ x + x ⊗ 1 ≠ x ⊗ g + 1 ⊗ x = Δ(x)` (the `x ⊗ g`
coordinates are `0` and `1`). -/
theorem comulOpL_X_ne : comulOpL X ≠ comulL X := by
  intro h
  rw [comulOpL_apply, comulL_X] at h
  have := congrArg pairXG h
  simp [pairXG, G, X, one_def] at this

theorem comulOp_coassoc :
    TensorProduct.assoc ℚ H4 H4 H4 ∘ₗ comulOpL.rTensor H4 ∘ₗ comulOpL =
      comulOpL.lTensor H4 ∘ₗ comulOpL :=
  lhom_ext (by simp) (by simp) (by simp [add_tmul, tmul_add]; abel)
    (by simp [add_tmul, tmul_add]; abel)

theorem comulOp_rTensor_counit :
    counitL.rTensor H4 ∘ₗ comulOpL = TensorProduct.mk ℚ ℚ H4 1 :=
  lhom_ext (by simp) (by simp) (by simp) (by simp)

theorem comulOp_lTensor_counit :
    counitL.lTensor H4 ∘ₗ comulOpL = (TensorProduct.mk ℚ H4 ℚ).flip 1 :=
  lhom_ext (by simp) (by simp) (by simp) (by simp)

theorem comulOpL_mul (p q : H4) : comulOpL (p * q) = comulOpL p * comulOpL q := by
  rw [comulOpL_apply, comulL_mul, ← algComm_apply, map_mul]
  rfl

theorem comulOp_mul_antipodeInv_rTensor :
    LinearMap.mul' ℚ H4 ∘ₗ antipodeInvL.rTensor H4 ∘ₗ comulOpL =
      Algebra.linearMap ℚ H4 ∘ₗ counitL :=
  lhom_ext (by simp) (by simp) (by simp) (by simp)

theorem comulOp_mul_antipodeInv_lTensor :
    LinearMap.mul' ℚ H4 ∘ₗ antipodeInvL.lTensor H4 ∘ₗ comulOpL =
      Algebra.linearMap ℚ H4 ∘ₗ counitL :=
  lhom_ext (by simp) (by simp) (by simp) (by simp)

/-- The co-opposite coalgebra structure of `H₄` (not an instance). -/
@[reducible] def copCoalgebra : Coalgebra ℚ H4 where
  comul := comulOpL
  counit := counitL
  coassoc := comulOp_coassoc
  rTensor_counit_comp_comul := comulOp_rTensor_counit
  lTensor_counit_comp_comul := comulOp_lTensor_counit

/-- The co-opposite bialgebra structure of `H₄` (not an instance). -/
@[reducible] def copBialgebra : Bialgebra ℚ H4 :=
  @Bialgebra.mk' ℚ H4 _ _ _ copCoalgebra counitL_one (fun {p q} => counitL_mul p q)
    (by change TensorProduct.comm ℚ H4 H4 (comulL 1) = 1
        simp [Algebra.TensorProduct.one_def]) (fun {p q} => comulOpL_mul p q)

/-- The co-opposite Hopf algebra structure `H₄^cop` (not an instance): antipode `S⁻¹`. -/
@[reducible] def copHopf : HopfAlgebra ℚ H4 :=
  { copBialgebra with
    antipode := antipodeInvL
    mul_antipode_rTensor_comul := comulOp_mul_antipodeInv_rTensor
    mul_antipode_lTensor_comul := comulOp_mul_antipodeInv_lTensor }

/-- The coordinates `H₄ ≃ ℚ⁴` in the basis `1, g, x, gx`. -/
def equivFun : H4 ≃ₗ[ℚ] (Fin 4 → ℚ) where
  toFun p := ![p.a, p.b, p.c, p.d]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  map_add' p q := by ext i; fin_cases i <;> simp [add_def]
  map_smul' r p := by ext i; fin_cases i <;> simp [smul_def]
  left_inv p := by ext <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

/-- The basis `1, g, x, gx` of `H₄`. -/
def basis : Module.Basis (Fin 4) ℚ H4 := Module.Basis.ofEquivFun equivFun

end H4

end SweedlerTriangularModel
