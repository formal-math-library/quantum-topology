import Canon.Lemmas.Zigzag.Elements
import Canon.Zigzag.Modules

/-!
# Elements of `P_i ⊗ₖ e_i M`

Pure tensors, coordinates, and the idempotent parts of `P_i ⊗ₖ e_i M`: its `e_i`-part is
`e ⊗ e_i M + X ⊗ e_i M`, and its `e_j`-part for `j ≠ i` is `(j | i) ⊗ e_i M`.

## Main definitions

* `ZigzagAlgebra.tmulP`: a pure tensor of `P_i ⊗ₖ e_i M`.
* `ZigzagAlgebra.coordMap`: the map to `e_i M` given by a functional on the algebra.
* `ZigzagAlgebra.mapTensor`: the linear map `P_i ⊗ₖ e_i M → P_i ⊗ₖ e_i N` of a linear map on
  `e_i`-parts.
-/

universe u

open TensorProduct

noncomputable section

namespace ZigzagAlgebra

variable {k : Type u} [Field k] {m : ℕ}

attribute [local instance] scalarModule

local instance (M : GradedModuleCatB (grading k m)) :
    IsScalarTower k (ZigzagAlgebra k m) M :=
  IsScalarTower.of_algebraMap_smul fun _ _ => rfl

local instance (M : GradedModuleCatB (grading k m)) :
    SMulCommClass (ZigzagAlgebra k m) k M :=
  SMulCommClass.symm k (ZigzagAlgebra k m) M

variable {i j : Fin m} {M N : GradedModuleCatB (grading k m)}

theorem idemPart.smul_coe (v : idemPart i M) : (e i : ZigzagAlgebra k m) • (v : M) = v := v.2

/-- The element `a • x` of `e_i M`, for `a` with `e_i a = a`. -/
def smulIdem (a : ZigzagAlgebra k m) (ha : e i * a = a) : M →ₗ[k] idemPart i M where
  toFun x := ⟨a • x, show (e i : ZigzagAlgebra k m) • a • x = a • x by rw [smul_smul, ha]⟩
  map_add' x y := Subtype.ext (smul_add a x y)
  map_smul' c x := Subtype.ext (smul_comm a c x)

@[simp]
theorem smulIdem_coe (a : ZigzagAlgebra k m) (ha : e i * a = a) (x : M) :
    (smulIdem a ha x : M) = a • x := rfl

/-- A pure tensor of `P_i ⊗ₖ e_i M`. -/
def tmulP (p : ZigzagAlgebra k m) (hp : p * e i = p) (v : idemPart i M) :
    projectiveTensorObj i M :=
  (⟨p, hp⟩ : projectiveIdeal (k := k) i) ⊗ₜ[k] v

theorem smul_tmulP (a p : ZigzagAlgebra k m) (hp : p * e i = p) (v : idemPart i M) :
    a • tmulP p hp v = tmulP (a * p) (by rw [mul_assoc, hp]) v :=
  TensorProduct.smul_tmul' a (⟨p, hp⟩ : projectiveIdeal (k := k) i) v

theorem tmulP_add (p : ZigzagAlgebra k m) (hp : p * e i = p) (v w : idemPart i M) :
    tmulP p hp (v + w) = tmulP p hp v + tmulP p hp w :=
  TensorProduct.tmul_add _ _ _

theorem tmulP_sub (p : ZigzagAlgebra k m) (hp : p * e i = p) (v w : idemPart i M) :
    tmulP p hp (v - w) = tmulP p hp v - tmulP p hp w :=
  TensorProduct.tmul_sub _ _ _

theorem tmulP_zero (p : ZigzagAlgebra k m) (hp : p * e i = p) :
    tmulP p hp (0 : idemPart i M) = 0 :=
  TensorProduct.tmul_zero _ _

theorem tmulP_zero_left (v : idemPart i M) (h : (0 : ZigzagAlgebra k m) * e i = 0) :
    tmulP 0 h v = 0 :=
  TensorProduct.zero_tmul _ _

theorem tmulP_add_left (p q : ZigzagAlgebra k m) (hp : p * e i = p) (hq : q * e i = q)
    (v : idemPart i M) :
    tmulP (p + q) (by rw [add_mul, hp, hq]) v = tmulP p hp v + tmulP q hq v :=
  TensorProduct.add_tmul (⟨p, hp⟩ : projectiveIdeal (k := k) i) ⟨q, hq⟩ v

theorem tmulP_smul_left (c : k) (p : ZigzagAlgebra k m) (hp : p * e i = p) (v : idemPart i M) :
    tmulP (c • p) (by rw [smul_mul_assoc, hp]) v = tmulP p hp (c • v) :=
  TensorProduct.smul_tmul c (⟨p, hp⟩ : projectiveIdeal (k := k) i) v

theorem tmulP_congr {p q : ZigzagAlgebra k m} (h : p = q) (hp : p * e i = p)
    (v : idemPart i M) : tmulP p hp v = tmulP q (h ▸ hp) v := by
  subst h; rfl

/-- Induction on pure tensors. -/
theorem tensor_induction {motive : projectiveTensorObj i M → Prop} (zero : motive 0)
    (tmul : ∀ p hp v, motive (tmulP p hp v))
    (add : ∀ x y, motive x → motive y → motive (x + y)) (x : projectiveTensorObj i M) :
    motive x :=
  TensorProduct.induction_on (motive := motive) x zero (fun p v => tmul p.1 p.2 v) add

@[simp]
theorem evaluationMap_tmulP (p : ZigzagAlgebra k m) (hp : p * e i = p) (v : idemPart i M) :
    evaluationMap i M (tmulP p hp v) = p • (v : M) := rfl

/-- The coordinate of `P_i ⊗ₖ e_i M` given by a functional on the algebra. -/
def coordMap (φ : ZigzagAlgebra k m →ₗ[k] k) (i : Fin m) (M : GradedModuleCatB (grading k m)) :
    projectiveTensorObj i M →ₗ[k] idemPart i M where
  toFun x := tensorCoord (φ ∘ₗ (projectiveIdeal (k := k) i).subtype.restrictScalars k)
    (show projectiveIdeal (k := k) i ⊗[k] idemPart i M from x)
  map_add' _ _ := map_add (tensorCoord _) _ _
  map_smul' c x :=
    (congrArg (tensorCoord _) (algebraMap_smul (ZigzagAlgebra k m) c
      (show projectiveIdeal (k := k) i ⊗[k] idemPart i M from x))).trans (map_smul (tensorCoord _)
          c _)

@[simp]
theorem coordMap_tmulP (φ : ZigzagAlgebra k m →ₗ[k] k) (p : ZigzagAlgebra k m)
    (hp : p * e i = p) (v : idemPart i M) : coordMap φ i M (tmulP p hp v) = φ p • v := rfl

variable (k) in
/-- The coordinate on `e_i`. -/
def idemFun (i : Fin m) : ZigzagAlgebra k m →ₗ[k] k where
  toFun a := a.idem i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k) in
/-- The coordinate on `X_i`. -/
def loopFun (i : Fin m) : ZigzagAlgebra k m →ₗ[k] k where
  toFun a := a.loop i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem idemFun_apply (i : Fin m) (a : ZigzagAlgebra k m) : idemFun k i a = a.idem i := rfl
@[simp] theorem loopFun_apply (i : Fin m) (a : ZigzagAlgebra k m) : loopFun k i a = a.loop i := rfl

/-- An element of the `e_i`-part of `P_i ⊗ₖ e_i M` is `e ⊗ v + X ⊗ w`. -/
theorem eq_tmulP_add_tmulP (x : idemPart i (projectiveTensorObj i M)) :
    (x : projectiveTensorObj i M) = tmulP (e i) (e_mul_e i) (coordMap (idemFun k i) i M x) +
      tmulP (X i) (X_mem i) (coordMap (loopFun k i) i M x) :=
  eq_idem_add_loop (show projectiveIdeal (k := k) i ⊗[k] idemPart i M from x.1) x.2

/-- An element of the `e_j`-part of `P_i ⊗ₖ e_i M` is `(j | i) ⊗ v`. -/
theorem exists_eq_tmulP_arrowVec (hji : j ≠ i) (x : idemPart j (projectiveTensorObj i M)) :
    ∃ v : idemPart i M, (x : projectiveTensorObj i M) = tmulP (arrowVec j i) (arrowVec_mul_e j i) v
        :=
  ⟨_, eq_arrow_tmul hji (show projectiveIdeal (k := k) i ⊗[k] idemPart i M from x.1) x.2⟩

/-- Distant vertices: the `e_j`-part of `P_i ⊗ₖ e_i M` is zero. -/
theorem idemPart_projectiveTensorObj_eq_zero (hji : j ≠ i)
    (h : ¬((j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j)) (x : idemPart j (projectiveTensorObj i M)) :
    x = 0 := by
  obtain ⟨v, hv⟩ := exists_eq_tmulP_arrowVec hji x
  refine Subtype.ext (hv.trans ?_)
  rw [tmulP_congr (arrowVec_eq_zero h), tmulP_zero_left]
  rfl

/-- The inclusion `v ↦ a ⊗ v` of `e_i M` in the `e_j`-part, for `e_j a = a`. -/
def insertMap (a : ZigzagAlgebra k m) (hj : e j * a = a) (hi : a * e i = a) :
    idemPart i M →ₗ[k] idemPart j (projectiveTensorObj i M) where
  toFun v := ⟨tmulP a hi v, by
    change (e j : ZigzagAlgebra k m) • tmulP a hi v = tmulP a hi v
    rw [smul_tmulP]
    exact tmulP_congr hj _ _⟩
  map_add' v w := Subtype.ext (tmulP_add a hi v w)
  map_smul' c v := Subtype.ext ((TensorProduct.tmul_smul c
    (⟨a, hi⟩ : projectiveIdeal (k := k) i) v).trans (algebraMap_smul (ZigzagAlgebra k m) c _).symm)

@[simp]
theorem insertMap_coe (a : ZigzagAlgebra k m) (hj : e j * a = a) (hi : a * e i = a)
    (v : idemPart i M) :
    (insertMap a hj hi v : projectiveTensorObj i M) = tmulP a hi v := rfl

/-- The map `P_i ⊗ₖ e_i M → P_i ⊗ₖ e_i N` of a map on `e_i`-parts. -/
def mapTensor (φ : idemPart i M →ₗ[k] idemPart i N) :
    projectiveTensorObj i M →ₗ[ZigzagAlgebra k m] projectiveTensorObj i N :=
  TensorProduct.AlgebraTensorModule.map LinearMap.id φ

@[simp]
theorem mapTensor_tmulP (φ : idemPart i M →ₗ[k] idemPart i N) (p : ZigzagAlgebra k m)
    (hp : p * e i = p) (v : idemPart i M) :
    mapTensor φ (tmulP p hp v) = tmulP p hp (φ v) := rfl

theorem tmulP_mem_deg {p : ZigzagAlgebra k m} (hp : p * e i = p) {v : idemPart i M} {a b n : ℤ}
    (hab : a + b = n) (ha : p ∈ grading k m a) (hv : (v : M) ∈ M.deg b) :
    tmulP p hp v ∈ (projectiveTensorObj i M).deg n := by
  subst hab
  exact HomogeneousModuleCat.tmul_mem_tensorPart (P := projectiveDeg i) ha hv

theorem coordMap_mem (φ : ZigzagAlgebra k m →ₗ[k] k) (d : ℤ)
    (hφ : ∀ a ≠ d, ∀ p ∈ grading k m a, φ p = 0) {x : projectiveTensorObj i M} {n : ℤ}
    (hx : x ∈ (projectiveTensorObj i M).deg n) :
    coordMap φ i M x ∈ idemDeg i M (n - d) :=
  tensorCoord_mem (fun a ha p hp => hφ a ha p.1 hp) hx

theorem mapTensor_mem (φ : idemPart i M →ₗ[k] idemPart i N) (d : ℤ)
    (hφ : ∀ n v, v ∈ idemDeg i M n → φ v ∈ idemDeg i N (n + d)) {x : projectiveTensorObj i M}
    {n n' : ℤ} (hn : n + d = n') (hx : x ∈ (projectiveTensorObj i M).deg n) :
    mapTensor φ x ∈ (projectiveTensorObj i N).deg n' := by
  subst hn
  change x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) n at hx
  change mapTensor φ x ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i N) (n + d)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, b, rfl, v, hv, w, hw, rfl⟩ := hx
    rw [add_assoc]
    exact HomogeneousModuleCat.tmul_mem_tensorPart hv (hφ b w hw)
  | zero => exact (map_zero (mapTensor φ)).symm ▸ zero_mem _
  | add x y _ _ hx hy => exact (map_add (mapTensor φ) x y).symm ▸ add_mem hx hy
  | smul c x _ hx =>
    exact ((show (projectiveIdeal (k := k) i ⊗[k] idemPart i M) →ₗ[ZigzagAlgebra k m]
      projectiveIdeal (k := k) i ⊗[k] idemPart i N from mapTensor φ).map_smul_of_tower c x).symm ▸
      Submodule.smul_mem _ c hx

end ZigzagAlgebra
