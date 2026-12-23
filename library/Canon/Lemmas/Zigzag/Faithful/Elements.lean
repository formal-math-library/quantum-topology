/-
The elements of `P_i ⊗ e_i M` over the zigzag algebra, in coordinates.
-/
import Canon.Zigzag.Modules

/-!
# The parts of `P_i ⊗ e_i M`

The part `e_i P_i` is spanned by `e_i` and the loop `X_i`, and for `v ≠ i` the part `e_v P_i` is
spanned by the arrow `(v | i)`. So an element of `e_i (P_i ⊗ e_i M)` is `e_i ⊗ x + X_i ⊗ y` and an
element of `e_v (P_i ⊗ e_i M)` is `(v | i) ⊗ x`, with `x`, `y` unique and homogeneous in the
degrees left by `0`, `2` and `1`.

## Main definitions

* `ZigzagAlgebra.arrowVec`: the arrow `(v | i)` as an element, zero unless `v`, `i` are neighbours.
* `ZigzagAlgebra.tensorCoord`: the coordinate of `P_i ⊗ e_i M` along a functional on `P_i`.
-/

universe u

open CategoryTheory TensorProduct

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

/-- The idempotents are idempotent. -/
theorem e_mul_e (v : Fin m) : (e v : ZigzagAlgebra k m) * e v = e v := by
  ext <;> simp [e, arrowAt, Pi.single_apply]

/-- The arrow `(v | i)`, zero when `v` and `i` are no neighbours. -/
def arrowVec (v i : Fin m) : ZigzagAlgebra k m :=
  ⟨0, fun p => if p.1 = (v, i) then 1 else 0, 0⟩

theorem arrowVec_mem_grading (v i : Fin m) : (arrowVec v i : ZigzagAlgebra k m) ∈ grading k m 1 :=
  ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩

theorem X_mem_grading (i : Fin m) : (X i : ZigzagAlgebra k m) ∈ grading k m 2 :=
  ⟨fun _ => rfl, fun _ => rfl, fun h => absurd rfl h⟩

/-- The loop `X_i` is fixed by `e_i` on the left. -/
theorem e_mul_X (i : Fin m) : (e i : ZigzagAlgebra k m) * X i = X i := by
  ext <;> simp [e, X, arrowAt, Pi.single_apply]

/-- The arrow `(v | i)` starts at `i`. -/
theorem arrowVec_mul_e (v i : Fin m) :
    (arrowVec v i : ZigzagAlgebra k m) * e i = arrowVec v i := by
  ext <;> simp [arrowVec, e, arrowAt, Pi.single_apply, ite_and]
  exact fun h hp => h (congrArg Prod.snd hp)

/-- The arrow `(v | i)` ends at `v`. -/
theorem e_mul_arrowVec (v i : Fin m) :
    (e v : ZigzagAlgebra k m) * arrowVec v i = arrowVec v i := by
  ext <;> simp [arrowVec, e, arrowAt, Pi.single_apply, ite_and]
  rename_i p
  split_ifs with h1 h2 <;> simp_all

/-- An arrow followed by the opposite one is the loop. -/
theorem arrowVec_mul_arrowVec {v i : Fin m} (h : (v : ℕ) + 1 = i ∨ (i : ℕ) + 1 = v) :
    (arrowVec v i : ZigzagAlgebra k m) * arrowVec i v = X v := by
  ext x
  · simp [arrowVec, X]
  · simp [arrowVec, X]
  · simp only [mul_loop, arrowVec, Pi.zero_apply, mul_zero, add_zero, zero_add, X]
    by_cases hx : x = v
    · subst hx
      rw [Finset.sum_eq_single i]
      · simp [arrowAt, h, h.symm]
      · intro j _ hj
        simp [arrowAt, hj]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hx]
      · intro j _
        simp [arrowAt, hx]

/-- The element `e_i` of `P_i`. -/
def idemVec (i : Fin m) : projectiveIdeal (k := k) i := ⟨e i, e_mul_e i⟩

/-- The element `X_i` of `P_i`. -/
def loopVec (i : Fin m) : projectiveIdeal (k := k) i :=
  ⟨X i, show X i * e i = X i by ext <;> simp [e, X, arrowAt, Pi.single_apply]⟩

/-- The arrow `(v | i)` as an element of `P_i`. -/
def arrowIdealVec (v i : Fin m) : projectiveIdeal (k := k) i := ⟨arrowVec v i, arrowVec_mul_e v i⟩

/-- The coordinate on `e_i` of an element of `P_i`. -/
def idemCoord (i : Fin m) : projectiveIdeal (k := k) i →ₗ[k] k where
  toFun a := (a : ZigzagAlgebra k m).idem i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate on `X_i` of an element of `P_i`. -/
def loopCoord (i : Fin m) : projectiveIdeal (k := k) i →ₗ[k] k where
  toFun a := (a : ZigzagAlgebra k m).loop i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate on `(v | i)` of an element of `P_i`. -/
def arrowCoord (v i : Fin m) : projectiveIdeal (k := k) i →ₗ[k] k where
  toFun a := (a : ZigzagAlgebra k m).arrowAt v i
  map_add' _ _ := arrowAt_add _ _ v i
  map_smul' c _ := arrowAt_smul c _ v i

/-- The coordinate of `P_i ⊗ e_i M` along a functional on `P_i`. -/
def tensorCoord {i : Fin m} {M : GradedModuleCatB (grading k m)}
    (φ : projectiveIdeal (k := k) i →ₗ[k] k) :
    projectiveIdeal (k := k) i ⊗[k] idemPart i M →ₗ[k] idemPart i M :=
  TensorProduct.lift ((LinearMap.lsmul k (idemPart i M)).comp φ)

@[simp]
theorem tensorCoord_tmul {i : Fin m} {M : GradedModuleCatB (grading k m)}
    (φ : projectiveIdeal (k := k) i →ₗ[k] k) (a : projectiveIdeal (k := k) i)
    (x : idemPart i M) : tensorCoord φ (a ⊗ₜ[k] x) = φ a • x :=
  rfl

/-- An element of `P_i` has all its coordinates at `i`. -/
theorem mem_projectiveIdeal_coords {i : Fin m} (a : projectiveIdeal (k := k) i) :
    (∀ v, v ≠ i → (a : ZigzagAlgebra k m).idem v = 0 ∧ (a : ZigzagAlgebra k m).loop v = 0) ∧
      ∀ p : ZigzagArrow m, p.1.2 ≠ i → (a : ZigzagAlgebra k m).arrow p = 0 := by
  have h := a.2
  change (a : ZigzagAlgebra k m) * (e i : ZigzagAlgebra k m) = (a : ZigzagAlgebra k m) at h
  refine ⟨fun v hv => ⟨?_, ?_⟩, fun p hp => ?_⟩
  · rw [← h]; simp [e, hv]
  · rw [← h]; simp [e, hv, arrowAt]
  · rw [← h]; simp [e, hp]

/-- The part `e_i P_i` is spanned by `e_i` and `X_i`. -/
theorem e_smul_eq_self (i : Fin m) (a : projectiveIdeal (k := k) i) :
    (e i : ZigzagAlgebra k m) • a =
      idemCoord i a • idemVec i + loopCoord i a • loopVec i := by
  obtain ⟨hv, -⟩ := mem_projectiveIdeal_coords a
  refine Subtype.ext ?_
  change e i * (a : ZigzagAlgebra k m) =
    (a : ZigzagAlgebra k m).idem i • e i + (a : ZigzagAlgebra k m).loop i • X i
  obtain ⟨-, ha⟩ := mem_projectiveIdeal_coords a
  ext x
  · by_cases hx : x = i
    · subst hx; simp [e, X]
    · simp [e, X, hx]
  · by_cases h1 : x.1.1 = i
    · have h2 : x.1.2 ≠ i := fun h2 => by
        have := x.2
        rw [h1, h2] at this
        omega
      simp [e, X, h1, ha x h2]
    · simp [e, X, h1]
  · by_cases hx : x = i
    · subst hx; simp [e, X, arrowAt]
    · simp [e, X, hx, arrowAt]

/-- For `v ≠ i` the part `e_v P_i` is spanned by `(v | i)`. -/
theorem e_smul_eq_arrow {v i : Fin m} (hne : v ≠ i) (a : projectiveIdeal (k := k) i) :
    (e v : ZigzagAlgebra k m) • a = arrowCoord v i a • arrowIdealVec v i := by
  obtain ⟨hv, ha⟩ := mem_projectiveIdeal_coords a
  refine Subtype.ext ?_
  change e v * (a : ZigzagAlgebra k m) = (a : ZigzagAlgebra k m).arrowAt v i • arrowVec v i
  ext x
  · by_cases hx : x = v
    · subst hx; simp [e, arrowVec, (hv x hne).1]
    · simp [e, arrowVec, hx]
  · by_cases h1 : x.1.1 = v
    · by_cases h2 : x.1.2 = i
      · have hx : x.1 = (v, i) := Prod.ext h1 h2
        have hadj := x.2
        rw [h1, h2] at hadj
        have : x = ⟨(v, i), hadj⟩ := Subtype.ext hx
        subst this
        simp [e, arrowVec, arrowAt, hadj]
      · have hx : x.1 ≠ (v, i) := fun h => h2 (congrArg Prod.snd h)
        simp [e, arrowVec, hx, h1, ha x h2]
    · have hx : x.1 ≠ (v, i) := fun h => h1 (congrArg Prod.fst h)
      simp [e, arrowVec, hx, h1]
  · by_cases hx : x = v
    · subst hx
      simp [e, arrowVec, arrowAt, (hv x hne).2]
      split <;> simp
    · simp [e, arrowVec, hx, arrowAt]
      split <;> simp

variable {M : GradedModuleCatB (grading k m)}

/-- An element of `e_i (P_i ⊗ e_i M)` is `e_i ⊗ x + X_i ⊗ y` in its coordinates. -/
theorem eq_idem_add_loop {i : Fin m} (z : projectiveIdeal (k := k) i ⊗[k] idemPart i M)
    (hz : (e i : ZigzagAlgebra k m) • z = z) :
    z = idemVec i ⊗ₜ[k] tensorCoord (idemCoord i) z +
      loopVec i ⊗ₜ[k] tensorCoord (loopCoord i) z := by
  have h : ∀ w : projectiveIdeal (k := k) i ⊗[k] idemPart i M,
      (e i : ZigzagAlgebra k m) • w = idemVec i ⊗ₜ[k] tensorCoord (idemCoord i) w +
        loopVec i ⊗ₜ[k] tensorCoord (loopCoord i) w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      rw [TensorProduct.smul_tmul', e_smul_eq_self, tensorCoord_tmul, tensorCoord_tmul,
        add_tmul, TensorProduct.smul_tmul, TensorProduct.smul_tmul]
    | add x y hx hy =>
      rw [smul_add, hx, hy, map_add, map_add, tmul_add, tmul_add]
      abel
  exact hz.symm.trans (h z)

/-- For `v ≠ i` an element of `e_v (P_i ⊗ e_i M)` is `(v | i) ⊗ x` in its coordinate. -/
theorem eq_arrow_tmul {v i : Fin m} (hne : v ≠ i)
    (z : projectiveIdeal (k := k) i ⊗[k] idemPart i M)
    (hz : (e v : ZigzagAlgebra k m) • z = z) :
    z = arrowIdealVec v i ⊗ₜ[k] tensorCoord (arrowCoord v i) z := by
  have h : ∀ w : projectiveIdeal (k := k) i ⊗[k] idemPart i M,
      (e v : ZigzagAlgebra k m) • w =
        arrowIdealVec v i ⊗ₜ[k] tensorCoord (arrowCoord v i) w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul a x =>
      rw [TensorProduct.smul_tmul', e_smul_eq_arrow hne, tensorCoord_tmul,
        TensorProduct.smul_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, map_add, tmul_add]
  exact hz.symm.trans (h z)

/-- A functional that only sees degree `d` lowers the degree by `d`. -/
theorem tensorCoord_mem {i : Fin m} {φ : projectiveIdeal (k := k) i →ₗ[k] k} {d a : ℤ}
    (hφ : ∀ p, p ≠ d → ∀ x ∈ projectiveDeg i p, φ x = 0)
    {z : projectiveIdeal (k := k) i ⊗[k] idemPart i M}
    (hz : z ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) a) :
    tensorCoord φ z ∈ idemDeg i M (a - d) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, q, rfl, v, hv, w, hw, rfl⟩ := hx
    rw [tensorCoord_tmul]
    by_cases hp : p = d
    · subst hp
      rw [add_sub_cancel_left]
      exact Submodule.smul_mem _ _ hw
    · rw [hφ p hp v hv, zero_smul]
      exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

theorem loopCoord_eq_zero (i : Fin m) (p : ℤ) (hp : p ≠ 2) (x : projectiveIdeal (k := k) i)
    (hx : x ∈ projectiveDeg i p) : loopCoord i x = 0 :=
  congrFun (hx.2.2 hp) i

theorem arrowCoord_eq_zero (v i : Fin m) (p : ℤ) (hp : p ≠ 1) (x : projectiveIdeal (k := k) i)
    (hx : x ∈ projectiveDeg i p) : arrowCoord v i x = 0 := by
  change (x : ZigzagAlgebra k m).arrowAt v i = 0
  simp only [arrowAt, dite_eq_right_iff]
  exact fun h => congrFun (hx.2.1 hp) _

/-- An element `y` of `e_i M` of degree `a` is the loop coordinate of an element of degree `a + 2`
that the multiplication kills. -/
theorem exists_kernel_loopCoord {i : Fin m} {a : ℤ} (y : idemPart i M) (hy : (y : M) ∈ M.deg a) :
    ∃ z : projectiveIdeal (k := k) i ⊗[k] idemPart i M,
      z ∈ HomogeneousModuleCat.tensorPart (projectiveDeg i) (idemDeg i M) (a + 2) ∧
        (e i : ZigzagAlgebra k m) • z = z ∧ evaluationMap i M z = 0 ∧
          tensorCoord (loopCoord i) z = y := by
  have hp : (X i : ZigzagAlgebra k m) • (y : M) ∈ idemPart i M := by
    change (e i : ZigzagAlgebra k m) • (X i : ZigzagAlgebra k m) • (y : M) = _
    rw [smul_smul, e_mul_X]
  let p : idemPart i M := ⟨_, hp⟩
  have hpd : p ∈ idemDeg i M (a + 2) := by
    have := M.smul_mem (X_mem_grading (k := k) i) hy
    rwa [add_comm] at this
  refine ⟨loopVec i ⊗ₜ[k] y - idemVec i ⊗ₜ[k] p, sub_mem ?_ ?_, ?_, ?_, ?_⟩
  · rw [add_comm a 2]
    exact HomogeneousModuleCat.tmul_mem_tensorPart (P := projectiveDeg i) (X_mem_grading i)
      (show y ∈ idemDeg i M a from hy)
  · rw [← zero_add (a + 2)]
    exact HomogeneousModuleCat.tmul_mem_tensorPart (P := projectiveDeg i) (e_mem_grading i) hpd
  · rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    exact congrArg₂ (fun l u : projectiveIdeal (k := k) i => l ⊗ₜ[k] y - u ⊗ₜ[k] p)
      (Subtype.ext (e_mul_X i)) (Subtype.ext (e_mul_e i))
  · rw [map_sub]
    exact sub_eq_zero.2 p.2.symm
  · rw [map_sub, tensorCoord_tmul, tensorCoord_tmul,
      show loopCoord i (loopVec (k := k) i) = 1 from Pi.single_eq_same i 1,
      show loopCoord i (idemVec (k := k) i) = 0 from rfl, one_smul, zero_smul, sub_zero]

/-- The multiplication on `e_i ⊗ p + X_i ⊗ q`. -/
theorem evaluationMap_idem_add_loop {i : Fin m} (p q : idemPart i M) :
    evaluationMap i M (idemVec i ⊗ₜ[k] p + loopVec i ⊗ₜ[k] q) =
      (p : M) + (X i : ZigzagAlgebra k m) • (q : M) := by
  rw [map_add]
  exact congrArg (· + (X i : ZigzagAlgebra k m) • (q : M)) p.2

/-- The multiplication on `(v | i) ⊗ x`. -/
theorem evaluationMap_arrow (v : Fin m) {i : Fin m} (x : idemPart i M) :
    evaluationMap i M (arrowIdealVec v i ⊗ₜ[k] x) =
      (arrowVec v i : ZigzagAlgebra k m) • (x : M) :=
  rfl

/-- An arrow times the opposite one, on a pure tensor. -/
theorem arrowVec_smul_tmul {v i : Fin m} (h : (v : ℕ) + 1 = i ∨ (i : ℕ) + 1 = v)
    (t : idemPart v M) :
    (arrowVec v i : ZigzagAlgebra k m) • (arrowIdealVec (k := k) i v ⊗ₜ[k] t) = loopVec v ⊗ₜ[k] t := by
  rw [TensorProduct.smul_tmul']
  exact congrArg (fun l : projectiveIdeal (k := k) v => l ⊗ₜ[k] t)
    (Subtype.ext (arrowVec_mul_arrowVec h))

/-- A pure tensor of an arrow lies in the part of the vertex it ends at. -/
theorem e_smul_arrow_tmul (v : Fin m) {i : Fin m} (t : idemPart i M) :
    (e v : ZigzagAlgebra k m) • (arrowIdealVec (k := k) v i ⊗ₜ[k] t) = arrowIdealVec v i ⊗ₜ[k] t := by
  rw [TensorProduct.smul_tmul']
  exact congrArg (fun l : projectiveIdeal (k := k) i => l ⊗ₜ[k] t)
    (Subtype.ext (e_mul_arrowVec v i))

/-- An element of `e_v N` of degree `a` in the image of a morphism has such a preimage. -/
theorem exists_preimage_mem {M N : GradedModuleCatB (grading k m)} (f : M ⟶ N) {v : Fin m} {a : ℤ}
    {w : M} {z : N} (hw : f.1 w = z) (hz : z ∈ N.deg a)
    (hv : (e v : ZigzagAlgebra k m) • z = z) :
    ∃ w', w' ∈ M.deg a ∧ (e v : ZigzagAlgebra k m) • w' = w' ∧ f.1 w' = z := by
  refine ⟨(e v : ZigzagAlgebra k m) • GradedModule.component M.isInternal a w, ?_, ?_, ?_⟩
  · have h := M.smul_mem (e_mem_grading (k := k) v) (GradedModule.component_mem M.isInternal a w)
    rwa [zero_add] at h
  · rw [smul_smul, e_mul_e]
  · rw [map_smul, GradedModuleCatB.map_component, hw,
      GradedModule.component_of_mem N.isInternal hz, hv]

end ZigzagAlgebra
