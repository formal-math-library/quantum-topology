/-
Casimir tensors of the Lie algebras of `SL₂`, `GL₂` and of a torus.
-/
import Canon.Lemmas.Lie.BlockForm
import Canon.Lemmas.Links3.QuantumGroup.ReductiveLieAlgebraFinite
import Canon.Lemmas.Links3.QuantumGroup.WeightRepLieAction
import Mathlib.Algebra.Lie.InvariantForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Casimir tensors of the Lie algebras of `SL₂`, `GL₂` and of a torus
-/

universe u

open TensorProduct

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup _root_.QuantumGroup.ReductiveDatum
open _root_.QuantumGroup.ReductiveDatum.lieAlgebra (e f h sl2Rep sl2Rep_e sl2Rep_f sl2Rep_h
  sl2_exists_eq gl2Rep gl2Rep_h gl2Rep_combination gl2_exists_eq)

attribute [local instance 100] LieRing.ofAssociativeRing

section TraceForm

variable {k L n : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype n] [DecidableEq n]
  (φ : L →ₗ⁅k⁆ Matrix n n k)

/-- A representation by matrices has a trace form. -/
theorem exists_traceForm : ∃ κ : LinearMap.BilinForm k L, ∀ x y, κ x y = (φ x * φ y).trace :=
  ⟨((LinearMap.mul k (Matrix n n k)).compr₂ (Matrix.traceLinearMap n k k)).compl₁₂ φ.toLinearMap
    φ.toLinearMap, fun _ _ => rfl⟩

variable {φ} {κ : LinearMap.BilinForm k L} (hκ : ∀ x y, κ x y = (φ x * φ y).trace)
include hκ

/-- A trace form is symmetric. -/
theorem isSymm_of_trace : κ.IsSymm :=
  ⟨fun x y => by rw [hκ, hκ, Matrix.trace_mul_comm]⟩

/-- A trace form is invariant. -/
theorem lieInvariant_of_trace : κ.lieInvariant L := fun x y z => by
  rw [hκ, hκ, LieHom.map_lie, LieHom.map_lie, Ring.lie_def, Ring.lie_def, sub_mul, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, neg_sub, ← mul_assoc, mul_assoc (φ x),
    Matrix.trace_mul_comm (φ x), ← mul_assoc (φ y), mul_assoc (φ y) (φ x)]

end TraceForm

section SlTwo

variable {k : Type*} [Field k] [CharZero k] {κ : LinearMap.BilinForm k (sl2.lieAlgebra k)}
  (hκ : ∀ x y, κ x y = (sl2Rep k x * sl2Rep k y).trace)
include hκ

/-- The trace form of `SL₂` in the coordinates. -/
theorem traceForm_slTwo (a b c a' b' c' : k) :
    κ (a • e sl2 k 0 + b • f sl2 k 0 + c • h sl2 k (AddMonoidHom.id ℤ))
      (a' • e sl2 k 0 + b' • f sl2 k 0 + c' • h sl2 k (AddMonoidHom.id ℤ)) =
      a * b' + b * a' + 2 * (c * c') := by
  rw [hκ]
  simp only [map_add, map_smul, sl2Rep_e, sl2Rep_f, sl2Rep_h]
  simp [Matrix.trace_fin_two]
  ring

/-- The trace form of `SL₂` is nondegenerate. -/
theorem nondegenerate_slTwo : κ.Nondegenerate := by
  have h0 (x) (hx : ∀ y, κ x y = 0) : x = 0 := by
    obtain ⟨a, b, c, rfl⟩ := sl2_exists_eq k x
    have h1 (a' b' c' : k) := (traceForm_slTwo hκ a b c a' b' c').symm.trans (hx _)
    have ha : a = 0 := by simpa using h1 0 1 0
    have hb : b = 0 := by simpa using h1 1 0 0
    have hc : c = 0 := by simpa using h1 0 0 1
    rw [ha, hb, hc, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  exact ⟨h0, fun y hy => h0 y fun x => ((isSymm_of_trace hκ).eq y x).trans (hy x)⟩

/-- The Casimir tensor of the trace form of `SL₂`. -/
theorem casimirTensor_slTwo : LieAlgebra.casimirTensor κ =
    e sl2 k 0 ⊗ₜ[k] f sl2 k 0 + f sl2 k 0 ⊗ₜ[k] e sl2 k 0 +
      (2⁻¹ : k) • (h sl2 k (AddMonoidHom.id ℤ) ⊗ₜ[k] h sl2 k (AddMonoidHom.id ℤ)) := by
  have hB : Function.Bijective κ := (κ.toDual (nondegenerate_slTwo hκ)).bijective
  refine LieAlgebra.tensor_ext_of_lid_rTensor_flip κ hB fun z => ?_
  rw [LieAlgebra.lid_rTensor_flip_casimirTensor κ hB]
  obtain ⟨a, b, c, hz⟩ := sl2_exists_eq k z
  have h1 := traceForm_slTwo hκ 1 0 0 a b c
  have h2 := traceForm_slTwo hκ 0 1 0 a b c
  have h3 := traceForm_slTwo hκ 0 0 1 a b c
  simp only [one_smul, zero_smul, zero_add, add_zero, one_mul, zero_mul, mul_zero, hz] at h1 h2 h3
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.BilinForm.flip_apply, h1, h2, h3, smul_smul, inv_mul_cancel_left₀ (two_ne_zero' k)]
  rw [← hz]
  abel

end SlTwo

section GlTwo

variable {k : Type*} [Field k] [CharZero k] {c : k}

variable (c) in
/-- The trace form of `GL₂`, with the factor `c` at the first diagonal entry. -/
theorem exists_glTwoForm : ∃ κ : LinearMap.BilinForm k (gl2.lieAlgebra k), ∀ x y,
    κ x y = (gl2Rep k x * gl2Rep k y).trace + (c - 1) * (gl2Rep k x 0 0 * gl2Rep k y 0 0) := by
  obtain ⟨κ, hκ⟩ := exists_traceForm (gl2Rep k)
  let φ : gl2.lieAlgebra k →ₗ[k] k :=
    Matrix.entryLinearMap k k 0 0 ∘ₗ (gl2Rep k).toLinearMap
  exact ⟨κ + (c - 1) • (LinearMap.mul k k).compl₁₂ φ φ, fun x y => congrArg (· + _) (hκ x y)⟩

variable {κ : LinearMap.BilinForm k (gl2.lieAlgebra k)} (hκ : ∀ x y,
  κ x y = (gl2Rep k x * gl2Rep k y).trace + (c - 1) * (gl2Rep k x 0 0 * gl2Rep k y 0 0))
include hκ

/-- The form in the coordinates. -/
theorem glTwoForm_apply (x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : k) :
    κ (x₁ • e gl2 k 0 + x₂ • f gl2 k 0 + (x₃ • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
        x₄ • h gl2 k (AddMonoidHom.snd ℤ ℤ)))
      (y₁ • e gl2 k 0 + y₂ • f gl2 k 0 + (y₃ • h gl2 k (AddMonoidHom.fst ℤ ℤ) +
        y₄ • h gl2 k (AddMonoidHom.snd ℤ ℤ))) =
      x₁ * y₂ + x₂ * y₁ + c * (x₃ * y₃) + x₄ * y₄ := by
  rw [hκ, gl2Rep_combination, gl2Rep_combination]
  simp [Matrix.trace_fin_two]
  ring

/-- The form is symmetric. -/
theorem isSymm_glTwoForm : κ.IsSymm :=
  ⟨fun x y => by rw [hκ, hκ, Matrix.trace_mul_comm, mul_comm (gl2Rep k x 0 0)]⟩

variable (hc : c ≠ 0)
include hc

/-- The form is nondegenerate. -/
theorem nondegenerate_glTwoForm : κ.Nondegenerate := by
  have h0 (x) (hx : ∀ y, κ x y = 0) : x = 0 := by
    obtain ⟨x₁, x₂, x₃, x₄, rfl⟩ := gl2_exists_eq k x
    have h1 (y₁ y₂ y₃ y₄ : k) := (glTwoForm_apply hκ x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄).symm.trans (hx _)
    have h₁ : x₁ = 0 := by simpa using h1 0 1 0 0
    have h₂ : x₂ = 0 := by simpa using h1 1 0 0 0
    have h₃ : x₃ = 0 := by simpa [hc] using h1 0 0 1 0
    have h₄ : x₄ = 0 := by simpa using h1 0 0 0 1
    rw [h₁, h₂, h₃, h₄, zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
  exact ⟨h0, fun y hy => h0 y fun x => ((isSymm_glTwoForm hκ).eq y x).trans (hy x)⟩

/-- The Casimir tensor of the form. -/
theorem casimirTensor_glTwo : LieAlgebra.casimirTensor κ =
    e gl2 k 0 ⊗ₜ[k] f gl2 k 0 + f gl2 k 0 ⊗ₜ[k] e gl2 k 0 +
      (c⁻¹ • (h gl2 k (AddMonoidHom.fst ℤ ℤ) ⊗ₜ[k] h gl2 k (AddMonoidHom.fst ℤ ℤ)) +
        h gl2 k (AddMonoidHom.snd ℤ ℤ) ⊗ₜ[k] h gl2 k (AddMonoidHom.snd ℤ ℤ)) := by
  have hB : Function.Bijective κ := (κ.toDual (nondegenerate_glTwoForm hκ hc)).bijective
  refine LieAlgebra.tensor_ext_of_lid_rTensor_flip κ hB fun z => ?_
  rw [LieAlgebra.lid_rTensor_flip_casimirTensor κ hB]
  obtain ⟨x₁, x₂, x₃, x₄, hz⟩ := gl2_exists_eq k z
  have h1 := glTwoForm_apply hκ 1 0 0 0 x₁ x₂ x₃ x₄
  have h2 := glTwoForm_apply hκ 0 1 0 0 x₁ x₂ x₃ x₄
  have h3 := glTwoForm_apply hκ 0 0 1 0 x₁ x₂ x₃ x₄
  have h4 := glTwoForm_apply hκ 0 0 0 1 x₁ x₂ x₃ x₄
  simp only [one_smul, zero_smul, zero_add, add_zero, one_mul, zero_mul, mul_zero, hz]
    at h1 h2 h3 h4
  simp only [map_add, map_smul, LinearMap.rTensor_tmul, TensorProduct.lid_tmul,
    LinearMap.BilinForm.flip_apply, h1, h2, h3, h4, smul_smul, inv_mul_cancel_left₀ hc]
  rw [← hz]
  abel

omit hκ hc in
variable (k) in
/-- The Killing form of `GL₂` is degenerate: the scalar matrices are central. -/
theorem not_nondegenerate_killingForm : ¬ (killingForm k (gl2.lieAlgebra k)).Nondegenerate := by
  intro hn
  set z := h gl2 k (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) with hz
  have h0 (i : Fin 1) : (AddMonoidHom.fst ℤ ℤ + AddMonoidHom.snd ℤ ℤ) (gl2.root i) = 0 := rfl
  have h1 (x : gl2.lieAlgebra k) : ⁅z, x⁆ = 0 := by
    induction x using lieAlgebra_induction with
    | hh μ => exact lieAlgebra.lie_h_h gl2 k _ μ
    | he i => rw [hz, lieAlgebra.lie_h_e, h0, Int.cast_zero, zero_smul]
    | hf i => rw [hz, lieAlgebra.lie_h_f, h0, Int.cast_zero, zero_smul, neg_zero]
    | hadd x y hx hy => rw [lie_add, hx, hy, add_zero]
    | hsmul c x hx => rw [lie_smul, hx, smul_zero]
    | hlie x y hx hy => rw [leibniz_lie, hx, hy, zero_lie, lie_zero, add_zero]
  have h2 : z = 0 := hn.1 z fun y => by
    have h3 : LieModule.toEnd k (gl2.lieAlgebra k) (gl2.lieAlgebra k) z = 0 := LinearMap.ext h1
    rw [LieModule.traceForm_apply_apply, h3, LinearMap.zero_comp, map_zero]
  have h4 := congrArg (fun x => gl2Rep k x 0 0) h2
  simp [hz, gl2Rep_h] at h4

end GlTwo

section Torus

variable (k : Type*) [Field k] [CharZero k]

/-- The Lie algebra of a torus of dimension two has a nondegenerate invariant alternating form. -/
theorem exists_torusForm : ∃ κ : LinearMap.BilinForm k ((torus (ℤ × ℤ)).lieAlgebra k),
    κ.IsAlt ∧ κ.Nondegenerate ∧ κ.lieInvariant ((torus (ℤ × ℤ)).lieAlgebra k) ∧ κ ≠ 0 := by
  let h' : (ℤ × ℤ →+ ℤ) →+ k × k :=
    AddMonoidHom.mk' (fun μ => ((μ (1, 0) : k), (μ (0, 1) : k))) fun μ ν => by simp
  let φ : (torus (ℤ × ℤ)).lieAlgebra k →ₗ⁅k⁆ k × k :=
    lieAlgebra.lift (torus (ℤ × ℤ)) h' Fin.elim0 Fin.elim0 (fun μ ν => by
      rw [Ring.lie_def, mul_comm, sub_self]) (fun _ i => i.elim0) (fun _ i => i.elim0)
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) fun i => i.elim0
  have hφ (μ : ℤ × ℤ →+ ℤ) : φ (h _ k μ) = ((μ (1, 0) : k), (μ (0, 1) : k)) :=
    lieAlgebra.lift_h _ _ _ _ _ _ _ _ _ _ μ
  let κ : LinearMap.BilinForm k ((torus (ℤ × ℤ)).lieAlgebra k) :=
    (LinearMap.mul k k).compl₁₂ (LinearMap.fst k k k ∘ₗ φ.toLinearMap)
      (LinearMap.snd k k k ∘ₗ φ.toLinearMap) -
    (LinearMap.mul k k).compl₁₂ (LinearMap.snd k k k ∘ₗ φ.toLinearMap)
      (LinearMap.fst k k k ∘ₗ φ.toLinearMap)
  have hκ (x y) : κ x y = (φ x).1 * (φ y).2 - (φ x).2 * (φ y).1 := rfl
  have hS : Submodule.span k (Set.range (h (torus (ℤ × ℤ)) k)) = ⊤ :=
    lieAlgebra.eq_top_of_lie_mem _ k _ (fun μ => Submodule.subset_span ⟨μ, rfl⟩) (fun i => i.elim0)
      (fun i => i.elim0) (fun μ x _ => by rw [lieAlgebra.torus_lie_h]; exact zero_mem _)
      (fun i => i.elim0) fun i => i.elim0
  have h0 (x) (hx : φ x = 0) : x = 0 := by
    have h1 : ∀ x ∈ Submodule.span k (Set.range (h (torus (ℤ × ℤ)) k)),
        x = (φ x).1 • h _ k (AddMonoidHom.fst ℤ ℤ) + (φ x).2 • h _ k (AddMonoidHom.snd ℤ ℤ) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨μ, rfl⟩ := hx
        rw [hφ, ← lieAlgebra.h_zsmul, ← lieAlgebra.h_zsmul, ← lieAlgebra.h_add]
        congr 1
        refine AddMonoidHom.ext fun p => ?_
        have hp : p = p.1 • ((1 : ℤ), (0 : ℤ)) + p.2 • ((0 : ℤ), (1 : ℤ)) := by ext <;> simp
        conv_lhs => rw [hp, map_add, map_zsmul, map_zsmul]
        simp [mul_comm]
      | zero => rw [map_zero, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul, add_zero]
      | add x y _ _ hx hy =>
        rw [map_add, Prod.fst_add, Prod.snd_add, add_smul, add_smul]
        nth_rw 1 [hx, hy]
        abel
      | smul c x _ hx =>
        rw [map_smul, Prod.smul_fst, Prod.smul_snd, smul_assoc, smul_assoc, ← smul_add, ← hx]
    rw [h1 x (hS ▸ Submodule.mem_top), hx, Prod.fst_zero, Prod.snd_zero, zero_smul, zero_smul,
      add_zero]
  have h1 (x) : κ x (h _ k (AddMonoidHom.snd ℤ ℤ)) = (φ x).1 := by
    rw [hκ, hφ]
    simp
  have h2 (x) : κ x (h _ k (AddMonoidHom.fst ℤ ℤ)) = -(φ x).2 := by
    rw [hκ, hφ]
    simp
  have h3 (x y) : κ x y = -κ y x := by
    rw [hκ, hκ]
    ring
  have h4 (x) (hx : ∀ y, κ x y = 0) : x = 0 :=
    h0 x (Prod.ext ((h1 x).symm.trans (hx _)) (neg_eq_zero.1 ((h2 x).symm.trans (hx _))))
  refine ⟨κ, fun x => by rw [hκ, mul_comm, sub_self], ⟨h4, fun y hy => h4 y fun x => ?_⟩,
    fun x y z => ?_, fun h5 => ?_⟩
  · rw [h3, hy, neg_zero]
  · rw [lieAlgebra.torus_lie, lieAlgebra.torus_lie, map_zero, map_zero, LinearMap.zero_apply,
      neg_zero]
  · have h6 := h1 (h _ k (AddMonoidHom.fst ℤ ℤ))
    rw [h5, hφ] at h6
    simp at h6

end Torus

section Action

variable {k : Type u} [Field k] [CharZero k]

section SlTwo

variable {κ : LinearMap.BilinForm k (sl2.lieAlgebra k)}
  (hκ : ∀ x y, κ x y = (sl2Rep k x * sl2Rep k y).trace) (M N : WeightRep sl2.coroot_root k 1)
include hκ

/-- The quadratic Casimir element of `SL₂`. -/
theorem casimir_slTwo : LinearMap.mul' k (Module.End k M.V)
    (TensorProduct.map (M.lieAction k) (M.lieAction k) (LieAlgebra.casimirTensor κ)) =
      M.E 0 * M.F 0 + M.F 0 * M.E 0 +
        (2⁻¹ : k) • (M.E 0 * M.F 0 - M.F 0 * M.E 0) ^ 2 := by
  have h1 : M.coweight (AddMonoidHom.id ℤ) = M.E 0 * M.F 0 - M.F 0 * M.E 0 := (M.lie_E_F 0).symm
  rw [casimirTensor_slTwo hκ, sq, ← h1]
  simp only [map_add, map_smulₛₗ, TensorProduct.map_tmul, LinearMap.mul'_apply, lieAction_e,
    lieAction_f, lieAction_h]
  rfl

/-- The Casimir tensor of `SL₂`. -/
theorem casimirTensor_slTwo_apply : TensorProduct.homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
    (TensorProduct.map (M.lieAction k) (N.lieAction k) (LieAlgebra.casimirTensor κ)) =
      TensorProduct.map (M.E 0) (N.F 0) + TensorProduct.map (M.F 0) (N.E 0) +
        (2⁻¹ : k) • TensorProduct.map (M.E 0 * M.F 0 - M.F 0 * M.E 0)
          (N.E 0 * N.F 0 - N.F 0 * N.E 0) := by
  have h1 : M.coweight (AddMonoidHom.id ℤ) = M.E 0 * M.F 0 - M.F 0 * M.E 0 := (M.lie_E_F 0).symm
  have h2 : N.coweight (AddMonoidHom.id ℤ) = N.E 0 * N.F 0 - N.F 0 * N.E 0 := (N.lie_E_F 0).symm
  rw [casimirTensor_slTwo hκ, ← h1, ← h2]
  simp only [map_add, map_smulₛₗ, TensorProduct.map_tmul, TensorProduct.homTensorHomMap_apply,
    lieAction_e, lieAction_f, lieAction_h]
  rfl

end SlTwo

section GlTwo

variable {c : k} (hc : c ≠ 0) {κ : LinearMap.BilinForm k (gl2.lieAlgebra k)} (hκ : ∀ x y,
  κ x y = (gl2Rep k x * gl2Rep k y).trace + (c - 1) * (gl2Rep k x 0 0 * gl2Rep k y 0 0))
  (M N : WeightRep gl2.coroot_root k 1)
include hc hκ

/-- The sum of the products of dual bases for the form of `GL₂`. -/
theorem casimir_glTwo : LinearMap.mul' k (Module.End k M.V)
    (TensorProduct.map (M.lieAction k) (M.lieAction k) (LieAlgebra.casimirTensor κ)) =
      M.E 0 * M.F 0 + M.F 0 * M.E 0 + (c⁻¹ • M.coweight (AddMonoidHom.fst ℤ ℤ) ^ 2 +
        M.coweight (AddMonoidHom.snd ℤ ℤ) ^ 2) := by
  rw [casimirTensor_glTwo hκ hc, sq, sq]
  simp only [map_add, map_smulₛₗ, TensorProduct.map_tmul, LinearMap.mul'_apply, lieAction_e,
    lieAction_f, lieAction_h]
  rfl

/-- The sum of the tensor products of dual bases for the form of `GL₂`. -/
theorem casimirTensor_glTwo_apply : TensorProduct.homTensorHomMap (RingHom.id k) M.V N.V M.V N.V
    (TensorProduct.map (M.lieAction k) (N.lieAction k) (LieAlgebra.casimirTensor κ)) =
      TensorProduct.map (M.E 0) (N.F 0) + TensorProduct.map (M.F 0) (N.E 0) +
        (c⁻¹ • TensorProduct.map (M.coweight (AddMonoidHom.fst ℤ ℤ))
            (N.coweight (AddMonoidHom.fst ℤ ℤ)) +
          TensorProduct.map (M.coweight (AddMonoidHom.snd ℤ ℤ))
            (N.coweight (AddMonoidHom.snd ℤ ℤ))) := by
  rw [casimirTensor_glTwo hκ hc]
  simp only [map_add, map_smulₛₗ, TensorProduct.map_tmul, TensorProduct.homTensorHomMap_apply,
    lieAction_e, lieAction_f, lieAction_h]
  rfl

end GlTwo

end Action

section Vector

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The basis of the column vectors on which the Lie algebra of `GL₂` acts by matrices. -/
theorem exists_glTwoVector_basis : ∃ a b : (glTwoVector k).V, a ≠ 0 ∧
    (∀ v : (glTwoVector k).V, ∃ x y : k, v = x • a + y • b) ∧
    (glTwoVector k).E 0 a = 0 ∧ (glTwoVector k).E 0 b = a ∧
    (glTwoVector k).F 0 a = b ∧ (glTwoVector k).F 0 b = 0 ∧
    (∀ μ : ℤ × ℤ →+ ℤ, (glTwoVector k).coweight μ a = (μ (1, 0) : k) • a) ∧
    ∀ μ : ℤ × ℤ →+ ℤ, (glTwoVector k).coweight μ b = (μ (0, 1) : k) • b := by
  have h0 (x y : k) : (![x, y] : Fin 2 → k) = x • ![1, 0] + y • ![0, 1] := by
    ext j
    fin_cases j <;> simp
  have h1 (μ : ℤ × ℤ →+ ℤ) (v : Fin 2 → k) : (glTwoVector k).coweight μ v =
      (![(μ (1, 0) : k) * v 0, (μ (0, 1) : k) * v 1] : Fin 2 → k) := by
    rw [← lieAction_h (k := k)]
    refine (LinearMap.congr_fun (lieAction_ofLieHom (glTwoHom k) (iSup_glTwoHom k) _) v).trans
      ((glTwoHom_apply k _ v).trans ?_)
    rw [gl2Rep_h]
    ext j
    fin_cases j <;> simp [Matrix.vecHead, Matrix.vecTail]
  refine ⟨(![1, 0] : Fin 2 → k), (![0, 1] : Fin 2 → k),
    fun h => one_ne_zero (congrFun h 0 : (1 : k) = 0),
    fun v => ⟨(v : Fin 2 → k) 0, (v : Fin 2 → k) 1, ?_⟩, (glTwoVector_E k 0 _).trans ?_,
    glTwoVector_E k 0 _, glTwoVector_F k 0 _, (glTwoVector_F k 0 _).trans ?_,
    fun μ => (h1 μ _).trans ?_, fun μ => (h1 μ _).trans ?_⟩
  · let w : Fin 2 → k := v
    exact (show w = ![w 0, w 1] by ext j; fin_cases j <;> rfl).trans (h0 _ _)
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j <;> rfl
  · funext j
    fin_cases j
    · rfl
    · exact (mul_zero _).trans (mul_zero _).symm
  · funext j
    fin_cases j
    · exact (mul_zero _).trans (mul_zero _).symm
    · rfl

variable {κ : LinearMap.BilinForm k (gl2.lieAlgebra k)}
  (hκ : ∀ x y, κ x y = (gl2Rep k x * gl2Rep k y).trace)
include hκ

/-- The trace form of `GL₂` is nondegenerate. -/
theorem nondegenerate_glTwo : κ.Nondegenerate :=
  nondegenerate_glTwoForm (c := 1) (fun x y => by rw [hκ, sub_self, zero_mul, add_zero]) one_ne_zero

/-- The quadratic Casimir element of `GL₂` is the number `2` on the column vectors. -/
theorem casimir_glTwoVector : LinearMap.mul' k (Module.End k (glTwoVector k).V)
    (TensorProduct.map ((glTwoVector k).lieAction k) ((glTwoVector k).lieAction k)
      (LieAlgebra.casimirTensor κ)) = (2 : k) • 1 := by
  obtain ⟨a, b, -, hab, hEa, hEb, hFa, hFb, ha, hb⟩ := exists_glTwoVector_basis k
  rw [casimir_glTwo one_ne_zero fun x y => by rw [hκ, sub_self, zero_mul, add_zero]]
  refine LinearMap.ext fun v => ?_
  obtain ⟨x, y, rfl⟩ := hab v
  simp [sq, hEa, hEb, hFa, hFb, ha, hb, two_smul]

/-- The Casimir tensor of `GL₂` exchanges the factors of a tensor product of column vectors. -/
theorem casimirTensor_glTwoVector :
    TensorProduct.homTensorHomMap (RingHom.id k) (glTwoVector k).V (glTwoVector k).V
      (glTwoVector k).V (glTwoVector k).V (TensorProduct.map ((glTwoVector k).lieAction k)
        ((glTwoVector k).lieAction k) (LieAlgebra.casimirTensor κ)) =
      (TensorProduct.comm k (glTwoVector k).V (glTwoVector k).V).toLinearMap := by
  obtain ⟨a, b, -, hab, hEa, hEb, hFa, hFb, ha, hb⟩ := exists_glTwoVector_basis k
  rw [casimirTensor_glTwo_apply one_ne_zero fun x y => by rw [hκ, sub_self, zero_mul, add_zero]]
  refine TensorProduct.ext' fun v w => ?_
  obtain ⟨x, y, rfl⟩ := hab v
  obtain ⟨z, t, rfl⟩ := hab w
  simp only [LinearMap.add_apply, LinearMap.smul_apply, TensorProduct.map_tmul, map_add, map_smul,
    hEa, hEb, hFa, hFb, ha, hb, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.zero_tmul,
    TensorProduct.tmul_zero, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Int.cast_one, Int.cast_zero,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  module

end Vector

end Published3.QuantumGroup.WeightRep
