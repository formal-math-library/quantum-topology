/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LinearAlgebra.OrthogonalPart
import Canon.Lemmas.Topology.SequentialColimitProd
import Canon.Topology.VectorBundle.StringStructure

/-!
# The stable general linear group

`GL_∞(ℝ)` is a topological group, in which the stable orthogonal group is a closed subspace, as the
special orthogonal group is in that. Every element of `GL_∞(ℝ)` has an orthogonal part, as every
invertible matrix has.

## Main definitions

* `Matrix.StableGeneralLinearGroup.orthogonalPart`
* `StableSpecialOrthogonalGroup.inclusion`: the inclusion `SO → O`.

## Main results

* `Matrix.StableGeneralLinearGroup.isTopologicalGroup`
* `Matrix.StableGeneralLinearGroup.continuous_orthogonalPart`
* `StableOrthogonalGroup.isClosedEmbedding_toGL`
* `StableSpecialOrthogonalGroup.isClosedEmbedding_inclusion`
-/

noncomputable section

open Topology

namespace DirectLimit

variable {F G : ℕ → Type*} [∀ n, TopologicalSpace (F n)] [∀ n, TopologicalSpace (G n)]
  {T : ∀ ⦃m n : ℕ⦄, m ≤ n → Type*} {φ : ∀ m n (h : m ≤ n), T h}
  [∀ ⦃m n⦄ (h : m ≤ n), FunLike (T h) (F m) (F n)] [DirectedSystem F (φ · · ·)]
  {S : ∀ ⦃m n : ℕ⦄, m ≤ n → Type*} {ψ : ∀ m n (h : m ≤ n), S h}
  [∀ ⦃m n⦄ (h : m ≤ n), FunLike (S h) (G m) (G n)] [DirectedSystem G (ψ · · ·)]

/-- Compact stages that are the traces of the colimit on the stages of another one make a closed
subspace. -/
theorem isClosedEmbedding_of_stages [∀ n, CompactSpace (F n)] [∀ n, T2Space (G n)]
    {f : DirectLimit F φ → DirectLimit G ψ} (hf : Function.Injective f) (i : ∀ n, F n → G n)
    (hi : ∀ n, Continuous (i n)) (h : ∀ n x, f ⟦⟨n, x⟩⟧ = ⟦⟨n, i n x⟩⟧)
    (hs : ∀ n y x, f x = ⟦⟨n, y⟩⟧ → ∃ z, i n z = y) : IsClosedEmbedding f := by
  have hc : Continuous f := isQuotientMap_quot_mk.continuous_iff.2 <| continuous_sigma fun n =>
    ((continuous_quot_mk.comp continuous_sigmaMk).comp (hi n)).congr fun x => (h n x).symm
  refine .of_continuous_injective_isClosedMap hc hf fun C hC => ?_
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun n => ?_)
  have hC' : IsClosed {x : F n | (⟦⟨n, x⟩⟧ : DirectLimit F φ) ∈ C} :=
    hC.preimage (continuous_quot_mk.comp continuous_sigmaMk)
  convert (hC'.isCompact.image (hi n)).isClosed using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    obtain ⟨z, rfl⟩ := hs n y x hxy
    exact ⟨z, (hf ((h n z).trans hxy.symm) ▸ hx : _ ∈ C), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, h n z⟩

/-- If every stage is a closed subspace of the later ones, it is one of the colimit. -/
theorem isClosedEmbedding_mk (hφ : ∀ m n h, IsClosedEmbedding (φ m n h)) (n : ℕ) :
    IsClosedEmbedding fun x : F n => (⟦⟨n, x⟩⟧ : DirectLimit F φ) := by
  refine .of_continuous_injective_isClosedMap (continuous_quot_mk.comp continuous_sigmaMk)
    (DirectLimit.mk_injective φ (fun _ _ _ => (hφ _ _ _).injective) n) fun C hC => ?_
  refine isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sigma_iff.2 fun m => ?_)
  have h := ((hφ n (max m n) (le_max_right m n)).isClosedMap C hC).preimage
    (hφ m (max m n) (le_max_left m n)).continuous
  convert h using 1
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩
    refine ⟨x, hx, DirectLimit.mk_injective φ (fun _ _ _ => (hφ _ _ _).injective) (max m n) ?_⟩
    exact (DirectLimit.mk_apply _ _ x _).trans (hxy.trans (DirectLimit.mk_apply _ _ y _).symm)
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, hx, (DirectLimit.mk_apply _ _ x (le_max_right m n)).symm.trans
      ((congrArg (fun z => (⟦⟨max m n, z⟩⟧ : DirectLimit F φ)) hxy).trans
        (DirectLimit.mk_apply _ _ y _))⟩

end DirectLimit

namespace Matrix.GeneralLinearGroup

/-- `GL(n, ℝ)` is a closed subspace of `GL(n + 1, ℝ)`. -/
theorem isClosedEmbedding_stabilizeSucc (n : ℕ) : IsClosedEmbedding (stabilizeSucc ℝ n) := by
  refine IsClosedEmbedding.units_map (Function.LeftInverse.isClosedEmbedding
    (f := fun B => B.submatrix Fin.castSucc Fin.castSucc) (fun A => ?_) (by fun_prop) ?_)
  · ext i j
    simp
  · refine continuous_matrix fun i j => ?_
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, of_apply, Fin.lastCases_last,
        Fin.lastCases_castSucc] <;> fun_prop

/-- One step of the stabilisation. -/
theorem stabilize_le_succ (n : ℕ) (A : GL (Fin n) ℝ) :
    stabilize ℝ n (n + 1) n.le_succ A = stabilizeSucc ℝ n A :=
  (Nat.leRecOn_succ (C := fun k => GL (Fin k) ℝ) le_rfl A).trans
    (congrArg _ (Nat.leRecOn_self (C := fun k => GL (Fin k) ℝ) A))

/-- `GL(m, ℝ)` is a closed subspace of `GL(n, ℝ)`. -/
theorem isClosedEmbedding_stabilize (m n : ℕ) (h : m ≤ n) :
    IsClosedEmbedding (stabilize ℝ m n h) := by
  induction n, h using Nat.le_induction with
  | base =>
    convert IsClosedEmbedding.id using 1
    exact funext fun A => DirectedSystem.map_self (f := fun n m h => ⇑(stabilize ℝ n m h)) A
  | succ n h ih =>
    convert (isClosedEmbedding_stabilizeSucc n).comp ih using 1
    exact funext fun A => Nat.leRecOn_succ (C := fun k => GL (Fin k) ℝ) h A

/-- A matrix is orthogonal if it is so with a further row and column of the identity. -/
theorem mem_orthogonalGroup_of_stabilizeSucc {n : ℕ} {A : GL (Fin n) ℝ}
    (h : (stabilizeSucc ℝ n A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ∈
      orthogonalGroup (Fin (n + 1)) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff] at h ⊢
  ext i j
  have := congrFun₂ h i.castSucc j.castSucc
  simpa [Matrix.mul_apply, Fin.sum_univ_castSucc, stabilizeSucc, Matrix.one_apply] using this

/-- So it is with further rows and columns. -/
theorem mem_orthogonalGroup_of_stabilize {m n : ℕ} (h : m ≤ n) {A : GL (Fin m) ℝ}
    (hA : (stabilize ℝ m n h A : Matrix (Fin n) (Fin n) ℝ) ∈ orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin m) (Fin m) ℝ) ∈ orthogonalGroup (Fin m) ℝ := by
  induction n, h using Nat.le_induction with
  | base =>
    rwa [DirectedSystem.map_self (f := fun n m h => ⇑(stabilize ℝ n m h)) A] at hA
  | succ n h ih =>
    refine ih (mem_orthogonalGroup_of_stabilizeSucc ?_)
    convert hA using 2
    exact (Nat.leRecOn_succ (C := fun k => GL (Fin k) ℝ) h A).symm

end Matrix.GeneralLinearGroup

namespace Matrix.StableGeneralLinearGroup

/-- `GL(n, ℝ)` is a closed subspace of `GL_∞(ℝ)`. -/
theorem isClosedEmbedding_of (n : ℕ) : IsClosedEmbedding (of ℝ n) :=
  DirectLimit.isClosedEmbedding_mk GeneralLinearGroup.isClosedEmbedding_stabilize n

/-- A map out of `GL_∞(ℝ)` is continuous if it is so on every `GL(n, ℝ)`. -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : StableGeneralLinearGroup ℝ → X} :
    Continuous f ↔ ∀ n, Continuous (f ∘ of ℝ n) :=
  isQuotientMap_quot_mk.continuous_iff.trans continuous_sigma_iff

/-- **`GL_∞(ℝ)` is a topological group.** -/
theorem isTopologicalGroup : IsTopologicalGroup (StableGeneralLinearGroup ℝ) where
  continuous_mul := by
    have hl (n : ℕ) : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
      inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
    refine continuous_def.2 fun U hU => SequentialColimit.isOpen_prod_of_forall_isOpen_preimage
      (Y := fun n => GL (Fin n) ℝ) (f := fun n => of ℝ n)
      (j := fun n => GeneralLinearGroup.stabilizeSucc ℝ n)
      (fun n => (GeneralLinearGroup.isClosedEmbedding_stabilizeSucc n).continuous)
      (fun n => (isClosedEmbedding_of n).injective) (fun n A => ?_)
      (fun V hV => isQuotientMap_quot_mk.isOpen_preimage.1 (isOpen_sigma_iff.2 hV))
      (fun x y => ?_) fun n => ?_
    · rw [← GeneralLinearGroup.stabilize_le_succ]
      exact DirectLimit.mk_apply (f := GeneralLinearGroup.stabilize ℝ) n (n + 1) A n.le_succ
    · obtain ⟨k, A, B, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
      exact ⟨k, A, B, rfl, rfl⟩
    · convert (hU.preimage (isClosedEmbedding_of n).continuous).preimage continuous_mul using 1
      ext p
      simp
  continuous_inv := continuous_iff.2 fun n =>
    ((isClosedEmbedding_of n).continuous.comp continuous_inv).congr fun A => map_inv (of ℝ n) A

end Matrix.StableGeneralLinearGroup

namespace StableOrthogonalGroup

open Matrix

/-- **The stable orthogonal group is a closed subspace of `GL_∞(ℝ)`.** -/
theorem isClosedEmbedding_toGL : IsClosedEmbedding toGL := by
  have hc := compactSpace_orthogonalGroup
  have hj (n : ℕ) := (StableGeneralLinearGroup.isClosedEmbedding_of n).injective
  refine DirectLimit.isClosedEmbedding_of_stages (fun x y h => ?_) (fun n => Unitary.toUnits)
    (fun n => Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩)
    (fun n x => rfl) fun n y x h => ?_
  · obtain ⟨k, A, B, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
    exact congrArg (fun A => (⟦⟨k, A⟩⟧ : StableOrthogonalGroup))
      (Subtype.ext (congrArg Units.val (hj k h)))
  · obtain ⟨m, B, rfl⟩ := DirectLimit.exists_eq_mk _ x
    have h' := hj (max m n) ((congrArg toGL (DirectLimit.mk_apply (f := MonoidHom.natLERec
      orthogonalGroup.stabilize) m (max m n) B (le_max_left m n))).trans
        (h.trans (DirectLimit.mk_apply (f := GeneralLinearGroup.stabilize ℝ) n (max m n) y
          (le_max_right m n)).symm))
    refine ⟨⟨y, GeneralLinearGroup.mem_orthogonalGroup_of_stabilize (le_max_right m n) ?_⟩,
      Units.ext rfl⟩
    rw [← h']
    exact Subtype.prop _

end StableOrthogonalGroup

namespace Matrix

private theorem star_stabilize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    star (stabilize 1 A) = stabilize 1 (star A) := by
  simp only [stabilize, reindex_apply, MonoidHom.coe_mk, OneHom.coe_mk, star_eq_conjTranspose,
    conjTranspose_eq_transpose_of_trivial, transpose_submatrix, fromBlocks_transpose,
    transpose_zero, transpose_one]

open scoped MatrixOrder in
private theorem PosSemidef.stabilize {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (h : P.PosSemidef) :
    (Matrix.stabilize 1 P).PosSemidef := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
  rw [map_mul, ← star_stabilize]
  exact posSemidef_conjTranspose_mul_self _

namespace GeneralLinearGroup

/-- The inclusion `GL(n, ℝ) → GL(n + 1, ℝ)` is `A ↦ diag(A, 1)`. -/
theorem val_stabilizeSucc (n : ℕ) (A : GL (Fin n) ℝ) :
    (stabilizeSucc ℝ n A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      Matrix.stabilize 1 (A : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [stabilizeSucc, Matrix.stabilize]

/-- The orthogonal part of `diag(A, 1)`. -/
theorem orthogonalPart_stabilizeSucc (n : ℕ) (A : GL (Fin n) ℝ) :
    orthogonalPart (stabilizeSucc ℝ n A) = orthogonalGroup.stabilize n (orthogonalPart A) := by
  refine orthogonalPart_eq ?_
  rw [val_stabilizeSucc]
  show (star (Matrix.stabilize 1 (orthogonalPart A : Matrix (Fin n) (Fin n) ℝ)) * _).PosSemidef
  rw [star_stabilize, ← map_mul]
  exact (posSemidef_transpose_orthogonalPart_mul A).stabilize

private theorem det_stabilize {m n : ℕ} (h : m ≤ n) (A : GL (Fin m) ℝ) :
    (stabilize ℝ m n h A : Matrix (Fin n) (Fin n) ℝ).det = (A : Matrix (Fin m) (Fin m) ℝ).det := by
  induction n, h using Nat.le_induction with
  | base => rw [DirectedSystem.map_self (f := fun n m h => ⇑(stabilize ℝ n m h)) A]
  | succ n h ih =>
    rw [show stabilize ℝ m (n + 1) _ A = stabilizeSucc ℝ n (stabilize ℝ m n h A) from
      Nat.leRecOn_succ (C := fun k => GL (Fin k) ℝ) h A, val_stabilizeSucc, ← ih]
    simp [Matrix.stabilize]

/-- The orthogonal part after a stabilisation. -/
theorem orthogonalPart_stabilize (m n : ℕ) (h : m ≤ n) (A : GL (Fin m) ℝ) :
    orthogonalPart (stabilize ℝ m n h A) =
      MonoidHom.natLERec orthogonalGroup.stabilize m n h (orthogonalPart A) := by
  induction n, h using Nat.le_induction with
  | base =>
    rw [DirectedSystem.map_self (f := fun n m h => ⇑(stabilize ℝ n m h)) A,
      DirectedSystem.map_self
        (f := fun i j h => ⇑(MonoidHom.natLERec orthogonalGroup.stabilize i j h))]
  | succ n h ih =>
    rw [MonoidHom.natLERec_apply, Nat.leRecOn_succ h, ← MonoidHom.natLERec_apply, ← ih,
      ← orthogonalPart_stabilizeSucc]
    exact congrArg orthogonalPart (Nat.leRecOn_succ (C := fun k => GL (Fin k) ℝ) h A)

end GeneralLinearGroup

namespace StableGeneralLinearGroup

open StableOrthogonalGroup (toGL)

/-- **The determinant** of an element of `GL_∞(ℝ)`. -/
def det : StableGeneralLinearGroup ℝ →* ℝ where
  toFun := DirectLimit.lift _ (fun n A => (A : Matrix (Fin n) (Fin n) ℝ).det)
    fun _ _ h A => (GeneralLinearGroup.det_stabilize h A).symm
  map_one' := by
    rw [DirectLimit.one_def (f := GeneralLinearGroup.stabilize ℝ) 0]
    exact det_one
  map_mul' := DirectLimit.induction₂ _ fun n A B => by
    rw [DirectLimit.mul_def]
    exact det_mul (A : Matrix (Fin n) (Fin n) ℝ) B

theorem det_of (n : ℕ) (A : GL (Fin n) ℝ) :
    det (of ℝ n A) = (A : Matrix (Fin n) (Fin n) ℝ).det :=
  rfl

theorem continuous_det : Continuous det :=
  continuous_iff.2 fun _ => Units.continuous_val.matrix_det

theorem det_ne_zero (x : StableGeneralLinearGroup ℝ) : det x ≠ 0 :=
  (Group.isUnit x).map det |>.ne_zero

/-- **The orthogonal part** of an element of `GL_∞(ℝ)`. -/
def orthogonalPart : StableGeneralLinearGroup ℝ → StableOrthogonalGroup :=
  DirectLimit.lift _ (fun n A => ⟦⟨n, GeneralLinearGroup.orthogonalPart A⟩⟧) fun m n h A => by
    rw [GeneralLinearGroup.orthogonalPart_stabilize]
    exact (DirectLimit.mk_apply (f := MonoidHom.natLERec orthogonalGroup.stabilize) m n _ h).symm

/-- **The orthogonal part depends continuously on the element.** -/
theorem continuous_orthogonalPart : Continuous orthogonalPart :=
  continuous_iff.2 fun _ => (continuous_quot_mk.comp continuous_sigmaMk).comp
    GeneralLinearGroup.continuous_orthogonalPart

/-- The orthogonal part in other orthonormal bases. -/
theorem orthogonalPart_mul_mul (k l : StableOrthogonalGroup) (x : StableGeneralLinearGroup ℝ) :
    orthogonalPart (toGL k * x * toGL l) = k * orthogonalPart x * l := by
  obtain ⟨m, R, S, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ k l
  obtain ⟨n, A, rfl⟩ := DirectLimit.exists_eq_mk _ x
  have hO := DirectLimit.mk_apply (f := MonoidHom.natLERec orthogonalGroup.stabilize) m (max m n)
    (h := le_max_left m n)
  rw [← hO R, ← hO S,
    ← DirectLimit.mk_apply (f := GeneralLinearGroup.stabilize ℝ) n (max m n) A (le_max_right m n)]
  generalize MonoidHom.natLERec orthogonalGroup.stabilize m (max m n) (le_max_left m n) R = R,
    MonoidHom.natLERec orthogonalGroup.stabilize m (max m n) (le_max_left m n) S = S,
    GeneralLinearGroup.stabilize ℝ n (max m n) (le_max_right m n) A = A
  show orthogonalPart (of ℝ _ (Unitary.toUnits R) * of ℝ _ A * of ℝ _ (Unitary.toUnits S)) = _
  rw [← map_mul, ← map_mul]
  refine (congrArg (fun B => (⟦⟨max m n, B⟩⟧ : StableOrthogonalGroup))
    (GeneralLinearGroup.orthogonalPart_mul_mul R S A)).trans ?_
  rw [← DirectLimit.mul_def, ← DirectLimit.mul_def]
  rfl

end StableGeneralLinearGroup

end Matrix

namespace StableOrthogonalGroup

open Matrix

/-- The inclusion `O → GL_∞(ℝ)` is a homomorphism. -/
def toGLHom : StableOrthogonalGroup →* StableGeneralLinearGroup ℝ where
  toFun := toGL
  map_one' := DirectLimit.lift_one (f := MonoidHom.natLERec orthogonalGroup.stabilize)
    (fun n => (StableGeneralLinearGroup.of ℝ n).comp Unitary.toUnits) _
  map_mul' := DirectLimit.lift_mul (f := MonoidHom.natLERec orthogonalGroup.stabilize)
    (fun n => (StableGeneralLinearGroup.of ℝ n).comp Unitary.toUnits) _

/-- The determinants of the stable orthogonal group are `1` and `-1`. -/
theorem det_toGL (k : StableOrthogonalGroup) :
    (toGL k).det = 1 ∨ (toGL k).det = -1 := by
  obtain ⟨n, A, rfl⟩ := DirectLimit.exists_eq_mk _ k
  refine mul_self_eq_one_iff.1 ?_
  have h := congrArg det ((mem_orthogonalGroup_iff _ _).1 A.2)
  rwa [det_mul, det_transpose, det_one] at h

/-- Both determinants occur. -/
theorem exists_det_toGL_eq_neg_one : ∃ k : StableOrthogonalGroup, (toGL k).det = -1 :=
  ⟨⟦⟨1, -1⟩⟧, (StableGeneralLinearGroup.det_of 1 (Unitary.toUnits (-1))).trans (by
    show det (-1 : Matrix (Fin 1) (Fin 1) ℝ) = -1
    simp)⟩

/-- **The stable orthogonal group is a topological group.** -/
theorem isTopologicalGroup : IsTopologicalGroup StableOrthogonalGroup :=
  have := StableGeneralLinearGroup.isTopologicalGroup
  isClosedEmbedding_toGL.isInducing.topologicalGroup toGLHom

end StableOrthogonalGroup

namespace Matrix

private theorem det_natLERec_stabilize {m n : ℕ} (h : m ≤ n) (A : orthogonalGroup (Fin m) ℝ) :
    (MonoidHom.natLERec orthogonalGroup.stabilize m n h A : Matrix (Fin n) (Fin n) ℝ).det =
      (A : Matrix (Fin m) (Fin m) ℝ).det := by
  induction n, h using Nat.le_induction with
  | base => simp only [MonoidHom.natLERec, Nat.leRecOn_self, MonoidHom.id_apply]
  | succ n h ih =>
    rw [MonoidHom.natLERec_apply, Nat.leRecOn_succ h, ← MonoidHom.natLERec_apply, ← ih]
    simp [orthogonalGroup.stabilize, stabilize]

private theorem toOrthogonalGroup_natLERec {m n : ℕ} (h : m ≤ n)
    (A : specialOrthogonalGroup (Fin m) ℝ) :
    specialOrthogonalGroup.toOrthogonalGroup n
        (MonoidHom.natLERec specialOrthogonalGroup.stabilize m n h A) =
      MonoidHom.natLERec orthogonalGroup.stabilize m n h
        (specialOrthogonalGroup.toOrthogonalGroup m A) := by
  induction n, h using Nat.le_induction with
  | base => simp only [MonoidHom.natLERec, Nat.leRecOn_self, MonoidHom.id_apply]
  | succ n h ih =>
    rw [MonoidHom.natLERec_apply, Nat.leRecOn_succ h, ← MonoidHom.natLERec_apply,
      MonoidHom.natLERec_apply _ m (n + 1), Nat.leRecOn_succ h, ← MonoidHom.natLERec_apply, ← ih]
    rfl

end Matrix

namespace StableSpecialOrthogonalGroup

open Matrix

/-- The inclusion `SO → O` of the stable groups. -/
def inclusion : StableSpecialOrthogonalGroup →ₜ* StableOrthogonalGroup where
  toFun := DirectLimit.lift _
    (fun n A => ⟦⟨n, specialOrthogonalGroup.toOrthogonalGroup n A⟩⟧) fun m n h A => by
      rw [toOrthogonalGroup_natLERec]
      exact (DirectLimit.mk_apply (f := MonoidHom.natLERec orthogonalGroup.stabilize) m n _ h).symm
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.2 <| continuous_sigma fun n =>
    (continuous_quot_mk.comp continuous_sigmaMk).comp
      (specialOrthogonalGroup.continuous_toOrthogonalGroup n)
  map_one' := by
    rw [DirectLimit.one_def (f := MonoidHom.natLERec specialOrthogonalGroup.stabilize) 0]
    exact (DirectLimit.one_def (f := MonoidHom.natLERec orthogonalGroup.stabilize) 0).symm
  map_mul' := DirectLimit.induction₂ _ fun n A B => by
    rw [DirectLimit.mul_def]
    exact (DirectLimit.mul_def (f := MonoidHom.natLERec orthogonalGroup.stabilize) n
      (specialOrthogonalGroup.toOrthogonalGroup n A)
      (specialOrthogonalGroup.toOrthogonalGroup n B)).symm

/-- **`SO` is the subgroup of determinant `1` of `O`.** -/
theorem exists_inclusion_eq_iff {k : StableOrthogonalGroup} :
    (∃ x, inclusion x = k) ↔ k.toGL.det = 1 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨n, A, rfl⟩ := DirectLimit.exists_eq_mk _ x
    exact (mem_specialOrthogonalGroup_iff.1 A.2).2
  · obtain ⟨n, A, rfl⟩ := DirectLimit.exists_eq_mk _ k
    exact fun h => ⟨⟦⟨n, A, mem_specialOrthogonalGroup_iff.2 ⟨A.2, h⟩⟩⟧, rfl⟩

/-- **The stable special orthogonal group is a closed subspace of the stable orthogonal group.** -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding inclusion := by
  have hc := compactSpace_specialOrthogonalGroup
  refine DirectLimit.isClosedEmbedding_of_stages (fun x y h => ?_)
    (fun n => specialOrthogonalGroup.toOrthogonalGroup n)
    specialOrthogonalGroup.continuous_toOrthogonalGroup (fun n x => rfl) fun n y x h => ?_
  · obtain ⟨k, A, B, rfl, rfl⟩ := DirectLimit.exists_eq_mk₂ _ x y
    exact congrArg (fun A => (⟦⟨k, A⟩⟧ : StableSpecialOrthogonalGroup))
      (Subtype.ext (congrArg Units.val ((StableGeneralLinearGroup.isClosedEmbedding_of k).injective
        (congrArg StableOrthogonalGroup.toGL h))))
  · obtain ⟨m, B, rfl⟩ := DirectLimit.exists_eq_mk _ x
    obtain ⟨k, hm, hn, hk⟩ := Quotient.exact h
    refine ⟨⟨y, mem_specialOrthogonalGroup_iff.2 ⟨y.2, ?_⟩⟩, rfl⟩
    rw [← det_natLERec_stabilize hn, ← hk, det_natLERec_stabilize hm]
    exact (mem_specialOrthogonalGroup_iff.1 B.2).2

/-- **The stable special orthogonal group is a topological group.** -/
theorem isTopologicalGroup : IsTopologicalGroup StableSpecialOrthogonalGroup :=
  have := StableOrthogonalGroup.isTopologicalGroup
  isClosedEmbedding_inclusion.isInducing.topologicalGroup inclusion

end StableSpecialOrthogonalGroup
