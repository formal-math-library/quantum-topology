/-
Hermitian bundles with unitary connection by transition matrices, and their smooth sections.
-/
import Canon.Lemmas.Manifold.LeviCivitaSmooth
import Canon.Lemmas.Manifold.MatrixEntries
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary connections over a cover

A cover with a chosen index at each point carries Hermitian bundles given by unitary transition
matrices, as `Manifold.SpincStructureFour` gives the spinor bundles, and unitary connections on
them given by skew matrices of one-forms.  A section is given at each point in the chosen frame.

## Main definitions

* `Manifold.FrameCover M`, `Manifold.UnitaryConnection U κ`.
* `UnitaryConnection.coordIn`, `sections`, `nabla`.

## Main results

* `UnitaryConnection.nabla_coordChange`: the covariant derivative does not depend on the frame.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

/-- An open cover with a chosen member at each point. -/
structure FrameCover (M : Type) [TopologicalSpace M] where
  /-- The indices. -/
  Index : Type
  /-- The open sets. -/
  baseSet : Index → Set M
  /-- They are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The chosen member at a point. -/
  indexAt : M → Index
  /-- It contains the point. -/
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

variable (n) in
/-- A Hermitian bundle with unitary connection over the cover `U`, by transition matrices and
matrices of connection forms; the coordinates in the frame `j` times `coord i j` are those in the
frame `i`. -/
structure UnitaryConnection [IsManifold (𝓡 n) ∞ M] (U : FrameCover M) (κ : Type) [Fintype κ]
    [DecidableEq κ] where
  /-- The transition matrices. -/
  coord : U.Index → U.Index → M → Matrix κ κ ℂ
  /-- They are unitary. -/
  coord_mem_unitaryGroup : ∀ i j, ∀ x ∈ U.baseSet i ∩ U.baseSet j,
    coord i j x ∈ unitaryGroup κ ℂ
  /-- The cocycle law. -/
  coord_mul : ∀ i j k, ∀ x ∈ U.baseSet i ∩ U.baseSet j ∩ U.baseSet k,
    coord i j x * coord j k x = coord i k x
  /-- They are smooth. -/
  contMDiffOn_coord : ∀ i j a b,
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun x => coord i j x a b) (U.baseSet i ∩ U.baseSet j)
  /-- The matrices of the connection forms. -/
  form : U.Index → (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix κ κ ℂ
  /-- They are skew. -/
  conjTranspose_form : ∀ i, ∀ x ∈ U.baseSet i, ∀ v, (form i x v)ᴴ = -form i x v
  /-- They are smooth. -/
  contMDiffAt_form : ∀ i, ∀ x ∈ U.baseSet i, ∀ V : Π y : M, TangentSpace (𝓡 n) y,
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ a b, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun y => form i y (V y) a b) x
  /-- They change as connection forms do. -/
  form_coordChange : ∀ i j, ∀ x ∈ U.baseSet i ∩ U.baseSet j, ∀ v a b,
    (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => coord i j y a b) x v) +
      (form i x v * coord i j x) a b = (coord i j x * form j x v) a b

namespace UnitaryConnection

variable {U : FrameCover M} {κ : Type} [Fintype κ] [DecidableEq κ]
  (C : UnitaryConnection n U κ)

/-- The coordinates in the frame `i` of a family of vectors given in the chosen frames. -/
def coordIn (i : U.Index) (ψ : M → κ → ℂ) (x : M) : κ → ℂ :=
  C.coord i (U.indexAt x) x *ᵥ ψ x

/-- The smooth sections. -/
def sections : Submodule ℂ (M → κ → ℂ) where
  carrier := {ψ | ∀ i, ContMDiffOn (𝓡 n) 𝓘(ℝ, κ → ℂ) ∞ (C.coordIn i ψ) (U.baseSet i)}
  add_mem' {ψ φ} hψ hφ i := ((hψ i).add (hφ i)).congr fun x _ => by simp [coordIn, mulVec_add]
  zero_mem' i := (contMDiffOn_const (c := (0 : κ → ℂ))).congr fun x _ => by simp [coordIn]
  smul_mem' c ψ hψ i :=
    ((c • ContinuousLinearMap.id ℝ (κ → ℂ)).contMDiff.comp_contMDiffOn (hψ i)).congr
      fun x _ => by simp [coordIn, mulVec_smul]

/-- A transition matrix of a frame to itself is the unit. -/
theorem coord_self {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) : C.coord i i x = 1 := by
  have h := C.coord_mul i i i x ⟨⟨hx, hx⟩, hx⟩
  have hu := Unitary.star_mul_self_of_mem (C.coord_mem_unitaryGroup i i x ⟨hx, hx⟩)
  calc C.coord i i x = star (C.coord i i x) * (C.coord i i x * C.coord i i x) := by
        rw [← mul_assoc, hu, one_mul]
    _ = 1 := by rw [h, hu]

/-- The adjoint of a transition matrix is the transition back. -/
theorem conjTranspose_coord {i j : U.Index} {x : M} (hi : x ∈ U.baseSet i)
    (hj : x ∈ U.baseSet j) : (C.coord i j x)ᴴ = C.coord j i x := by
  have hu : (C.coord i j x)ᴴ * C.coord i j x = 1 :=
    Unitary.star_mul_self_of_mem (C.coord_mem_unitaryGroup i j x ⟨hi, hj⟩)
  calc (C.coord i j x)ᴴ = (C.coord i j x)ᴴ * (C.coord i j x * C.coord j i x) := by
        rw [C.coord_mul i j i x ⟨⟨hi, hj⟩, hi⟩, C.coord_self hi, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hu, Matrix.one_mul]

/-- Coordinates in two frames. -/
theorem coordIn_eq_mulVec {i j : U.Index} {x : M} (hi : x ∈ U.baseSet i) (hj : x ∈ U.baseSet j)
    (ψ : M → κ → ℂ) : C.coordIn i ψ x = C.coord i j x *ᵥ C.coordIn j ψ x := by
  rw [coordIn, coordIn, mulVec_mulVec, C.coord_mul i j _ x ⟨⟨hi, hj⟩, U.mem_baseSet_at x⟩]

/-- The coordinates in the chosen frame are the values. -/
theorem coordIn_indexAt (ψ : M → κ → ℂ) (x : M) : C.coordIn (U.indexAt x) ψ x = ψ x := by
  rw [coordIn, C.coord_self (U.mem_baseSet_at x), one_mulVec]

/-- The coordinates of a section are differentiable. -/
theorem mdifferentiableAt_coordIn {ψ : M → κ → ℂ} (hψ : ψ ∈ C.sections) {i : U.Index} {x : M}
    (hx : x ∈ U.baseSet i) : MDifferentiableAt (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x :=
  ((hψ i).contMDiffAt ((U.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)

/-- The covariant derivative in the frame `i`. -/
def nabla (i : U.Index) (ψ : M → κ → ℂ) (x : M) (v : TangentSpace (𝓡 n) x) : κ → ℂ :=
  (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x v) +
    C.form i x v *ᵥ C.coordIn i ψ x

/-- The covariant derivative is additive in the vector. -/
theorem nabla_add (i : U.Index) (ψ : M → κ → ℂ) (x : M) (v w : TangentSpace (𝓡 n) x) :
    C.nabla i ψ x (v + w) = C.nabla i ψ x v + C.nabla i ψ x w := by
  simp only [nabla, map_add, add_mulVec]
  exact add_add_add_comm _ _ _ _

/-- The covariant derivative is homogeneous in the vector. -/
theorem nabla_smul (i : U.Index) (ψ : M → κ → ℂ) (x : M) (c : ℝ) (v : TangentSpace (𝓡 n) x) :
    C.nabla i ψ x (c • v) = c • C.nabla i ψ x v := by
  simp only [nabla, map_smul, smul_mulVec]
  exact (smul_add c _ _).symm

/-- **The covariant derivative does not depend on the frame.** -/
theorem nabla_coordChange {i j : U.Index} {x : M} (hi : x ∈ U.baseSet i) (hj : x ∈ U.baseSet j)
    {ψ : M → κ → ℂ} (hψ : ψ ∈ C.sections) (v : TangentSpace (𝓡 n) x) :
    C.nabla i ψ x v = C.coord i j x *ᵥ C.nabla j ψ x v := by
  have hW : U.baseSet i ∩ U.baseSet j ∈ 𝓝 x :=
    ((U.isOpen_baseSet i).inter (U.isOpen_baseSet j)).mem_nhds ⟨hi, hj⟩
  have hP : ∀ a b, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coord i j y a b) x := fun a b =>
    ((C.contMDiffOn_coord i j a b).contMDiffAt hW).mdifferentiableAt (by simp)
  have hu : ∀ (k : U.Index), x ∈ U.baseSet k → ∀ b,
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coordIn k ψ y b) x
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) b).comp
          (mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn k ψ) x)) := fun k hk b =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) b).hasFDerivAt.hasMFDerivAt.comp x
      (C.mdifferentiableAt_coordIn hψ hk).hasMFDerivAt)
  have key : ∀ a, (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x v) a =
      ∑ b, ((show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coord i j y a b) x v) *
          C.coordIn j ψ x b +
        C.coord i j x a b *
          (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn j ψ) x v) b) := fun a => by
    have hprod : ∀ b, HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℂ)
        (fun y => C.coord i j y a b * C.coordIn j ψ y b) x
        ((show TangentSpace (𝓡 n) x →L[ℝ] ℂ from C.coord i j x a b •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) b).comp
            (show TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ from
              mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn j ψ) x))) +
          (show TangentSpace (𝓡 n) x →L[ℝ] ℂ from C.coordIn j ψ x b •
            (show TangentSpace (𝓡 n) x →L[ℝ] ℂ from
              mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coord i j y a b) x))) := fun b =>
      (hP a b).hasMFDerivAt.mul (hu j hj b)
    have hsum := HasMFDerivAt.sum (t := Finset.univ) fun b _ => hprod b
    have hev : (fun y => C.coordIn i ψ y a) =ᶠ[𝓝 x]
        ∑ b, fun y => C.coord i j y a b * C.coordIn j ψ y b := by
      filter_upwards [hW] with y hy
      rw [C.coordIn_eq_mulVec hy.1 hy.2, Finset.sum_apply]
      rfl
    have h := congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] ℂ => L v)
      (hasMFDerivAt_unique (hu i hi a) (hsum.congr_of_eventuallyEq hev))
    refine h.trans ((_root_.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => ?_))
    exact (add_comm _ _).trans (congrArg₂ (· + ·) (mul_comm _ _) rfl)
  funext a
  have hf : ∀ b, (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => C.coord i j y a b) x v) =
      (C.coord i j x * C.form j x v) a b - (C.form i x v * C.coord i j x) a b := fun b =>
    eq_sub_of_add_eq (C.form_coordChange i j x ⟨hi, hj⟩ v a b)
  set d : κ → ℂ := mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn j ψ) x v
  show (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x v) a +
      (C.form i x v *ᵥ C.coordIn i ψ x) a =
    (C.coord i j x *ᵥ (d + C.form j x v *ᵥ C.coordIn j ψ x)) a
  rw [key, C.coordIn_eq_mulVec hi hj, mulVec_add, mulVec_mulVec, mulVec_mulVec]
  simp only [hf, Pi.add_apply, mulVec, dotProduct, Finset.sum_add_distrib, sub_mul,
    Finset.sum_sub_distrib]
  ring

/-- The covariant derivative is additive in the section. -/
theorem nabla_add_section {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) {ψ φ : M → κ → ℂ}
    (hψ : ψ ∈ C.sections) (hφ : φ ∈ C.sections) (v : TangentSpace (𝓡 n) x) :
    C.nabla i (ψ + φ) x v = C.nabla i ψ x v + C.nabla i φ x v := by
  have e : C.coordIn i (ψ + φ) = C.coordIn i ψ + C.coordIn i φ :=
    funext fun y => by simp [coordIn, mulVec_add]
  have h : (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i (ψ + φ)) x v) =
      (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x v) +
        (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i φ) x v) := by
    rw [e]
    exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ => L v)
      (mfderiv_add (C.mdifferentiableAt_coordIn hψ hx) (C.mdifferentiableAt_coordIn hφ hx))
  refine (congrArg₂ (· + ·) h ?_).trans (add_add_add_comm _ _ _ _)
  rw [e, Pi.add_apply, mulVec_add]

/-- The covariant derivative commutes with complex scalars. -/
theorem nabla_smul_section {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) {ψ : M → κ → ℂ}
    (hψ : ψ ∈ C.sections) (c : ℂ) (v : TangentSpace (𝓡 n) x) :
    C.nabla i (c • ψ) x v = c • C.nabla i ψ x v := by
  set L : (κ → ℂ) →L[ℝ] κ → ℂ := c • ContinuousLinearMap.id ℝ (κ → ℂ)
  have e : C.coordIn i (c • ψ) = L ∘ C.coordIn i ψ :=
    funext fun y => by simp [coordIn, mulVec_smul, L]
  have h : mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (L ∘ C.coordIn i ψ) x =
      L.comp (show TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ from
        mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x) :=
    (L.hasFDerivAt.hasMFDerivAt.comp x (C.mdifferentiableAt_coordIn hψ hx).hasMFDerivAt).mfderiv
  have h' : (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i (c • ψ)) x v) =
      c • (show κ → ℂ from mfderiv (𝓡 n) 𝓘(ℝ, κ → ℂ) (C.coordIn i ψ) x v) := by
    rw [e]
    exact congrArg (fun L : TangentSpace (𝓡 n) x →L[ℝ] κ → ℂ => L v) h
  refine (congrArg₂ (· + ·) h' ?_).trans (smul_add c _ _).symm
  rw [e, Function.comp_apply, ← mulVec_smul]
  rfl

/-- The covariant derivative of a section along a smooth field is smooth. -/
theorem contMDiffAt_nabla {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) {ψ : M → κ → ℂ}
    (hψ : ψ ∈ C.sections) {V : Π y : M, TangentSpace (𝓡 n) y}
    (hV : ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) x) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, κ → ℂ) ∞ (fun y => C.nabla i ψ y (V y)) x := by
  refine (contMDiffAt_mfderiv_section (U.isOpen_baseSet i) hx (hψ i) hV).add
    (contMDiffAt_pi_space.2 fun a => ?_)
  have hu := contMDiffAt_pi_space.1 ((hψ i).contMDiffAt ((U.isOpen_baseSet i).mem_nhds hx))
  simp only [mulVec, dotProduct]
  exact ContMDiffAt.sum fun b _ => ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
    ((C.contMDiffAt_form i x hx V hV a b).prodMk_space (hu b))

end UnitaryConnection

end Manifold
