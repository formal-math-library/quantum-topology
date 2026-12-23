/-
The orthogonal projection onto the range of an injective linear map, and some determinants.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant

/-!
# The projection onto the range of an injective linear map

For a linear map `A : E → V` of inner product spaces whose Gram map `A† A` is invertible,
`C = (A† A)⁻¹ A†` is the left inverse of `A` that kills the orthogonal complement of the range,
and `A C` is the orthogonal projection onto the range.  They depend smoothly on `A`.

## Main results

* `AngularForm.leftInv_comp_self`, `AngularForm.rangeProj_comp`: the laws.
* `AngularForm.contDiffOn_leftInv`: smoothness on the maps with invertible Gram map.
* `AngularForm.det_prodBlock`: the determinant of a block map with identity in the first block.
-/

open Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace AngularForm

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The adjoint as a continuous linear map between spaces of linear maps. -/
def adjointCLM : (E →L[ℝ] V) →L[ℝ] (V →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => ContinuousLinearMap.adjoint A
      map_add' := fun A B => map_add _ A B
      map_smul' := fun c A => by simp }

theorem adjointCLM_apply (A : E →L[ℝ] V) : adjointCLM A = ContinuousLinearMap.adjoint A := rfl

/-- The Gram map `A† A`. -/
def gramMap (A : E →L[ℝ] V) : E →L[ℝ] E := adjointCLM A ∘L A

/-- The left inverse of `A` which kills the orthogonal complement of its range. -/
def leftInv (A : E →L[ℝ] V) : V →L[ℝ] E := Ring.inverse (gramMap A) ∘L adjointCLM A

/-- The orthogonal projection onto the range of `A`. -/
def rangeProj (A : E →L[ℝ] V) : V →L[ℝ] V := A ∘L leftInv A

/-- The maps with invertible Gram map. -/
def immersive : Set (E →L[ℝ] V) := {A | IsUnit (gramMap A)}

theorem contDiff_gramMap : ContDiff ℝ ∞ (gramMap : (E →L[ℝ] V) → E →L[ℝ] E) :=
  adjointCLM.contDiff.clm_comp contDiff_id

theorem isOpen_immersive : IsOpen (immersive : Set (E →L[ℝ] V)) :=
  Units.isOpen.preimage contDiff_gramMap.continuous

theorem mem_immersive_of_injective {A : E →L[ℝ] V} (hA : Function.Injective A) :
    A ∈ immersive := by
  have hi : Function.Injective (gramMap A) := by
    refine (injective_iff_map_eq_zero _).2 fun x hx => hA ?_
    rw [map_zero]
    have h : ⟪A x, A x⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← adjointCLM_apply,
        show adjointCLM A (A x) = gramMap A x from rfl, hx, inner_zero_left]
    exact inner_self_eq_zero.1 h
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hi, ?_⟩
  exact (LinearMap.injective_iff_surjective (f := (gramMap A : E →ₗ[ℝ] E))).1 hi

theorem leftInv_comp_self {A : E →L[ℝ] V} (hA : A ∈ immersive) :
    leftInv A ∘L A = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel (gramMap A) hA

theorem leftInv_apply_self {A : E →L[ℝ] V} (hA : A ∈ immersive) (x : E) :
    leftInv A (A x) = x :=
  DFunLike.congr_fun (leftInv_comp_self hA) x

theorem injective_of_mem_immersive {A : E →L[ℝ] V} (hA : A ∈ immersive) :
    Function.Injective A :=
  Function.LeftInverse.injective (leftInv_apply_self hA)

theorem rangeProj_apply (A : E →L[ℝ] V) (v : V) : rangeProj A v = A (leftInv A v) := rfl

theorem rangeProj_apply_self {A : E →L[ℝ] V} (hA : A ∈ immersive) (x : E) :
    rangeProj A (A x) = A x := by
  rw [rangeProj_apply, leftInv_apply_self hA]

theorem rangeProj_idem {A : E →L[ℝ] V} (hA : A ∈ immersive) (v : V) :
    rangeProj A (rangeProj A v) = rangeProj A v :=
  rangeProj_apply_self hA _

theorem leftInv_rangeProj {A : E →L[ℝ] V} (hA : A ∈ immersive) (v : V) :
    leftInv A (rangeProj A v) = leftInv A v :=
  leftInv_apply_self hA _

theorem leftInv_sub_rangeProj {A : E →L[ℝ] V} (hA : A ∈ immersive) (v : V) :
    leftInv A (v - rangeProj A v) = 0 := by
  rw [map_sub, leftInv_rangeProj hA, sub_self]

/-- A vector minus its projection is orthogonal to the range. -/
theorem inner_sub_rangeProj {A : E →L[ℝ] V} (hA : A ∈ immersive) (v : V) (x : E) :
    ⟪v - rangeProj A v, A x⟫ = 0 := by
  have h : adjointCLM A (rangeProj A v) = adjointCLM A v :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (gramMap A) hA) (adjointCLM A v)
  rw [← ContinuousLinearMap.adjoint_inner_left, ← adjointCLM_apply, map_sub, h, sub_self,
    inner_zero_left]

theorem norm_rangeProj_le {A : E →L[ℝ] V} (hA : A ∈ immersive) (v : V) :
    ‖rangeProj A v‖ ≤ ‖v‖ := by
  have h := inner_sub_rangeProj hA v (leftInv A v)
  rw [← rangeProj_apply, inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq] at h
  have h' := (real_inner_le_norm v (rangeProj A v))
  rw [h] at h'
  nlinarith [norm_nonneg (rangeProj A v), norm_nonneg v]

theorem contDiffOn_leftInv :
    ContDiffOn ℝ ∞ (leftInv : (E →L[ℝ] V) → V →L[ℝ] E) immersive := by
  intro A hA
  have h : ContDiffAt ℝ ∞ (Ring.inverse : (E →L[ℝ] E) → E →L[ℝ] E) (gramMap A) :=
    contDiffAt_ringInverse ℝ hA.unit
  exact ((h.comp A contDiff_gramMap.contDiffAt).clm_comp
    adjointCLM.contDiff.contDiffAt).contDiffWithinAt

theorem contDiffOn_rangeProj :
    ContDiffOn ℝ ∞ (rangeProj : (E →L[ℝ] V) → V →L[ℝ] V) immersive :=
  contDiffOn_id.clm_comp contDiffOn_leftInv

/-- The projection depends only on the range. -/
theorem rangeProj_comp {A : E →L[ℝ] V} (hA : A ∈ immersive) (T : E ≃L[ℝ] E) :
    rangeProj (A ∘L (T : E →L[ℝ] E)) = rangeProj A := by
  have hAT : A ∘L (T : E →L[ℝ] E) ∈ immersive :=
    mem_immersive_of_injective ((injective_of_mem_immersive hA).comp T.injective)
  ext v : 1
  set a := rangeProj (A ∘L (T : E →L[ℝ] E)) v
  set b := rangeProj A v
  obtain ⟨x, hx⟩ : ∃ x, A x = a - b :=
    ⟨T (leftInv (A ∘L (T : E →L[ℝ] E)) v) - leftInv A v, by
      simp [a, b, rangeProj_apply]⟩
  have ha := inner_sub_rangeProj hAT v (T.symm x)
  have hb := inner_sub_rangeProj hA v x
  have hab : ⟪a - b, a - b⟫ = 0 := by
    have h : A ((T : E →L[ℝ] E) (T.symm x)) = A x := by simp
    rw [ContinuousLinearMap.comp_apply, h] at ha
    rw [show a - b = (v - b) - (v - a) by abel, inner_sub_left,
      show (v - b) - (v - a) = a - b by abel, ← hx, ha, hb, sub_zero]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 hab)

/-- Composition with an isomorphism composes the left inverse with the inverse. -/
theorem leftInv_comp {A : E →L[ℝ] V} (hA : A ∈ immersive) (T : E ≃L[ℝ] E) :
    leftInv (A ∘L (T : E →L[ℝ] E)) = (T.symm : E →L[ℝ] E) ∘L leftInv A := by
  have hAT : A ∘L (T : E →L[ℝ] E) ∈ immersive :=
    mem_immersive_of_injective ((injective_of_mem_immersive hA).comp T.injective)
  ext v : 1
  refine injective_of_mem_immersive hAT ?_
  rw [← rangeProj_apply, rangeProj_comp hA T]
  simp [rangeProj_apply]

section Det

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [Module.Finite ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [Module.Finite ℝ Y]

/-- Sylvester's identity. -/
theorem det_one_add_comp_comm (f : X →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] X) :
    LinearMap.det (LinearMap.id + f ∘ₗ g) = LinearMap.det (LinearMap.id + g ∘ₗ f) := by
  classical
  let bX := Module.finBasis ℝ X
  let bY := Module.finBasis ℝ Y
  rw [← LinearMap.det_toMatrix bY, ← LinearMap.det_toMatrix bX, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bY bX bY,
    LinearMap.toMatrix_comp bX bY bX, Matrix.det_one_add_mul_comm]

/-- The determinant of `(η, ξ) ↦ (η + b ξ, c η + d ξ)`. -/
theorem det_prodBlock (b : Y →ₗ[ℝ] X) (c : X →ₗ[ℝ] Y) (d : Y →ₗ[ℝ] Y) :
    LinearMap.det ((LinearMap.fst ℝ X Y + b ∘ₗ LinearMap.snd ℝ X Y).prod
        (c ∘ₗ LinearMap.fst ℝ X Y + d ∘ₗ LinearMap.snd ℝ X Y)) =
      LinearMap.det (d - c ∘ₗ b) := by
  classical
  let bX := Module.finBasis ℝ X
  let bY := Module.finBasis ℝ Y
  have h : LinearMap.toMatrix (bX.prod bY) (bX.prod bY)
      ((LinearMap.fst ℝ X Y + b ∘ₗ LinearMap.snd ℝ X Y).prod
        (c ∘ₗ LinearMap.fst ℝ X Y + d ∘ₗ LinearMap.snd ℝ X Y)) =
      Matrix.fromBlocks 1 (LinearMap.toMatrix bY bX b) (LinearMap.toMatrix bX bY c)
        (LinearMap.toMatrix bY bY d) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (bX.prod bY), h, Matrix.det_fromBlocks_one₁₁,
    ← LinearMap.toMatrix_comp, ← map_sub, LinearMap.det_toMatrix]

/-- A change of coordinates on the range: the determinant of `η ↦ η + A ((S - 1) (C η))`. -/
theorem det_id_add_comp_sub {A : Y →ₗ[ℝ] X} {C : X →ₗ[ℝ] Y} (hC : C ∘ₗ A = LinearMap.id)
    (S : Y →ₗ[ℝ] Y) :
    LinearMap.det (LinearMap.id + A ∘ₗ (S - LinearMap.id) ∘ₗ C) = LinearMap.det S := by
  rw [det_one_add_comp_comm, LinearMap.comp_assoc, hC, LinearMap.comp_id,
    add_sub_cancel]

end Det

/-- The determinant with respect to a basis, as a continuous form. -/
def detForm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] {m : ℕ}
    (b : Basis (Fin m) ℝ X) : X [⋀^Fin m]→L[ℝ] ℝ where
  toMultilinearMap := b.det.toMultilinearMap
  cont := by
    change Continuous fun v => b.det v
    simp only [Basis.det_apply]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [Basis.toMatrix_apply]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp (continuous_apply j)
  map_eq_zero_of_eq' := b.det.map_eq_zero_of_eq'

theorem detForm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {m : ℕ} (b : Basis (Fin m) ℝ X) (v : Fin m → X) :
    detForm b v = b.det v := rfl

end AngularForm
