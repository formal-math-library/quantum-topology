/-
The coordinates of tuples of subspaces and of ranges of matrices.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.GoodPair
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Mathlib.Data.Matrix.Block

/-!
# Tuples and ranges

The projector of a tuple of subspaces is the block diagonal of their projectors, and the range of
a matrix is the orthogonal complement of the kernel of its adjoint.  So subspaces given by
matrices of constant rank with rational entries have rational coordinates, and rational functions
of such coordinates are rational.

## Main definitions

* `SkeinStructure.PlaneCurve.tupleProjector`: the blocks of a family of matrices.
* `SkeinStructure.PlaneCurve.componentMatrix`: one block, read off the coordinates.
* `SkeinStructure.PlaneCurve.rangeProjector`: the projector on the range of a matrix.

## Main results

* `SkeinStructure.PlaneCurve.subspaceCoord_tupleSubspace`.
* `SkeinStructure.PlaneCurve.subspaceCoord_range`,
  `SkeinStructure.PlaneCurve.isRationalOn_rangeProjector`.
* `SkeinStructure.PlaneCurve.isRationalOn_comp_matrixCoord`.
-/

open Set Module Matrix
open scoped ComplexOrder
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι κ σ : Type}

/-- The block diagonal matrix with the blocks `P a`. -/
def tupleProjector [DecidableEq β] (P : β → Matrix ι ι ℂ) : Matrix (β × ι) (β × ι) ℂ :=
  fun p q => if p.1 = q.1 then P p.1 p.2 q.2 else 0

/-- The block of one component in the coordinates of a tuple. -/
def componentMatrix (a : β) (x : (β × ι) × (β × ι) × Bool → ℝ) : Matrix ι ι ℂ :=
  (toMatrix x).submatrix (Prod.mk a) (Prod.mk a)

/-- The block projector acts factor by factor. -/
theorem tupleProjector_mulVec [Fintype β] [DecidableEq β] [Fintype ι] (P : β → Matrix ι ι ℂ)
    (v : β × ι → ℂ) (a : β) :
    (fun i => (tupleProjector P *ᵥ v) (a, i)) = P a *ᵥ fun i => v (a, i) := by
  funext i
  simp [tupleProjector, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul,
    Finset.sum_ite_eq]

/-- The block projector is rational when its blocks are. -/
theorem isRationalOn_tupleProjector [DecidableEq β] {P : (σ → ℝ) → β → Matrix ι ι ℂ}
    {X : Set (σ → ℝ)} (hP : ∀ a i k, IsRationalOn (fun x => P x a i k) X) (p q : β × ι) :
    IsRationalOn (fun x => tupleProjector (P x) p q) X := by
  by_cases h : p.1 = q.1
  · simpa [tupleProjector, h] using hP q.1 p.2 q.2
  · simpa [tupleProjector, h] using IsRationalOn.const 0 X

/-- The blocks of the coordinates are rational. -/
theorem isRationalOn_componentMatrix {X : Set ((β × ι) × (β × ι) × Bool → ℝ)} (a : β) (i k : ι) :
    IsRationalOn (fun x => componentMatrix a x i k) X :=
  IsRationalOn.coord X ((a, i), (a, k), false) ((a, i), (a, k), true)

/-- A rational function of the coordinates of a rational matrix is rational. -/
theorem isRationalOn_comp_matrixCoord [Finite ι] [Finite κ] {Y : Set (ι × κ × Bool → ℝ)}
    {φ : (ι × κ × Bool → ℝ) → ℂ} (hφ : IsRationalOn φ Y) {X : Set (σ → ℝ)}
    {A : (σ → ℝ) → Matrix ι κ ℂ} (hA : ∀ i k, IsRationalOn (fun x => A x i k) X)
    (h : ∀ x ∈ X, matrixCoord (A x) ∈ Y) : IsRationalOn (fun x => φ (matrixCoord (A x))) X := by
  let s : ι × κ × Bool → (ι × κ) × Bool := fun t => ((t.1, t.2.1), t.2.2)
  exact IsRationalOn.comp_realCoord (hφ.comp_coordMap s (Y := {z | z ∘ s ∈ Y}) fun z hz => hz)
    (f := fun x p => A x p.1 p.2) (fun p => hA p.1 p.2) h

section Tuple

variable [Fintype β] [DecidableEq β] [Fintype ι] [DecidableEq ι]

/-- The coordinates of a tuple of subspaces are those of the block diagonal of the projectors. -/
theorem subspaceCoord_tupleSubspace (F : β → Submodule ℂ (ι → ℂ)) :
    subspaceCoord (tupleSubspace F) =
      matrixCoord (tupleProjector fun a => toMatrix (subspaceCoord (F a))) := by
  set P := fun a => toMatrix (subspaceCoord (F a))
  refine subspaceCoord_eq_matrixCoord _ ?_ ?_ fun v => ?_
  · refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    funext ⟨a, i⟩
    refine congrFun (a := i) (f := fun i => (tupleProjector P *ᵥ (tupleProjector P *ᵥ v)) (a, i))
      (g := fun i => (tupleProjector P *ᵥ v) (a, i)) ?_
    simp only [tupleProjector_mulVec]
    rw [Matrix.mulVec_mulVec, toMatrix_subspaceCoord_mul_self]
  · ext p q
    by_cases h : p.1 = q.1
    · rw [Matrix.conjTranspose_apply, tupleProjector, tupleProjector, if_pos h.symm, if_pos h, h,
        ← Matrix.conjTranspose_apply]
      simp only [P, conjTranspose_toMatrix_subspaceCoord]
    · simp [tupleProjector, h, Ne.symm h]
  · have hmem : v ∈ tupleSubspace F ↔ ∀ a, (fun i => v (a, i)) ∈ F a := by
      simp [tupleSubspace, Submodule.mem_iInf]
      rfl
    rw [hmem]
    simp only [← toMatrix_subspaceCoord_mulVec_eq_self_iff]
    refine ⟨fun h a => ?_, fun h => funext fun ⟨a, i⟩ => ?_⟩
    · rw [← tupleProjector_mulVec P v a, h]
    · exact congrFun ((tupleProjector_mulVec P v a).trans (h a)) i

/-- The blocks of the coordinates of a product are those of its factors. -/
theorem componentMatrix_subspaceCoord (F : β → Submodule ℂ (ι → ℂ)) (a : β) :
    componentMatrix a (subspaceCoord (tupleSubspace F)) = toMatrix (subspaceCoord (F a)) := by
  rw [subspaceCoord_tupleSubspace, componentMatrix, toMatrix_matrixCoord]
  ext i k
  simp [tupleProjector]

end Tuple

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The orthogonal projector on the range of a matrix, of any rank.  For a matrix injective on the
subspace with projector `s`, `rangeProjector (A * s)` and `Constructible.imageProjector A s` have
the coordinates of the same image. -/
def rangeProjector (M : Matrix ι κ ℂ) : Matrix ι ι ℂ :=
  1 - kernelProjector Mᴴ

/-- The range of a matrix has the range projector. -/
theorem subspaceCoord_range (M : Matrix ι κ ℂ) :
    subspaceCoord (LinearMap.range M.toLin') = matrixCoord (rangeProjector M) := by
  classical
  set p := kernelProjector Mᴴ
  have hp : p * p = p := kernelProjector_mul_self _
  have hpH : pᴴ = p := conjTranspose_kernelProjector _
  have hMp : Mᴴ * p = 0 := Matrix.toLin'.injective <| LinearMap.ext fun v => by
    simp only [map_zero, LinearMap.zero_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    exact mulVec_kernelProjector_mulVec _ v
  have hpM : p * M = 0 := by
    simpa [hpH] using congrArg Matrix.conjTranspose hMp
  refine subspaceCoord_eq_matrixCoord _ ?_ (by simp [rangeProjector, hpH, p]) fun v => ?_
  · simp [rangeProjector, Matrix.sub_mul, Matrix.mul_sub, hp, p]
  rw [rangeProjector, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_self]
  change p *ᵥ v = 0 ↔ _
  have hle : LinearMap.range M.toLin' ≤ LinearMap.ker p.toLin' :=
    LinearMap.range_le_ker_iff.2 (by rw [← Matrix.toLin'_mul, hpM, map_zero])
  have hrange : LinearMap.range p.toLin' = LinearMap.ker Mᴴ.toLin' := by
    refine le_antisymm ?_ fun w hw => ⟨w, ?_⟩
    · rintro _ ⟨w, rfl⟩
      simpa using mulVec_kernelProjector_mulVec Mᴴ w
    · rw [Matrix.toLin'_apply]
      exact (kernelProjector_mulVec_eq_self_iff _ _).2 (by simpa using hw)
  have hdim : finrank ℂ (LinearMap.range M.toLin') = finrank ℂ (LinearMap.ker p.toLin') := by
    have h1 := LinearMap.finrank_range_add_finrank_ker p.toLin'
    have h2 := LinearMap.finrank_range_add_finrank_ker (Mᴴ).toLin'
    have h3 : finrank ℂ (LinearMap.range (Mᴴ).toLin') = finrank ℂ (LinearMap.range M.toLin') :=
      Matrix.rank_conjTranspose M
    rw [hrange] at h1
    rw [finrank_fintype_fun_eq_card] at h1 h2
    omega
  rw [Submodule.eq_of_le_of_finrank_eq hle hdim, LinearMap.mem_ker, Matrix.toLin'_apply]

/-- The coordinates of the image of a subspace, whatever the kernel of the matrix. -/
theorem subspaceCoord_map_eq_rangeProjector (A : Matrix κ ι ℂ) (W : Submodule ℂ (ι → ℂ)) :
    subspaceCoord (W.map A.toLin') =
      matrixCoord (rangeProjector (A * toMatrix (subspaceCoord W))) := by
  rw [← subspaceCoord_range (A * toMatrix (subspaceCoord W)), Matrix.toLin'_mul,
    LinearMap.range_comp, range_toMatrix_subspaceCoord]

omit [DecidableEq κ] in
/-- The range projector is rational where the rank is constant. -/
theorem isRationalOn_rangeProjector {X : Set (σ → ℝ)} {M : (σ → ℝ) → Matrix ι κ ℂ} {d : ℕ}
    (hM : ∀ i k, IsRationalOn (fun x => M x i k) X) (hd : ∀ x ∈ X, (M x).rank = d) (a b : ι) :
    IsRationalOn (fun x => rangeProjector (M x) a b) X := by
  classical
  exact (IsRationalOn.const ((1 : Matrix ι ι ℂ) a b) X).sub
    (isRationalOn_kernelProjector (M := fun x => (M x)ᴴ) (fun i k => (hM k i).conj)
      (fun x hx => (Matrix.rank_conjTranspose _).trans (hd x hx)) a b)

end SkeinStructure.PlaneCurve

end
