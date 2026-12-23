/-
The coordinates of pairs and of flags for the endpoint of the descent.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexFamily
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleRange
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Pairs as vectors

A pair of an operator and a covector is the vector of its matrix and of its values on the
standard basis, so the trace pairing becomes the dot product of vectors.  A flag is the vector of
the entries of the projectors of its members, which carries the Euler characteristic of the
corresponding set of tuples of subspaces.

## Main definitions

* `SkeinStructure.PlaneCurve.pairVec`, `SkeinStructure.PlaneCurve.vecMatrix`.
* `SkeinStructure.PlaneCurve.pairAct`: the action of a matrix on pairs.
* `SkeinStructure.PlaneCurve.flagVec`: the vector of a flag.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_eq_chi_flagVec`.
* `SkeinStructure.PlaneCurve.pairAct_dotProduct_pairAct`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι : Type}

/-- The vector of a pair. -/
def pairVec [Fintype ι] [DecidableEq ι] (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    (ι × ι) ⊕ ι → ℂ :=
  Sum.elim (fun t => LinearMap.toMatrix' a t.1 t.2) fun j => η (Pi.single j 1)

/-- The matrix in the vector of a pair. -/
def vecMatrix (w : (ι × ι) ⊕ ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => w (Sum.inl (i, j))

/-- The vector of the entries of the projectors of a family of subspaces. -/
def flagVec [Fintype ι] [DecidableEq ι] (F : β → Submodule ℂ (ι → ℂ)) : β × ι × ι → ℂ :=
  fun t => toMatrix (subspaceCoord (F t.1)) t.2.1 t.2.2

/-- The matrix of one member in the vector of a flag. -/
def memberMatrix (z : β × ι × ι → ℂ) (a : β) : Matrix ι ι ℂ :=
  Matrix.of fun i j => z (a, i, j)

variable [Fintype ι] [DecidableEq ι]

/-- The action of an invertible matrix on the vectors of pairs by change of coordinates. -/
def pairAct (g : Matrix ι ι ℂ) (w : (ι × ι) ⊕ ι → ℂ) : (ι × ι) ⊕ ι → ℂ :=
  Sum.elim (fun t => (g * vecMatrix w * g⁻¹) t.1 t.2) ((w ∘ Sum.inr) ᵥ* g⁻¹)

/-- A member is read back from the coordinates of a flag. -/
theorem memberMatrix_flagVec (F : β → Submodule ℂ (ι → ℂ)) (a : β) :
    memberMatrix (flagVec F) a = toMatrix (subspaceCoord (F a)) :=
  rfl

/-- The operator is read back from the coordinates of a pair. -/
theorem vecMatrix_pairVec (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) :
    vecMatrix (pairVec a η) = LinearMap.toMatrix' a :=
  rfl

/-- The vector part of a pair is its covector. -/
theorem pairVec_inr_dotProduct (a : End ℂ (ι → ℂ)) (η : Dual ℂ (ι → ℂ)) (v : ι → ℂ) :
    (pairVec a η ∘ Sum.inr) ⬝ᵥ v = η v :=
  LinearMap.congr_fun ((dotProductEquiv ℂ ι).apply_symm_apply η) v

/-- A pair is determined by its vector. -/
theorem pairVec_injective {a a' : End ℂ (ι → ℂ)} {η η' : Dual ℂ (ι → ℂ)}
    (h : pairVec a η = pairVec a' η') : a = a' ∧ η = η' :=
  ⟨LinearMap.toMatrix'.injective (by rw [← vecMatrix_pairVec a η, h, vecMatrix_pairVec]),
    LinearMap.ext fun v => by rw [← pairVec_inr_dotProduct a η, h, pairVec_inr_dotProduct]⟩

/-- Every vector is that of a pair. -/
theorem pairVec_vecMatrix (w : (ι × ι) ⊕ ι → ℂ) :
    pairVec (vecMatrix w).toLin' (dotProductEquiv ℂ ι (w ∘ Sum.inr)) = w := by
  funext t
  rcases t with ⟨i, j⟩ | j
  · simp [pairVec, vecMatrix]
  · simp [pairVec, dotProduct_single]

/-- The action conjugates the operator. -/
theorem vecMatrix_pairAct (g : Matrix ι ι ℂ) (w : (ι × ι) ⊕ ι → ℂ) :
    vecMatrix (pairAct g w) = g * vecMatrix w * g⁻¹ :=
  rfl

/-- The action moves the covector by the inverse. -/
theorem pairAct_inr (g : Matrix ι ι ℂ) (w : (ι × ι) ⊕ ι → ℂ) :
    pairAct g w ∘ Sum.inr = (w ∘ Sum.inr) ᵥ* g⁻¹ :=
  rfl

/-- The identity acts trivially. -/
theorem pairAct_one (w : (ι × ι) ⊕ ι → ℂ) : pairAct 1 w = w := by
  funext t
  rcases t with ⟨i, j⟩ | j <;> simp [pairAct, vecMatrix]

/-- The action is multiplicative. -/
theorem pairAct_mul (g h : Matrix ι ι ℂ) (w : (ι × ι) ⊕ ι → ℂ) :
    pairAct (g * h) w = pairAct g (pairAct h w) := by
  funext t
  rcases t with ⟨i, j⟩ | j
  · show (g * h * vecMatrix w * (g * h)⁻¹) i j = (g * (h * vecMatrix w * h⁻¹) * g⁻¹) i j
    simp only [Matrix.mul_inv_rev, mul_assoc]
  · show ((w ∘ Sum.inr) ᵥ* (g * h)⁻¹) j = ((w ∘ Sum.inr) ᵥ* h⁻¹ ᵥ* g⁻¹) j
    rw [Matrix.mul_inv_rev, vecMul_vecMul]

/-- The dot product of pairs is invariant for contragredient changes of coordinates. -/
theorem pairAct_dotProduct_pairAct {g : Matrix ι ι ℂ} (hg : IsUnit g.det)
    (v w : (ι × ι) ⊕ ι → ℂ) : pairAct g v ⬝ᵥ pairAct g⁻¹ᵀ w = v ⬝ᵥ w := by
  have htr : ∀ A B : Matrix ι ι ℂ, ∑ t : ι × ι, A t.1 t.2 * B t.1 t.2 = (A * Bᵀ).trace :=
    fun A B => by simp [Fintype.sum_prod_type, Matrix.trace, Matrix.mul_apply]
  have hinv : g⁻¹ᵀ⁻¹ = gᵀ := by rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv g hg]
  have hsplit : ∀ u u' : (ι × ι) ⊕ ι → ℂ, u ⬝ᵥ u' =
      (vecMatrix u * (vecMatrix u')ᵀ).trace + (u ∘ Sum.inr) ⬝ᵥ (u' ∘ Sum.inr) := fun u u' => by
    rw [← htr, dotProduct, Fintype.sum_sum_type]
    rfl
  rw [hsplit, hsplit, vecMatrix_pairAct, vecMatrix_pairAct, pairAct_inr, pairAct_inr, hinv,
    transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, vecMul_transpose,
    ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul g hg, one_mulVec]
  congr 1
  rw [show g * vecMatrix v * g⁻¹ * (g * ((vecMatrix w)ᵀ * g⁻¹)) =
    g * (vecMatrix v * (g⁻¹ * g) * (vecMatrix w)ᵀ) * g⁻¹ by simp only [mul_assoc],
    nonsing_inv_mul g hg, mul_one, Matrix.trace_mul_comm, ← mul_assoc, nonsing_inv_mul g hg,
    one_mul]

section Coordinates

variable [Fintype β] [DecidableEq β]

/-- **Flags as vectors.**  A constructible set of tuples of subspaces has the Euler characteristic
of the vectors of its flags. -/
theorem subspaceChi_eq_chi_flagVec {S : Set (Submodule ℂ (β × ι → ℂ))}
    (hS : IsConstructible (subspaceCoord '' S))
    (hsub : ∀ P ∈ S, ∃ F : β → Submodule ℂ (ι → ℂ), P = tupleSubspace F) :
    IsConstructible (complexCoord ⁻¹' (flagVec '' {F | tupleSubspace F ∈ S})) ∧
      chi (complexCoord ⁻¹' (flagVec '' {F | tupleSubspace F ∈ S})) = subspaceChi S := by
  classical
  set Y := complexCoord ⁻¹' (flagVec '' {F | tupleSubspace F ∈ S}) with hY
  let f : ((β × ι) × (β × ι) × Bool → ℝ) → (β × ι × ι) × Bool → ℝ := fun x =>
    realCoord fun t => componentMatrix t.1 x t.2.1 t.2.2
  let g : ((β × ι × ι) × Bool → ℝ) → (β × ι) × (β × ι) × Bool → ℝ := fun z =>
    matrixCoord (tupleProjector (memberMatrix (complexCoord z)))
  have hf : IsRegularOn f (subspaceCoord '' S) :=
    isRegularOn_realCoord fun t => isRationalOn_componentMatrix t.1 t.2.1 t.2.2
  have hg : ∀ Z, IsRegularOn g Z := fun Z => isRegularOn_matrixCoord fun i k =>
    isRationalOn_tupleProjector (fun a i k => isRationalOn_complexCoord Z (a, i, k)) i k
  have hfF : ∀ F : β → Submodule ℂ (ι → ℂ),
      f (subspaceCoord (tupleSubspace F)) = realCoord (flagVec F) := fun F => by
    simp only [f, componentMatrix_subspaceCoord]
    rfl
  have hgF : ∀ F : β → Submodule ℂ (ι → ℂ),
      g (realCoord (flagVec F)) = subspaceCoord (tupleSubspace F) := fun F => by
    simp only [g, complexCoord_realCoord, subspaceCoord_tupleSubspace]
    rfl
  -- vectors of projectors
  let R : Set ((β × ι × ι) × Bool → ℝ) := {z | ∀ a : β,
    memberMatrix (complexCoord z) a * memberMatrix (complexCoord z) a =
      memberMatrix (complexCoord z) a ∧
    (memberMatrix (complexCoord z) a)ᴴ = memberMatrix (complexCoord z) a}
  have hR : IsConstructible R := by
    have hZ : ∀ φ : ((β × ι × ι) × Bool → ℝ) → ℂ, IsRationalOn φ univ →
        IsConstructible {z | φ z = 0} := fun φ hφ => by
      simpa using hφ.isConstructible_zeros isConstructible_univ
    have hent := fun a i j => isRationalOn_complexCoord
      (univ : Set ((β × ι × ι) × Bool → ℝ)) (a, i, j)
    let φ : (β × ι × ι) × Bool → ((β × ι × ι) × Bool → ℝ) → ℂ := fun q z =>
      if q.2 then
        (memberMatrix (complexCoord z) q.1.1 * memberMatrix (complexCoord z) q.1.1) q.1.2.1
            q.1.2.2 -
          memberMatrix (complexCoord z) q.1.1 q.1.2.1 q.1.2.2
      else (memberMatrix (complexCoord z) q.1.1)ᴴ q.1.2.1 q.1.2.2 -
          memberMatrix (complexCoord z) q.1.1 q.1.2.1 q.1.2.2
    have hφ : ∀ q, IsRationalOn (φ q) univ := fun ⟨⟨a, i, j⟩, b⟩ => by
      cases b
      · exact (hent a j i).conj.sub (hent a i j)
      · exact (IsRationalOn.matrix_mul (hent a) (hent a) i j).sub (hent a i j)
    convert (IsConstructible.iUnion_finset Finset.univ fun q _ => (hZ _ (hφ q)).compl).compl using 1
    ext z
    simp only [R, mem_ofPred_eq, mem_compl_iff, mem_iUnion, Finset.mem_univ, exists_true_left,
      not_exists, not_not, φ, Prod.forall, Bool.forall_bool, Bool.false_eq_true, if_false, if_true,
      sub_eq_zero, ← Matrix.ext_iff]
    exact ⟨fun h a i j => ⟨(h a).2 i j, (h a).1 i j⟩,
      fun h a => ⟨fun i j => (h a i j).2, fun i j => (h a i j).1⟩⟩
  have hYeq : Y = R ∩ g ⁻¹' (subspaceCoord '' S) := by
    ext z
    constructor
    · rintro ⟨F, hF, hz⟩
      rw [← realCoord_complexCoord z, ← hz]
      refine ⟨fun a => ?_, ⟨_, hF, (hgF F).symm⟩⟩
      rw [complexCoord_realCoord, memberMatrix_flagVec]
      exact ⟨toMatrix_subspaceCoord_mul_self _, conjTranspose_toMatrix_subspaceCoord _⟩
    · rintro ⟨hz, P, hP, hPz⟩
      obtain ⟨F, rfl⟩ := hsub P hP
      refine ⟨F, hP, funext fun ⟨a, i, j⟩ => ?_⟩
      have h := congrArg (componentMatrix a) hPz
      rw [componentMatrix_subspaceCoord] at h
      show toMatrix (subspaceCoord (F a)) i j = _
      rw [h]
      simp [g, componentMatrix, toMatrix_matrixCoord, tupleProjector, memberMatrix]
  have hYc : IsConstructible Y := hYeq ▸ (hg R).isConstructible_preimage hR hS
  refine ⟨hYc, (chi_eq_of_bijOn hS hYc f g hf (hg Y) ⟨?_, ?_⟩ ?_ ?_).symm⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨F, rfl⟩ := hsub P hP
    rw [hfF, hgF]
  · rintro z ⟨F, hF, hz⟩
    rw [← realCoord_complexCoord z, ← hz, hgF, hfF]
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨F, rfl⟩ := hsub P hP
    exact ⟨F, hP, by rw [hfF, complexCoord_realCoord]⟩
  · rintro z ⟨F, hF, hz⟩
    exact ⟨_, hF, by rw [← realCoord_complexCoord z, ← hz, hgF]⟩

end Coordinates

end SkeinStructure.PlaneCurve

end
