import Canon.Lemmas.QuantumGroup.FreeOrthogonal.GNS
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Power
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# The Haar state of a free orthogonal quantum group and the fullness of Temperley–Lieb

Let `u` be a matrix over a C*-algebra which the GNS representation of the Temperley–Lieb
expectation factors through. The vector state `gnsState` of the empty word is then invariant on
the entries of the tensor powers of `u`, its values on products of entries of two powers are the
entries of the expectation, and every intertwiner between two powers is a Temperley–Lieb operator.

The second half derives from the relations `u F = F ū`, `F F̄ = c`, of the free orthogonal quantum
group that the cup intertwines, that the GNS matrix satisfies them, and that the adjoints of the
entries are combinations of the entries.
-/

noncomputable section

namespace FreeOrth

open Matrix CupData

variable {n k l : ℕ} {D : CupData n}

section State

variable {A : Type*} [CStarAlgebra A] {u : Matrix (Fin n) (Fin n) A}

/-- The vector state of the empty word in a representation on the GNS space. -/
def gnsState (π : A →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D)) : A →ₗ[ℂ] ℂ where
  toFun a := inner ℂ (gnsOne D) (π a (gnsOne D))
  map_add' a b := by rw [map_add, _root_.add_apply, inner_add_right]
  map_smul' s a := by rw [map_smul, _root_.smul_apply, inner_smul_right]; rfl

variable (π : A →⋆ₐ[ℂ] (GNSHilbert D →L[ℂ] GNSHilbert D))

/-- The state is evaluated by the inner product at the empty word. -/
theorem gnsState_apply (a : A) : gnsState π a = inner ℂ (gnsOne D) (π a (gnsOne D)) := rfl

/-- The state is normalised. -/
theorem gnsState_one : gnsState π 1 = 1 := by
  rw [gnsState_apply, map_one]
  exact inner_gnsOne D

variable {π} (hπ : ∀ a b, π (u a b) = gnsMat D a b)

include hπ

/-- An entry of a tensor power sends the empty word to the vector of its symbol. -/
theorem map_power_gnsOne (I J : Fin k → Fin n) :
    π (wordPow u k I J) (gnsOne D) = gnsVec D ⟨k, I, J⟩ := by
  rw [wordPow_apply, map_list_prod, List.map_ofFn, ← prod_gnsMat_gnsOne D I J]
  simp [Function.comp_def, hπ]

/-- The state on products of entries of two tensor powers. -/
theorem gnsState_star_power_mul_power (I J : Fin k → Fin n) (L M : Fin l → Fin n) :
    gnsState π (star (wordPow u k I J) * wordPow u l L M) = tlExp D l k (single I L 1) J M := by
  rw [gnsState_apply, map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right, map_power_gnsOne hπ,
    map_power_gnsOne hπ, inner_gnsVec]
  rfl

/-- The state on the entries of a tensor power. -/
theorem gnsState_power (I J : Fin k → Fin n) :
    gnsState π (wordPow u k I J) = tlExp D k 0 (single Fin.elim0 I 1) Fin.elim0 J := by
  have h := gnsState_star_power_mul_power hπ (k := 0) Fin.elim0 Fin.elim0 I J
  rwa [wordPow_zero, Matrix.one_apply_eq, star_one, one_mul] at h

/-- The state is left invariant on the entries of the tensor powers. -/
theorem sum_gnsState_smul_power (hle : TL D k 0 ≤ intertwiners (wordPow u k) (wordPow u 0))
    (I J : Fin k → Fin n) :
    ∑ K, gnsState π (wordPow u k I K) • wordPow u k K J = gnsState π (wordPow u k I J) • 1 := by
  simp only [gnsState_power hπ]
  have h := hle (tlExp_mem D (single (Fin.elim0 : Fin 0 → Fin n) I (1 : ℂ)))
  rw [mem_intertwiners, wordPow_zero, Matrix.one_mul] at h
  have h' := congrFun (congrFun h Fin.elim0) J
  simpa [Matrix.mul_apply, scalarMat_apply, Algebra.algebraMap_eq_smul_one] using h'

/-- Every intertwiner between tensor powers is a Temperley–Lieb operator. -/
theorem intertwiners_le_TL (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A)) (k l : ℕ) :
    intertwiners (wordPow u k) (wordPow u l) ≤ TL D k l := by
  intro T hT
  rw [mem_intertwiners] at hT
  have hw : (wordPow u l)ᴴ * wordPow u l = 1 := (wordPow_mem_unitary _ hu l).1
  have key : (wordPow u l)ᴴ * scalarMat A T * wordPow u k = scalarMat A T := by
    rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  suffices h : tlExp D k l T = T from h ▸ tlExp_mem D T
  ext J M
  have h1 := congrArg (gnsState π) (congrFun (congrFun key J) M)
  rw [scalarMat_apply, Algebra.algebraMap_eq_smul_one, map_smul, gnsState_one, smul_eq_mul,
    mul_one] at h1
  conv_lhs => rw [matrix_eq_sum_single T]
  simp only [map_sum, Matrix.sum_apply]
  rw [← h1, Finset.sum_comm]
  simp only [Matrix.mul_apply, conjTranspose_apply, scalarMat_apply, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun L _ => Finset.sum_congr rfl fun I _ => ?_
  rw [← Algebra.commutes, mul_assoc, ← Algebra.smul_def, map_smul,
    gnsState_star_power_mul_power hπ,
    show (single I L (T I L) : TMat n k l) = T I L • single I L 1 by simp, map_smul]
  rfl

/-- A unitary fixing the cup, through which the GNS representation factors, is a model. -/
theorem isTLModel_of_gns (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hcup : D.cupVec ∈ intertwiners (wordPow u 0) (wordPow u 2)) : IsTLModel D u where
  unitary := hu
  le_intertwiners := TL_le_intertwiners hu hcup
  intertwiners_le := intertwiners_le_TL hπ hu

end State

section Relation

variable {F : Matrix (Fin n) (Fin n) ℂ} {c : ℝ} {z : ℂ}

/-- The parameter of a cup datum whose matrix is a multiple of `Fᵀ`. -/
theorem beta_eq_of_mat [NeZero n] (hF : F * F.map star = (c : ℂ) • 1) (hD : D.mat = z • Fᵀ) :
    (D.beta : ℂ) = star z * z * c := by
  have h := congrFun (congrFun D.conj_mul 0) 0
  have hmap : (z • Fᵀ).map (starRingEnd ℂ) = star z • (F.map star)ᵀ := by
    ext i j
    simp
  rw [hD, hmap, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← transpose_mul, hF] at h
  simpa using h.symm

/-- The GNS matrix satisfies `U F = F Ū`. -/
theorem gnsMat_mul_scalar [NeZero n] (hc : c ≠ 0) (hz : z ≠ 0)
    (hF : F * F.map star = (c : ℂ) • 1) (hD : D.mat = z • Fᵀ) :
    gnsMat D * scalarMat _ F = scalarMat _ F * (gnsMat D).map star := by
  let E := GNSHilbert D →L[ℂ] GNSHilbert D
  have h1 : scalarMat E D.matᴴ = star z • scalarMat E (F.map star) := by
    rw [← scalarMat_smul, hD, conjTranspose_smul]
    congr 1
  have h2 : scalarMat E D.matᵀ = z • scalarMat E F := by
    rw [← scalarMat_smul, hD, transpose_smul, transpose_transpose]
  have h := gnsMat_map_star D
  change _ = scalarMat E D.matᴴ * gnsMat D * scalarMat E D.matᵀ at h
  rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    beta_eq_of_mat hF hD] at h
  have h' := congrArg (fun M => scalarMat E F * M) h
  simp only [Matrix.mul_smul, ← Matrix.mul_assoc, ← scalarMat_mul, hF, scalarMat_smul,
    scalarMat_one, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h'
  refine (smul_right_injective _ (mul_ne_zero (mul_ne_zero (star_ne_zero.2 hz) hz)
    (Complex.ofReal_ne_zero.2 hc)) ?_).symm
  exact h'

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
variable {u : Matrix (Fin n) (Fin n) A}

omit [StarModule ℂ A] in
/-- A unitary with `u F = F ū` fixes the cup of a multiple of `Fᵀ`. -/
theorem cupVec_mem_intertwiners_of_relation (hu : u ∈ unitary (Matrix (Fin n) (Fin n) A))
    (hrel : u * scalarMat A F = scalarMat A F * u.map star) (hD : D.mat = z • Fᵀ) :
    D.cupVec ∈ intertwiners (wordPow u 0) (wordPow u 2) := by
  refine cupVec_mem_intertwiners D fun i j => ?_
  have h : ∀ a, ∑ b, F b a • u j b = ∑ e, F j e • star (u e a) := by
    intro a
    have h' := congrFun (congrFun hrel j) a
    simpa [Matrix.mul_apply, scalarMat_apply, ← Algebra.commutes, ← Algebra.smul_def] using h'
  have hone : ∀ e, ∑ a, u i a * star (u e a) = (1 : Matrix (Fin n) (Fin n) A) i e :=
    fun e => congrFun (congrFun hu.2 i) e
  calc ∑ a, ∑ b, D.mat a b • (u i a * u j b)
      = z • ∑ a, u i a * ∑ b, F b a • u j b := by
        simp [hD, Finset.mul_sum, Finset.smul_sum, smul_smul]
    _ = z • ∑ e, F j e • ∑ a, u i a * star (u e a) := by
        simp only [h, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
        rw [Finset.sum_comm]
    _ = algebraMap ℂ A (D.mat i j) := by
        simp [hone, Matrix.one_apply, hD, Algebra.algebraMap_eq_smul_one, smul_smul]

omit [StarModule ℂ A] in
/-- The adjoints of the entries are combinations of the entries. -/
theorem star_apply_mem_span (hFu : IsUnit F)
    (hrel : u * scalarMat A F = scalarMat A F * u.map star) (a b : Fin n) :
    star (u a b) ∈ Submodule.span ℂ (Set.range fun p : Fin n × Fin n => u p.1 p.2) := by
  have h : u.map star = scalarMat A F⁻¹ * (u * scalarMat A F) := by
    rw [hrel, ← Matrix.mul_assoc, ← scalarMat_mul,
      Matrix.nonsing_inv_mul F ((Matrix.isUnit_iff_isUnit_det F).1 hFu), scalarMat_one,
      Matrix.one_mul]
  rw [← map_apply (f := star) (M := u), h]
  simp only [Matrix.mul_apply, scalarMat_apply, ← Algebra.commutes (R := ℂ) (A := A),
    Finset.mul_sum, ← Algebra.smul_def]
  refine sum_mem fun e _ => sum_mem fun d _ => ?_
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨(e, d), rfl⟩))

end Relation

end FreeOrth
