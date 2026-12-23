/-
Maps of subspaces given by linear preimages.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.SubspaceSets
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Preimages of subspaces

Where the dimension of a subspace given by linear equations rational in a parameter is constant,
its coordinates are regular.  So `W ↦ A⁻¹ W ⊓ R` is regular on sets where it has constant
dimension, and a bijection given so in both directions preserves the Euler characteristic.

## Main results

* `SkeinStructure.PlaneCurve.exists_isRegularOn_of_ker`.
* `SkeinStructure.PlaneCurve.subspaceChi_eq_of_comap_bijOn`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]

/-- A subspace of constant dimension given by equations with rational coefficients has regular
coordinates. -/
theorem exists_isRegularOn_of_ker {σ : Type} {X : Set (σ → ℝ)}
    (M : (σ → ℝ) → Matrix μ κ ℂ) (hM : ∀ i j, IsRationalOn (fun x => M x i j) X) {d : ℕ}
    (hd : ∀ x ∈ X, finrank ℂ (LinearMap.ker (M x).toLin') = d) :
    ∃ F, IsRegularOn F X ∧ ∀ x, F x = subspaceCoord (LinearMap.ker (M x).toLin') := by
  refine ⟨fun x => matrixCoord (kernelProjector (M x)),
    isRegularOn_matrixCoord (isRationalOn_kernelProjector hM (d := Fintype.card κ - d)
      fun x hx => ?_), fun x => (subspaceCoord_ker (M x)).symm⟩
  have h := (M x).toLin'.finrank_range_add_finrank_ker
  rw [hd x hx, finrank_fintype_fun_eq_card] at h
  rw [Matrix.rank, ← Matrix.toLin'_apply']
  omega

/-- The equations of `A⁻¹ W ⊓ R` in the coordinates of `W`. -/
def comapMatrix (A : (κ → ℂ) →ₗ[ℂ] ι → ℂ) (R : Submodule ℂ (κ → ℂ)) (x : ι × ι × Bool → ℝ) :
    Matrix (ι ⊕ κ) κ ℂ :=
  Matrix.fromRows ((1 - toMatrix x) * LinearMap.toMatrix' A) (1 - toMatrix (subspaceCoord R))

/-- The equations cut out the preimage inside `R`. -/
theorem ker_comapMatrix (A : (κ → ℂ) →ₗ[ℂ] ι → ℂ) (R : Submodule ℂ (κ → ℂ))
    (W : Submodule ℂ (ι → ℂ)) :
    LinearMap.ker (comapMatrix A R (subspaceCoord W)).toLin' = W.comap A ⊓ R := by
  ext v
  rw [LinearMap.mem_ker, Matrix.toLin'_apply, comapMatrix, fromRows_mulVec, Submodule.mem_inf,
    Submodule.mem_comap, ← toMatrix_subspaceCoord_mulVec_eq_self_iff W,
    ← toMatrix_subspaceCoord_mulVec_eq_self_iff R, ← Matrix.mulVec_mulVec,
    LinearMap.toMatrix'_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
  simp only [funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.zero_apply,
    sub_eq_zero]
  simp only [eq_comm]

/-- Preimages of constant dimension are regular in the subspace. -/
theorem exists_isRegularOn_comap (A : (κ → ℂ) →ₗ[ℂ] ι → ℂ) (R : Submodule ℂ (κ → ℂ))
    {S : Set (Submodule ℂ (ι → ℂ))} {d : ℕ}
    (hd : ∀ W ∈ S, finrank ℂ (W.comap A ⊓ R : Submodule ℂ (κ → ℂ)) = d) :
    ∃ F, IsRegularOn F (subspaceCoord '' S) ∧
      ∀ W ∈ S, F (subspaceCoord W) = subspaceCoord (W.comap A ⊓ R) := by
  have hM : ∀ i j, IsRationalOn (fun x => comapMatrix A R x i j) (subspaceCoord '' S) := by
    intro i j
    rcases i with i | i <;> simp only [comapMatrix, fromRows_apply_inl, fromRows_apply_inr]
    · exact IsRationalOn.matrix_mul (A := fun x => 1 - toMatrix x)
        (B := fun _ => LinearMap.toMatrix' A)
        (fun a b => (IsRationalOn.const ((1 : Matrix ι ι ℂ) a b) _).sub
          (isRationalOn_toMatrix id _ a b))
        (fun a b => IsRationalOn.const (LinearMap.toMatrix' A a b) _) i j
    · exact IsRationalOn.const _ _
  obtain ⟨F, hF, hFW⟩ := exists_isRegularOn_of_ker (comapMatrix A R) hM (d := d) (by
    rintro _ ⟨W, hW, rfl⟩
    rw [ker_comapMatrix, hd W hW])
  exact ⟨F, hF, fun W _ => (hFW _).trans (congrArg subspaceCoord (ker_comapMatrix A R W))⟩

variable {S : Set (Submodule ℂ (ι → ℂ))} {T : Set (Submodule ℂ (κ → ℂ))}
  {A : (κ → ℂ) →ₗ[ℂ] ι → ℂ} {R : Submodule ℂ (κ → ℂ)} {B : (ι → ℂ) →ₗ[ℂ] κ → ℂ}
  {R' : Submodule ℂ (ι → ℂ)} {c d : ℕ}

/-- A bijection given by preimages in both directions preserves the Euler characteristic. -/
theorem subspaceChi_eq_of_comap_bijOn (hS : IsConstructible (subspaceCoord '' S))
    (hT : IsConstructible (subspaceCoord '' T)) (he : BijOn (fun W => W.comap A ⊓ R) S T)
    (hinv : ∀ W ∈ S, (W.comap A ⊓ R).comap B ⊓ R' = W)
    (hc : ∀ W ∈ S, finrank ℂ W = c) (hd : ∀ U ∈ T, finrank ℂ U = d) :
    subspaceChi S = subspaceChi T := by
  obtain ⟨F, hF, hFW⟩ := exists_isRegularOn_comap A R fun W hW => hd _ (he.mapsTo hW)
  obtain ⟨G, hG, hGU⟩ := exists_isRegularOn_comap B R' (S := T) (d := c) fun U hU => by
    obtain ⟨W, hW, rfl⟩ := he.surjOn hU
    rw [hinv W hW, hc W hW]
  refine chi_subspaceCoord_eq_of_bijOn (fun W => subspaceCoord (W.comap A ⊓ R)) hS hT ?_
    ⟨F, hF, hFW⟩ ⟨G, hG, fun W hW => by rw [hGU _ (he.mapsTo hW), hinv W hW]⟩
  exact ⟨fun W hW => mem_image_of_mem _ (he.mapsTo hW),
    fun W hW W' hW' h => he.injOn hW hW' (subspaceCoord_injective h),
    fun _ ⟨U, hU, hUx⟩ => by
      obtain ⟨W, hW, rfl⟩ := he.surjOn hU
      exact ⟨W, hW, hUx⟩⟩

end SkeinStructure.PlaneCurve

end
