import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.FixedSubspaces
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Omega.TypeCuts
import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.TupleSubspace

/-!
# Tuples that determine a subspace

A tuple of subspaces with rational projectors in the coordinates of a subspace, one member of
which has that subspace as its image under a fixed matrix, keeps constructibility and the Euler
characteristic.

## Main results

* `SkeinStructure.PlaneCurve.subspaceChi_image_tupleSubspace`.
-/

open Set Module Matrix
open SkeinStructure.Constructible

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {β ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype κ] [DecidableEq κ] in
/-- The range of a matrix times the projector is the image of the subspace. -/
theorem range_mul_subspaceCoord (A : Matrix κ ι ℂ) (W : Submodule ℂ (ι → ℂ)) :
    LinearMap.range (A * toMatrix (subspaceCoord W)).toLin' = W.map A.toLin' := by
  rw [Matrix.toLin'_mul, LinearMap.range_comp]
  exact congrArg _ (range_toMatrix_subspaceCoord W)

omit [Fintype κ] [DecidableEq κ] in
/-- A matrix times the projector has the dimension of the image as its rank. -/
theorem rank_mul_subspaceCoord (A : Matrix κ ι ℂ) (W : Submodule ℂ (ι → ℂ)) :
    (A * toMatrix (subspaceCoord W)).rank = finrank ℂ (W.map A.toLin') := by
  rw [← range_mul_subspaceCoord A W]
  rfl

variable [Fintype β] [DecidableEq β] {S : Set (Submodule ℂ (κ → ℂ))}
  {F : Submodule ℂ (κ → ℂ) → β → Submodule ℂ (ι → ℂ)}
  {φ : (κ × κ × Bool → ℝ) → β → Matrix ι ι ℂ} {a₀ : β} {A : Matrix κ ι ℂ} {c : ℕ}

/-- Tuples with rational projectors, from one member of which a fixed matrix recovers the
subspace, form a constructible set of the same Euler characteristic. -/
theorem subspaceChi_image_tupleSubspace (hS : IsConstructible (subspaceCoord '' S))
    (hφ : ∀ a i k, IsRationalOn (fun x => φ x a i k) (subspaceCoord '' S))
    (hF : ∀ W ∈ S, ∀ a, toMatrix (subspaceCoord (F W a)) = φ (subspaceCoord W) a)
    (hback : ∀ W ∈ S, (F W a₀).map A.toLin' = W) (hc : ∀ W ∈ S, finrank ℂ W = c) :
    IsConstructible (subspaceCoord '' ((fun W => tupleSubspace (F W)) '' S)) ∧
      subspaceChi ((fun W => tupleSubspace (F W)) '' S) = subspaceChi S := by
  let g : ((β × ι) × (β × ι) × Bool → ℝ) → κ × κ × Bool → ℝ := fun y =>
    matrixCoord (rangeProjector (A * componentMatrix a₀ y))
  let f : (κ × κ × Bool → ℝ) → (β × ι) × (β × ι) × Bool → ℝ := fun x =>
    matrixCoord (tupleProjector (φ x))
  have hfW : ∀ W ∈ S, f (subspaceCoord W) = subspaceCoord (tupleSubspace (F W)) := fun W hW => by
    rw [subspaceCoord_tupleSubspace]
    simp only [f, hF W hW]
  have hrank : ∀ W ∈ S,
      (A * componentMatrix a₀ (subspaceCoord (tupleSubspace (F W)))).rank = c := fun W hW => by
    rw [componentMatrix_subspaceCoord, rank_mul_subspaceCoord, hback W hW, hc W hW]
  have hgW : ∀ W ∈ S, g (subspaceCoord (tupleSubspace (F W))) = subspaceCoord W := fun W hW => by
    simp only [g]
    rw [componentMatrix_subspaceCoord, ← subspaceCoord_map_eq_rangeProjector, hback W hW]
  have hrat : ∀ (X : Set ((β × ι) × (β × ι) × Bool → ℝ)) i k,
      IsRationalOn (fun y => (A * componentMatrix a₀ y) i k) X := fun X =>
    IsRationalOn.matrix_mul (fun i k => IsRationalOn.const _ _)
      fun i k => isRationalOn_componentMatrix a₀ i k
  set R : Set ((β × ι) × (β × ι) × Bool → ℝ) :=
    {y ∈ univ | (A * componentMatrix a₀ y).rank = c}
  have hR : IsConstructible R :=
    isConstructible_setOf_ranks isConstructible_univ (fun (_ : Unit) y => A * componentMatrix a₀ y)
      (fun _ => hrat univ) fun r => r () = c
  have hproj : ∀ i k, IsRationalOn
      (fun y => rangeProjector (A * componentMatrix a₀ y) i k) R :=
    isRationalOn_rangeProjector (hrat R) fun y hy => hy.2
  have hg : IsRegularOn g R := isRegularOn_matrixCoord hproj
  set T := R ∩ g ⁻¹' (subspaceCoord '' S)
  have hT : IsConstructible T := hg.isConstructible_preimage hR hS
  have hdiff : ∀ p q : β × ι, IsRationalOn
      (fun y => tupleProjector (φ (g y)) p q - toMatrix y p q) T := fun p q =>
    (isRationalOn_tupleProjector (P := fun y => φ (g y)) (fun a i k =>
      isRationalOn_comp_matrixCoord (hφ a i k)
        (fun i' k' => (hproj i' k').mono inter_subset_left) fun y hy => hy.2) p q).sub
      (isRationalOn_toMatrix id T p q)
  have hY : IsConstructible (subspaceCoord '' ((fun W => tupleSubspace (F W)) '' S)) := by
    convert hT.inter (isConstructible_setOf_forall fun pq : (β × ι) × (β × ι) =>
      (hT.diff ((hdiff pq.1 pq.2).isConstructible_zeros hT)).compl) using 1
    ext y
    constructor
    · rintro ⟨_, ⟨W, hW, rfl⟩, rfl⟩
      have hy : subspaceCoord (tupleSubspace (F W)) ∈ T :=
        ⟨⟨mem_univ _, hrank W hW⟩, W, hW, (hgW W hW).symm⟩
      refine ⟨hy, fun pq h => h.2 ⟨hy, sub_eq_zero.2 ?_⟩⟩
      have := congrArg toMatrix (hfW W hW)
      simp only [f, toMatrix_matrixCoord] at this
      rw [hgW W hW, ← this]
    · rintro ⟨hy, h⟩
      obtain ⟨W, hW, hgy⟩ := hy.2
      refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
      rw [← hfW W hW, ← matrixCoord_toMatrix y]
      simp only [f, hgy]
      exact congrArg matrixCoord (Matrix.ext fun p q =>
        sub_eq_zero.1 (not_not.1 fun h0 => h (p, q) ⟨hy, fun hz => h0 hz.2⟩))
  refine ⟨hY, (chi_subspaceCoord_eq_of_bijOn (fun W => subspaceCoord (tupleSubspace (F W)))
    hS hY ⟨fun W hW => ⟨_, ⟨W, hW, rfl⟩, rfl⟩, fun W hW W' hW' h => ?_, ?_⟩
    ⟨f, isRegularOn_matrixCoord fun p q => isRationalOn_tupleProjector hφ p q, hfW⟩
    ⟨g, hg.mono ?_, hgW⟩).symm⟩
  · exact subspaceCoord_injective (by rw [← hgW W hW, ← hgW W' hW']; exact congrArg g h)
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨W, hW, rfl⟩
  · rintro _ ⟨_, ⟨W, hW, rfl⟩, rfl⟩
    exact ⟨mem_univ _, hrank W hW⟩

end SkeinStructure.PlaneCurve

end
