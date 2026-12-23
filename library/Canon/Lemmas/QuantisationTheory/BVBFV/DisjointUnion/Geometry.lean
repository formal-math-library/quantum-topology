/-
A gluing along an empty seam is a disjoint union.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Glued.OuterIntegral
import Canon.Lemmas.Gauge.DisjointUnion
import Canon.Lemmas.Manifold.CutAlongForms

/-!
# Gluing along an empty seam

Along an empty seam the folding map is a diffeomorphism from the disjoint union of the pieces and
the boundary of the union is the disjoint union of their boundaries.  The pieces sit in the union
by open embeddings, and their boundaries in the boundary.

## Main definitions

* `QuantisationTheory.BVBFV.Union.foldDiffeomorph`: the folding map as a diffeomorphism.
* `QuantisationTheory.BVBFV.Union.outerDiffeomorph`: the same for the boundaries.
* `QuantisationTheory.BVBFV.Union.boundaryLeft`, `QuantisationTheory.BVBFV.Union.boundaryRight`: the
  inclusions of the boundaries of the pieces.
* `QuantisationTheory.BVBFV.Union.unionForm`: the form given by one on each piece.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Set Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.Union

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) [IsEmpty G.S]

/-- The folding map is a bijection. -/
theorem bijective_fold : Bijective G.fold := by
  obtain ⟨-, -, -, -, -, ⟨-, -, hsurj, -⟩, ⟨-, -, -, hinj⟩, -⟩ := G.isCutAlong
  rw [range_eq_empty, preimage_empty, compl_empty] at hinj
  exact ⟨injOn_univ.1 hinj, hsurj⟩

/-- The folding map is a local diffeomorphism. -/
theorem isLocalDiffeomorph_fold :
    IsLocalDiffeomorph (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ G.fold := fun x =>
  G.isCutAlong.isLocalDiffeomorphAt (by rw [range_eq_empty]; exact isClosed_empty)
    (by rw [range_eq_empty]; exact notMem_empty _)

/-- **The folding map is a diffeomorphism** from the disjoint union of the pieces. -/
def foldDiffeomorph : (P₁.M ⊕ P₂.M) ≃ₘ⟮𝓡∂ (n + 1), 𝓡∂ (n + 1)⟯ P.M :=
  (isLocalDiffeomorph_fold G).diffeomorphOfBijective (bijective_fold G)

/-- It is the folding map. -/
theorem coe_foldDiffeomorph : ⇑(foldDiffeomorph G) = G.fold := rfl

/-- The boundary of the union is that of the pieces. -/
theorem bijective_outer : Bijective G.outer := by
  refine ⟨G.outer_spec.2.1, fun y => ?_⟩
  have h := G.outer_spec.2.2.1
  rw [range_eq_empty G.seam₁, range_eq_empty G.seam₂, compl_empty, compl_empty, image_univ,
    image_univ, range_inl_union_range_inr] at h
  exact (Set.ext_iff.1 h y).2 (mem_univ y)

omit [IsEmpty G.S] in
/-- The map of the boundaries is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outer : IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ G.outer := fun z =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => G.outer_spec.1 y)
    (G.bijective_mfderiv_outer z)

/-- **The boundary of the union is the disjoint union of the boundaries**, by a diffeomorphism. -/
def outerDiffeomorph : P.N ≃ₘ⟮𝓡 n, 𝓡 n⟯ P₁.N ⊕ P₂.N :=
  (isLocalDiffeomorph_outer G).diffeomorphOfBijective (bijective_outer G)

/-- The boundary of the first piece in that of the union. -/
def boundaryLeft : P₁.N → P.N := (outerDiffeomorph G).symm ∘ Sum.inl

/-- The boundary of the second piece in that of the union. -/
def boundaryRight : P₂.N → P.N := (outerDiffeomorph G).symm ∘ Sum.inr

/-- The boundary of the first piece sits smoothly. -/
theorem contMDiff_boundaryLeft : ContMDiff (𝓡 n) (𝓡 n) ∞ (boundaryLeft G) :=
  (outerDiffeomorph G).symm.contMDiff.comp ContMDiff.inl

/-- The boundary of the second piece sits smoothly. -/
theorem contMDiff_boundaryRight : ContMDiff (𝓡 n) (𝓡 n) ∞ (boundaryRight G) :=
  (outerDiffeomorph G).symm.contMDiff.comp ContMDiff.inr

/-- A point of the first boundary goes back to itself. -/
@[simp] theorem outer_boundaryLeft (y : P₁.N) : G.outer (boundaryLeft G y) = Sum.inl y :=
  (outerDiffeomorph G).apply_symm_apply (Sum.inl y)

/-- A point of the second boundary goes back to itself. -/
@[simp] theorem outer_boundaryRight (y : P₂.N) : G.outer (boundaryRight G y) = Sum.inr y :=
  (outerDiffeomorph G).apply_symm_apply (Sum.inr y)

/-- The inclusions of boundary and piece commute. -/
theorem incl_boundaryLeft (y : P₁.N) : P.incl (boundaryLeft G y) = G.fold (Sum.inl (P₁.incl y)) := by
  rw [G.outer_spec.2.2.2.1, outer_boundaryLeft]
  rfl

/-- The inclusions of boundary and piece commute. -/
theorem incl_boundaryRight (y : P₂.N) :
    P.incl (boundaryRight G y) = G.fold (Sum.inr (P₂.incl y)) := by
  rw [G.outer_spec.2.2.2.1, outer_boundaryRight]
  rfl

/-- The `A`-part of the first piece is that of the union. -/
theorem aPart_left : P₁.aPart = boundaryLeft G ⁻¹' P.aPart := by
  ext y
  rw [mem_preimage, G.outer_spec.2.2.2.2, mem_preimage, outer_boundaryLeft]
  simp

/-- The `A`-part of the second piece is that of the union. -/
theorem aPart_right : P₂.aPart = boundaryRight G ⁻¹' P.aPart := by
  ext y
  rw [mem_preimage, G.outer_spec.2.2.2.2, mem_preimage, outer_boundaryRight]
  simp

/-- Every point of the boundary is one of a piece. -/
theorem boundaryLeft_or_boundaryRight (z : P.N) :
    (∃ y, boundaryLeft G y = z) ∨ ∃ y, boundaryRight G y = z := by
  rcases h : G.outer z with y | y
  · exact Or.inl ⟨y, G.outer_spec.2.1 (by rw [outer_boundaryLeft, h])⟩
  · exact Or.inr ⟨y, G.outer_spec.2.1 (by rw [outer_boundaryRight, h])⟩

section Forms

variable {q : ℕ}

/-- A form given on each piece, as a form on their disjoint union. -/
def sumPieces (α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    (x : P₁.M ⊕ P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ
  | Sum.inl x => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from α x)
  | Sum.inr x => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from β x)

variable (α : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
  (β : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)

/-- **The form on the union given by one on each piece.** -/
def unionForm : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (foldDiffeomorph G).symm (sumPieces α β)

variable {α β}

/-- It is smooth if both forms are. -/
theorem isSmoothForm_unionForm (hα : Manifold.IsSmoothForm (𝓡∂ (n + 1)) α)
    (hβ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) β) :
    Manifold.IsSmoothForm (𝓡∂ (n + 1)) (unionForm G α β) :=
  ((Manifold.isSmoothForm_sum_iff _).2 ⟨hα, hβ⟩).pullback (foldDiffeomorph G).symm.contMDiff

variable (α β)

/-- Pulled back by the folding map it is the form on the disjoint union. -/
theorem pullback_fold_unionForm :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) G.fold (unionForm G α β) = sumPieces α β := by
  rw [unionForm, ← coe_foldDiffeomorph G, ← Manifold.pullback_comp ((foldDiffeomorph G).symm.mdifferentiable (by simp))
    ((foldDiffeomorph G).mdifferentiable (by simp))]
  show Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
    ((foldDiffeomorph G).symm ∘ foldDiffeomorph G) _ = _
  rw [show ⇑(foldDiffeomorph G).symm ∘ ⇑(foldDiffeomorph G) = id from
    funext (foldDiffeomorph G).symm_apply_apply]
  exact Manifold.pullback_id _

/-- Pulled back to the first piece it is the first form. -/
theorem pullback_left_unionForm :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) (unionForm G α β) = α := by
  rw [Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
    (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)), pullback_fold_unionForm]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (α x) (funext fun i =>
    congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      T (v i)) (mfderiv_sumInl (I := 𝓡∂ (n + 1)) (M := P₁.M) (M' := P₂.M) (p := Sum.inl x)))

/-- Pulled back to the second piece it is the second form. -/
theorem pullback_right_unionForm :
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) (unionForm G α β) = β := by
  rw [Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
    (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)), pullback_fold_unionForm]
  funext x
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact congrArg (β x) (funext fun i =>
    congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
      T (v i)) (mfderiv_sumInr (I := 𝓡∂ (n + 1)) (M := P₁.M) (M' := P₂.M) (q' := x)))

omit [IsEmpty G.S] in
/-- A form on the union is determined by its pull-backs to the pieces. -/
theorem eq_of_pullback_eq {η η' : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h₁ : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) η')
    (h₂ : Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) η =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) η') : η = η' := by
  have hl : ∀ ξ : (x : P₁.M ⊕ P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ, ∀ x v,
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inl ξ x v = ξ (Sum.inl x) v :=
    fun ξ x v => congrArg (ξ (Sum.inl x)) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
        T (v i)) (mfderiv_sumInl (I := 𝓡∂ (n + 1)) (M := P₁.M) (M' := P₂.M) (p := Sum.inl x)))
  have hr : ∀ ξ : (x : P₁.M ⊕ P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ, ∀ x v,
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) Sum.inr ξ x v = ξ (Sum.inr x) v :=
    fun ξ x v => congrArg (ξ (Sum.inr x)) (funext fun i =>
      congrArg (fun T : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
        T (v i)) (mfderiv_sumInr (I := 𝓡∂ (n + 1)) (M := P₁.M) (M' := P₂.M) (q' := x)))
  rw [Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp)),
    Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
      (ContMDiff.inl.mdifferentiable (n := ∞) (by simp))] at h₁
  rw [Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp)),
    Manifold.pullback_comp (G.contMDiff_fold.mdifferentiable (by simp))
      (ContMDiff.inr.mdifferentiable (n := ∞) (by simp))] at h₂
  refine G.isCutAlong.pullback_injective (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  rcases x with x | x
  · exact (hl _ x v).symm.trans ((DFunLike.congr_fun (congrFun h₁ x) v).trans (hl _ x v))
  · exact (hr _ x v).symm.trans ((DFunLike.congr_fun (congrFun h₂ x) v).trans (hr _ x v))

end Forms

end QuantisationTheory.BVBFV.Union
