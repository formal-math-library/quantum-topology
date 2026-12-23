/-
Orientability is invariant under diffeomorphisms and under a change of the model space.
-/
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Manifold.ModelChangeEuclidean
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Manifold.Orientation.ModelChange.Basic

/-!
# Orientations and diffeomorphisms

A diffeomorphism carries every orientation of its source to exactly one orientation of its
target, so diffeomorphic manifolds are orientable together.  This applies to the identity map
from a manifold to the same manifold charted over another model space
(`Manifold.ModelChange`), and so to the half-space forms of manifolds without boundary and of
products.
-/

open scoped Manifold ContDiff Topology
open Module

namespace Manifold

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- A manifold diffeomorphic to an orientable manifold is orientable. -/
theorem IsOrientableB.of_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {n : WithTop ℕ∞} (hn : 1 ≤ n)
    (Φ : M ≃ₘ^n⟮I, I'⟯ M') (h : IsOrientableB I M) : IsOrientableB I' M' := by
  obtain ⟨o⟩ := h
  exact ⟨(Orientation.existsUnique_preserves_diffeomorph hn o Φ).exists.choose⟩

/-- Diffeomorphic manifolds are orientable together. -/
theorem isOrientable_congr_diffeomorph [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {n : WithTop ℕ∞} (hn : 1 ≤ n) (Φ : M ≃ₘ^n⟮I, I'⟯ M') :
    IsOrientableB I M ↔ IsOrientableB I' M' :=
  ⟨IsOrientableB.of_diffeomorph hn Φ, IsOrientableB.of_diffeomorph hn Φ.symm⟩

/-! ### Change of the model space -/

/-- Charting a manifold over another model space, through a partial homeomorphism of model
spaces that is continuously differentiable in both directions, does not affect orientability. -/
theorem ModelChange.isOrientable_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    {ψ : OpenPartialHomeomorph H H'} (hψ : ContMDiffOn I I' 1 ψ ψ.source)
    (hψ' : ContMDiffOn I' I 1 ψ.symm ψ.target) (M : Type v) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] (h : ∀ x : M, chartAt H x x ∈ ψ.source)
    [IsManifold I' 1 (ModelChange ψ M h)] :
    IsOrientableB I' (ModelChange ψ M h) ↔ IsOrientableB I M :=
  (isOrientable_congr_diffeomorph le_rfl (ModelChange.diffeomorph I I' hψ hψ' M h)).symm

/-- A manifold over `ℝ^m`, charted over the half-space of dimension `m`, is orientable exactly
when the original manifold is. -/
theorem OverHalfSpace.isOrientable_iff (m : ℕ) [NeZero m] (M : Type v) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) 1 M] :
    IsOrientableB (𝓡∂ m) (OverHalfSpace m M) ↔ IsOrientableB (𝓡 m) M :=
  (isOrientable_congr_diffeomorph le_rfl (OverHalfSpace.diffeomorph m M 1)).symm

/-- A manifold without boundary over the half-space of dimension `m`, charted over `ℝ^m`, is
orientable exactly when the original manifold is. -/
theorem OverEuclidean.isOrientable_iff (m : ℕ) [NeZero m] (M : Type v) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace m) M] [BoundarylessManifold (𝓡∂ m) M]
    [IsManifold (𝓡∂ m) 1 M] :
    IsOrientableB (𝓡 m) (OverEuclidean m M) ↔ IsOrientableB (𝓡∂ m) M :=
  (isOrientable_congr_diffeomorph le_rfl (OverEuclidean.diffeomorph m M 1)).symm

/-- A manifold over `[0, ∞) × ℝ^m`, charted over the half-space of dimension `m + 1`, is
orientable exactly when the original manifold is. -/
theorem ProdOverHalfSpace.isOrientable_iff (m : ℕ) (P : Type v) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin m))) P]
    [IsManifold ((𝓡∂ 1).prod (𝓡 m)) 1 P] :
    IsOrientableB (𝓡∂ (m + 1)) (ProdOverHalfSpace m P) ↔ IsOrientableB ((𝓡∂ 1).prod (𝓡 m)) P :=
  (isOrientable_congr_diffeomorph le_rfl (ProdOverHalfSpace.diffeomorph m P 1)).symm

/-- A manifold over `ℝ × ℝ^m`, charted over the half-space of dimension `m + 1`, is orientable
exactly when the original manifold is. -/
theorem RealProdOverHalfSpace.isOrientable_iff (m : ℕ) (P : Type v) [TopologicalSpace P]
    [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin m))) P]
    [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 m)) 1 P] :
    IsOrientableB (𝓡∂ (m + 1)) (RealProdOverHalfSpace m P) ↔
      IsOrientableB (𝓘(ℝ, ℝ).prod (𝓡 m)) P :=
  (isOrientable_congr_diffeomorph le_rfl (RealProdOverHalfSpace.diffeomorph m P 1)).symm

/-- A manifold over `ℝ^m × [0, ∞) × ℝ^(k-1)`, charted over the half-space of dimension `n`, is
orientable exactly when the original manifold is. -/
theorem EuclideanProdOverHalfSpace.isOrientable_iff {m k n : ℕ} [NeZero k] [NeZero n]
    (e : Fin m ⊕ Fin k ≃ Fin n) (he : e (Sum.inr 0) = 0) (P : Type v) [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) P]
    [IsManifold ((𝓡 m).prod (𝓡∂ k)) 1 P] :
    IsOrientableB (𝓡∂ n) (EuclideanProdOverHalfSpace e he P) ↔
      IsOrientableB ((𝓡 m).prod (𝓡∂ k)) P :=
  (isOrientable_congr_diffeomorph le_rfl (EuclideanProdOverHalfSpace.diffeomorph e he P 1)).symm

/-- The orientation of `EuclideanProdOverHalfSpace e he P` that corresponds to an orientation of
`P`: the identity map carries one to the other. -/
noncomputable abbrev EuclideanProdOverHalfSpace.orientation {m k n : ℕ} [NeZero k] [NeZero n]
    (e : Fin m ⊕ Fin k ≃ Fin n) (he : e (Sum.inr 0) = 0) {P : Type*} [TopologicalSpace P]
    [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin m)) (EuclideanHalfSpace k)) P]
    [IsManifold ((𝓡 m).prod (𝓡∂ k)) 1 P] (o : Orientation ((𝓡 m).prod (𝓡∂ k)) P) :
    Orientation (𝓡∂ n) (EuclideanProdOverHalfSpace e he P) :=
  ModelChange.orientation (contMDiffOn_euclideanProdHalfSpace e he 1 _)
    (contMDiffOn_euclideanProdHalfSpace_symm e he 1 _) o

end Manifold
