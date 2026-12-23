import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Fold
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron

/-!
# Transversal singular discs

A folded disc mapped into a polyhedral 3-manifold by its vertices so that, along the double
curves, two sheets cross transversally: near a double vertex they are the zero sets of two affine
functions on each face of the manifold, and the displacements along the face of the vertex give
these functions all values.
-/

open Set Topology
open Canon.TriangleSurface

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : Type*} [DecidableEq α]
  [DecidableEq E]

/-- A folded disc in the space of `K` whose sheets cross transversally. For a double vertex `v`
the function `φ v κ` on the face `κ` vanishes on the sheet through `v`, and `φ (σ v) κ` on the
other one. -/
structure IsTransversalDisc (K : Geometry.SimplicialComplex ℝ E) (R : Set E)
    (T : Finset (Finset α)) (g : α → E) (σ : α → α) (φ : α → Finset E → E →ᴬ[ℝ] ℝ) : Prop
    extends IsFolded T g σ where
  affineIndependent : ∀ t ∈ T, AffineIndependent ℝ fun x : t ↦ g x
  inter_subset : ∀ s ∈ T, ∀ t ∈ T, convexHull ℝ (g '' s) ∩ convexHull ℝ (g '' t) ⊆
    convexHull ℝ (↑(s.image g ∩ t.image g) : Set E)
  exists_face : ∀ t ∈ T, ∃ τ ∈ K.faces, ∀ x ∈ t, g x ∈ convexHull ℝ (τ : Set E)
  rim_subset : ∀ e ∈ boundary T, convexHull ℝ (g '' e) ⊆ R
  exists_boundary_edge : ∀ t ∈ T, ∀ β ∈ K.faces,
    convexHull ℝ (β : Set E) ⊆ plBoundary 3 K.space → ∀ a ⊆ t, a.Nonempty →
    (∀ x ∈ a, g x ∈ convexHull ℝ (β : Set E)) → ∃ e ∈ boundary T, a.image g ⊆ e.image g
  exists_direction : ∀ v ∈ vertices (partners σ T), ∀ p q : ℝ, ∃ f ∈ K.faces, g v ∈ openFace f ∧
    ∃ u ∈ vectorSpan ℝ (openFace f), ∀ κ ∈ K.faces, g v ∈ convexHull ℝ (κ : Set E) →
      (φ v κ).contLinear u = p ∧ (φ (σ v) κ).contLinear u = q
  value_congr : ∀ v ∈ vertices (partners σ T), ∀ κ ∈ K.faces, ∀ κ' ∈ K.faces, ∀ x ∈ vertices T,
    g v ∈ convexHull ℝ (κ : Set E) → g x ∈ convexHull ℝ (κ : Set E) →
    g v ∈ convexHull ℝ (κ' : Set E) → g x ∈ convexHull ℝ (κ' : Set E) →
    φ v κ (g x) = φ v κ' (g x)
  value_eq_zero : ∀ t ∈ T, ∀ v ∈ t, v ∈ vertices (partners σ T) → ∀ x ∈ t, ∀ κ ∈ K.faces,
    g v ∈ convexHull ℝ (κ : Set E) → g x ∈ convexHull ℝ (κ : Set E) →
    φ v κ (g x) = 0 ∧ (φ (σ v) κ (g x) = 0 ↔ x ∈ vertices (partners σ T))
  sheet_congr : ∀ t ∈ T, ∀ v ∈ t, ∀ x ∈ t, v ∈ vertices (partners σ T) →
    x ∈ vertices (partners σ T) → ∀ κ ∈ K.faces, g v ∈ convexHull ℝ (κ : Set E) →
    g x ∈ convexHull ℝ (κ : Set E) → φ x κ = φ v κ ∧ φ (σ x) κ = φ (σ v) κ
  mem_partners_of_double : ∀ t ∈ T, ∀ v ∈ t, ∀ x ∈ t, v ≠ x → v ∈ vertices (partners σ T) →
    x ∈ vertices (partners σ T) → ({v, x} : Finset α) ∈ partners σ T
  exists_off : ∀ t ∈ T, ∀ v ∈ t, v ∈ vertices (partners σ T) →
    ∃ x ∈ t, x ∉ vertices (partners σ T)
  same_side : ∀ t ∈ T, ∀ v ∈ t, v ∈ vertices (partners σ T) → ∀ x ∈ t, ∀ y ∈ t,
    x ∉ vertices (partners σ T) → y ∉ vertices (partners σ T) → ∀ κ ∈ K.faces,
    g v ∈ convexHull ℝ (κ : Set E) → g x ∈ convexHull ℝ (κ : Set E) →
    g y ∈ convexHull ℝ (κ : Set E) → 0 < φ (σ v) κ (g x) * φ (σ v) κ (g y)
  opposite_side : ∀ e ∈ partners σ T, ∀ v ∈ e, ∀ s ∈ T, ∀ t ∈ T, s ≠ t → e ⊆ s → e ⊆ t →
    ∀ x ∈ s, ∀ y ∈ t, x ∉ vertices (partners σ T) → y ∉ vertices (partners σ T) →
    ∀ κ ∈ K.faces, ∀ κ' ∈ K.faces, g v ∈ convexHull ℝ (κ : Set E) →
    g x ∈ convexHull ℝ (κ : Set E) → g v ∈ convexHull ℝ (κ' : Set E) →
    g y ∈ convexHull ℝ (κ' : Set E) → φ (σ v) κ (g x) * φ (σ v) κ' (g y) < 0

end Canon
