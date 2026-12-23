import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Weights
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Topology.Algebra.ContinuousAffineMap

/-!
# Coordinates in a placed complex of tetrahedra

A vertex map realises a complex of tetrahedra in space when points of its tetrahedra have one
weight. Then each tetrahedron has barycentric coordinates on all of space, and faces meet in their
common faces.

## Main definitions

* `Canon.TetraComplex.IsEmbeddedAt`: a vertex map realising the complex.
* `Canon.TetraComplex.IsEmbeddedAt.coord`: the barycentric coordinates of a tetrahedron.
-/

noncomputable section

namespace Canon.TetraComplex

open Finset PLDisc Module

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} {K : TetraComplex V} {x : V → E}

/-- A vertex map realises a complex when a point has only one set of barycentric coordinates
carried by tetrahedra. -/
def IsEmbeddedAt {E : Type*} [AddCommGroup E] [Module ℝ E] (K : TetraComplex V) (x : V → E) :
    Prop :=
  ∀ s ∈ K.tets, ∀ t ∈ K.tets, ∀ w w' : V → ℝ, PLDisc.IsWeight s w → PLDisc.IsWeight t w' →
    ∑ v ∈ s, w v • x v = ∑ v ∈ t, w' v • x v → w = w'

variable [DecidableEq V]

namespace IsEmbeddedAt

variable (h : K.IsEmbeddedAt x) {s t f g : Finset V}
include h

omit [DecidableEq V] in
/-- The vertices of a tetrahedron are affinely independent. -/
theorem affineIndependent (hs : s ∈ K.tets) : AffineIndependent ℝ fun v : s => x v :=
  affineIndependent_of_weight_eq (h s hs s hs)

/-- The vertices of a tetrahedron as an affine basis of space. -/
def basis (hs : s ∈ K.tets) : AffineBasis s ℝ E :=
  ⟨fun v => x v, h.affineIndependent hs,
    (h.affineIndependent hs).affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by
      simp [K.card_of_mem s hs])⟩

/-- The barycentric coordinate of a point at a vertex of a tetrahedron. -/
def coord (hs : s ∈ K.tets) (v : V) : E →ᴬ[ℝ] ℝ :=
  if hv : v ∈ s then
    ⟨(h.basis hs).coord ⟨v, hv⟩, ((h.basis hs).coord ⟨v, hv⟩).continuous_of_finiteDimensional⟩
  else 0

theorem coord_apply (hs : s ∈ K.tets) (v : s) (q : E) :
    h.coord hs v q = (h.basis hs).coord v q := by
  rw [coord, dif_pos v.2]
  rfl

/-- The coordinates in a tetrahedron add up to one. -/
theorem sum_coord (hs : s ∈ K.tets) (q : E) : ∑ v ∈ s, h.coord hs v q = 1 := by
  rw [← sum_coe_sort s, ← (h.basis hs).sum_coord_apply_eq_one q]
  exact sum_congr rfl fun v _ => h.coord_apply hs v q

/-- A point is the combination of the vertices by its coordinates. -/
theorem sum_coord_smul (hs : s ∈ K.tets) (q : E) : ∑ v ∈ s, h.coord hs v q • x v = q := by
  rw [← sum_coe_sort s]
  refine Eq.trans (sum_congr rfl fun v _ => ?_) ((h.basis hs).linear_combination_coord_eq_self q)
  rw [h.coord_apply hs v q]
  rfl

/-- The coordinates are the only coefficients of sum one. -/
theorem coord_eq (hs : s ∈ K.tets) {c : V → ℝ} (hc : ∑ v ∈ s, c v = 1) {u : V} (hu : u ∈ s) :
    h.coord hs u (∑ v ∈ s, c v • x v) = c u := by
  have hc' : ∑ v : s, c v = 1 := by rwa [sum_coe_sort s c]
  have e := (h.basis hs).coord_apply_combination_of_mem (mem_univ (⟨u, hu⟩ : s)) hc'
  rw [affineCombination_eq_linear_combination _ _ _ hc'] at e
  rw [← sum_coe_sort s fun v => c v • x v]
  exact (h.coord_apply hs ⟨u, hu⟩ _).trans e

/-- A face of a tetrahedron is where its coordinates are nonnegative and the others zero. -/
theorem mem_convexHull_iff (hs : s ∈ K.tets) (hf : f ⊆ s) {q : E} :
    q ∈ convexHull ℝ (x '' (f : Set V)) ↔
      (∀ v ∈ s, 0 ≤ h.coord hs v q) ∧ ∀ v ∈ s, v ∉ f → h.coord hs v q = 0 := by
  constructor
  · intro hq
    obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hq
    obtain ⟨hw', he⟩ := hw.mono (x := x) hf
    rw [← he]
    exact ⟨fun v hv => (h.coord_eq hs hw'.sum_eq hv).symm ▸ hw.nonneg v,
      fun v hv hvf => (h.coord_eq hs hw'.sum_eq hv).trans (hw.eq_zero v hvf)⟩
  · rintro ⟨hn, h0⟩
    have hsum : ∑ v ∈ f, h.coord hs v q = 1 :=
      (sum_subset hf fun v hv hvf => h0 v hv hvf).trans (h.sum_coord hs q)
    have hqe : ∑ v ∈ f, h.coord hs v q • x v = q :=
      (sum_subset hf fun v hv hvf => by rw [h0 v hv hvf, zero_smul]).trans (h.sum_coord_smul hs q)
    exact hqe ▸ (convex_convexHull ℝ _).sum_mem (fun v hv => hn v (hf hv)) hsum
      fun v hv => subset_convexHull ℝ _ ⟨v, hv, rfl⟩

/-- A tetrahedron is where its coordinates are nonnegative. -/
theorem mem_tet_iff (hs : s ∈ K.tets) {q : E} :
    q ∈ convexHull ℝ (x '' (s : Set V)) ↔ ∀ v ∈ s, 0 ≤ h.coord hs v q := by
  rw [h.mem_convexHull_iff hs subset_rfl]
  exact and_iff_left fun v hv hv' => absurd hv hv'

/-- The coordinates of a vertex. -/
theorem coord_vertex (hs : s ∈ K.tets) {a u : V} (ha : a ∈ s) (hu : u ∈ s) :
    h.coord hs u (x a) = if u = a then 1 else 0 := by
  have := h.coord_eq hs (c := fun v => if v = a then 1 else 0) (by simp [ha]) hu
  simpa [ite_smul, sum_ite_eq', ha] using this

/-- Faces meet in their common face. -/
theorem convexHull_inter (hs : s ∈ K.tets) (ht : t ∈ K.tets) (hf : f ⊆ s) (hg : g ⊆ t) :
    convexHull ℝ (x '' (f : Set V)) ∩ convexHull ℝ (x '' (g : Set V)) ⊆
      convexHull ℝ (x '' ((f ∩ g : Finset V) : Set V)) := by
  rintro q ⟨hqf, hqg⟩
  obtain ⟨w, hw, rfl⟩ := exists_weight_of_mem_convexHull hqf
  obtain ⟨w', hw', e⟩ := exists_weight_of_mem_convexHull hqg
  obtain ⟨hws, hes⟩ := hw.mono (x := x) hf
  obtain ⟨hwt, het⟩ := hw'.mono (x := x) hg
  obtain rfl := h s hs t ht w w' hws hwt (by rw [hes, het, e])
  obtain ⟨hu, hue⟩ := hw.restrict (x := x) (inter_subset_left (s₂ := g))
    fun v hv hvg => hw'.eq_zero v fun hvg' => hvg (mem_inter.2 ⟨hv, hvg'⟩)
  exact hue ▸ hu.sum_mem_convexHull x

end IsEmbeddedAt

end Canon.TetraComplex
