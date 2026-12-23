/-
Edges on decorated spheres along which tangent vectors point.
-/
import Canon.Lemmas.Supplements.RTDefect.Crossings
import Canon.Lemmas.Supplements.RTDefect.PieceChange
import Canon.Lemmas.Supplements.RTDefect.Tangents
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.StarStep

/-!
# Edges along which tangent vectors point

## Main definitions

* `Supplements.IsGuided S R M`: tangent vectors point along the edges `R` in the regions, and the
  walls consist of pieces between the points `M`.

## Main results

* `Supplements.IsGuided.starEdge`, `Supplements.IsGuided.of_starEdge`: other edges can be cut,
  and the halves of an edge in a region can be joined again.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex FurtherTheory FurtherTheory.RTDefect FurtherNotions.RTDefect

noncomputable section

universe v

namespace Supplements

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S S' : StratifiedComplex (HigherLabel P E) 1} {R : Set (ℕ × ℕ)} {M : Set ℕ} {a b w : ℕ}

/-- Edges `R` in the regions of a decorated sphere, on which tangent vectors lie, and points `M`
between which the walls consist of pieces. -/
structure IsGuided (S : StratifiedComplex (HigherLabel P E) 1) (R : Set (ℕ × ℕ)) (M : Set ℕ) :
    Prop where
  isDefectSphere : IsDefectSphere (higherData P E).adjacency (i := 0) S
  exists_region : ∀ x ∈ R, x.1 ≠ x.2 ∧ ∃ c, S.label {x.1, x.2} = some ⟨3, c⟩
  isTangent : ∀ x ∈ R, IsTangent S x.1 x.2
  exists_piece : ∀ u t, IsWallEdge S u t → ∃ l, IsArc S M l ∧ [u, t] <:+: l

/-- Edges away from the edge `{a, b}` keep their names when this is cut. -/
theorem starName_eq_self (hw : w ∉ S.vertices) {p v : ℕ} (hp : p ∈ S.vertices) (hv : v ∈ S.vertices)
    (h : ({p, v} : Finset ℕ) ≠ {a, b}) : starName a b w (p, v) = some (p, v) := by
  refine starName_of_ne (ne_of_mem_of_not_mem hp hw) (ne_of_mem_of_not_mem hv hw) ?_ ?_
  · rintro ⟨⟩
    exact h rfl
  · rintro ⟨⟩
    exact h (Finset.pair_comm _ _)

theorem label_starEdge_of_ne (hab : a ≠ b) (hw : w ∉ S.vertices) {p v : ℕ} (hp : p ∈ S.vertices)
    (hv : v ∈ S.vertices) (hpv : p ≠ v) (h : ({p, v} : Finset ℕ) ≠ {a, b}) :
    (S.starEdge a b w).label {p, v} = S.label {p, v} := by
  rw [label_starEdge_of_mem hw hp hv, if_neg]
  exact fun h' => h (Finset.eq_of_subset_of_card_le h'
    (by rw [Finset.card_pair hab, Finset.card_pair hpv])).symm

/-- Tangent vectors away from the edge `{a, b}`, before and after this is cut. -/
theorem _root_.DefectTQFT.RTDefect.isTangentOf_starEdge_iff {I : Finset ι} (hab : a ≠ b)
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {p v : ℕ} (hpv : p ≠ v)
    (hf : {p, v} ∈ S.faces) (h : ({p, v} : Finset ℕ) ≠ {a, b}) {X : StrandLabel P E I} {ε : ℤˣ} :
    IsTangentOf (S.starEdge a b w) X ε p v ↔ IsTangentOf S X ε p v := by
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hp : p ∈ S.vertices := mem_vertices_of_mem hf (by simp)
  have hv : v ∈ S.vertices := mem_vertices_of_mem hf (by simp)
  exact isTangentOf_iff (areRenamed_starName hab he hw hS' hp) hS hS' (starName_eq_self hw hp hv h)
    ⟨hpv.symm, mem_faces.2 (label_starEdge_of_ne hab hw hp hv hpv h ▸ mem_faces.1 hf)⟩

/-- Edges and tangent vectors away from the edge `{a, b}`, before and after this is cut. -/
theorem label_and_isTangent_starEdge (hab : a ≠ b) (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S) {p v : ℕ} (hp : p ∈ S.vertices)
    (hv : v ∈ S.vertices) (hpv : p ≠ v) (h : ({p, v} : Finset ℕ) ≠ {a, b}) :
    (S.starEdge a b w).label {p, v} = S.label {p, v} ∧
      ({p, v} ∈ S.faces → (IsTangent (S.starEdge a b w) p v ↔ IsTangent S p v)) := by
  have hS' : IsDefectSphere (higherData P E).adjacency (i := 0) (S.starEdge a b w) :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩ hS
  have hl := label_starEdge_of_ne hab hw hp hv hpv h
  exact ⟨hl, fun hf => isTangent_iff (areRenamed_starName hab he hw hS' hp) hS hS'
    (starName_eq_self hw hp hv h) ⟨hpv.symm, mem_faces.2 (hl ▸ hf)⟩⟩

/-- Cutting another edge. -/
theorem IsGuided.starEdge (h : IsGuided S R M) (hM : M ⊆ S.vertices) (hab : a ≠ b)
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices)
    (hR : ∀ x ∈ R, ({x.1, x.2} : Finset ℕ) ≠ {a, b}) : IsGuided (S.starEdge a b w) R M := by
  have key (x) (hx : x ∈ R) : (S.starEdge a b w).label {x.1, x.2} = S.label {x.1, x.2} ∧
      (IsTangent (S.starEdge a b w) x.1 x.2 ↔ IsTangent S x.1 x.2) := by
    obtain ⟨hne, c, hc⟩ := h.exists_region x hx
    have hf : {x.1, x.2} ∈ S.faces := mem_faces.2 (by rw [hc]; rfl)
    have hk := label_and_isTangent_starEdge hab he hw h.isDefectSphere
      (mem_vertices_of_mem hf (by simp)) (mem_vertices_of_mem hf (by simp)) hne (hR x hx)
    exact And.intro hk.1 (hk.2 hf)
  refine ⟨FurtherNotions.DefectData.isDefectSphere_of_equivalent ⟨isoStarEdge hab hw he⟩
    h.isDefectSphere, fun x hx => ?_, fun x hx => (key x hx).2.2 (h.isTangent x hx),
    exists_piece_starEdge_of_subset hab he hw hM h.exists_piece⟩
  rw [(key x hx).1]
  exact h.exists_region x hx

/-- Joining the two halves of an edge. -/
theorem IsGuided.of_starEdge (h : IsGuided (S.starEdge a b w) R M) (hab : a ≠ b)
    (he : {a, b} ∈ S.faces) (hw : w ∉ S.vertices) (hR : ∀ x ∈ R, x.1 ≠ w ∧ x.2 ≠ w) {c : ι}
    (hc : S.label {a, b} = some ⟨3, c⟩) : IsGuided S R M := by
  have hS : IsDefectSphere (higherData P E).adjacency (i := 0) S :=
    FurtherNotions.DefectData.isDefectSphere_of_equivalent
      (equivalence_equivalent.symm ⟨isoStarEdge hab hw he⟩) h.isDefectSphere
  have hv {s : Finset ℕ} {v : ℕ} (hs : s ∈ (S.starEdge a b w).faces) (hv : v ∈ s) (hvw : v ≠ w) :
      v ∈ S.vertices := by
    have := mem_vertices_of_mem hs hv
    rw [← mem_vertexFinset, vertexFinset_starEdge hab hw he, Finset.mem_insert] at this
    exact mem_vertexFinset.1 (this.resolve_left hvw)
  have key (x) (hx : x ∈ R) : (S.starEdge a b w).label {x.1, x.2} = S.label {x.1, x.2} ∧
      (IsTangent (S.starEdge a b w) x.1 x.2 ↔ IsTangent S x.1 x.2) := by
    obtain ⟨hne, c, hc⟩ := h.exists_region x hx
    have hf : {x.1, x.2} ∈ (S.starEdge a b w).faces := mem_faces.2 (by rw [hc]; rfl)
    have hk := label_and_isTangent_starEdge hab he hw hS (hv hf (by simp) (hR x hx).1)
      (hv hf (by simp) (hR x hx).2) hne fun e => (mem_faces_starEdge.1 hf).1 e.symm.subset
    exact And.intro hk.1 (hk.2 (mem_faces.2 (hk.1 ▸ hf)))
  refine ⟨hS, fun x hx => ?_, fun x hx => (key x hx).2.1 (h.isTangent x hx), fun u t hut => ?_⟩
  · rw [← (key x hx).1]
    exact h.exists_region x hx
  · have hi {u t : ℕ} := isWallEdge_starEdge_of_region hab he hw hc (u := u) (t := t)
    obtain ⟨l, hl, hut⟩ := h.exists_piece u t (hi.2 hut)
    exact ⟨l, ⟨hl.1, hl.2.1.imp fun _ _ => hi.1, hl.2.2⟩, hut⟩

end Supplements

end
