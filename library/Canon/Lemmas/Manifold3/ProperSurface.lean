/-
Properly embedded surfaces: discs, closed surfaces, homeomorphisms of the ambient space.
-/
import Canon.Manifold3.ProperSurface
import Canon.Manifold3.EssentialDisc
import Canon.Lemmas.Manifold3.EmbeddedDisc
import Canon.Lemmas.Topology.DiscCone
import Canon.Lemmas.Manifold.HalfSpaceEmbedding

/-!
# Properly embedded surfaces: basic facts

* `Manifold3.isProperSurface_range_iff`: an embedded closed disc is a properly embedded surface
  if and only if its boundary circle is the part of it on the boundary of the ambient space.
* `Manifold3.isProperSurface_of_isProperDisc`, `Manifold3.isProperSurface_of_isProperDiscRel`,
  `Manifold3.isProperDisc_iff_isProperSurface`: the properly embedded discs are the properly
  embedded surfaces that are closed discs.
* `Manifold3.isProperSurface_of_forall_exists_chart`, `Manifold3.isProperSurface_empty`: closed
  surfaces off the boundary.
* `Manifold3.IsProperSurface.image`, `Manifold3.isProperSurface_image_iff`: homeomorphisms of the
  ambient space preserve properly embedded surfaces.
* `Manifold3.not_isProperSurface_of_subset_boundary`: a nonempty properly embedded surface does
  not lie in the boundary.
* `Manifold3.IsProperSurface.union`: disjoint unions of properly embedded surfaces.
-/

namespace Manifold3

open Topology Set Metric

variable {X : Type*} [TopologicalSpace X]

/-- An embedded closed disc is a properly embedded surface if and only if its boundary circle is
the part of it that lies on the boundary of the ambient space. -/
theorem isProperSurface_range_iff {f : closedBall (0 : ℂ) 1 → X} (hf : IsEmbedding f) :
    IsProperSurface (range f) ↔
      f ⁻¹' TopManifold.boundary 3 X = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
  have key : Subtype.val ⁻¹' TopManifold.boundary 3 X = TopManifold.boundary 2 ↥(range f) ↔
      f ⁻¹' TopManifold.boundary 3 X = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    rw [boundary_range_closedBall hf]
    constructor
    · intro h
      ext z
      have h2 := Set.ext_iff.mp h ⟨f z, mem_range_self z⟩
      rw [mem_preimage, mem_preimage, hf.injective.mem_set_image] at h2
      exact h2
    · intro h
      ext q
      obtain ⟨z, hz⟩ := q.2
      rw [mem_preimage, mem_preimage, ← hz, hf.injective.mem_set_image, ← h]
      rfl
  exact ⟨fun h => key.mp h.2.2.2, fun h => ⟨isCompact_range hf.continuous,
    hf.toHomeomorph.t2Space, exists_chart_range_closedBall hf, key.mpr h⟩⟩

/-- A properly embedded disc is a properly embedded surface. -/
theorem isProperSurface_of_isProperDisc {D : Set X} (h : IsProperDisc D) :
    IsProperSurface D := by
  obtain ⟨f, hf, rfl, hB⟩ := h
  exact (isProperSurface_range_iff hf).mpr hB

/-- A disc that is properly embedded relative to a set `B` is a properly embedded surface when
`B` is the boundary of the ambient space. -/
theorem isProperSurface_of_isProperDiscRel {B D : Set X} (hB : TopManifold.boundary 3 X = B)
    (h : IsProperDiscRel B D) : IsProperSurface D := by
  subst hB
  exact isProperSurface_of_isProperDisc h

/-- The properly embedded discs are the properly embedded surfaces that are closed discs. -/
theorem isProperDisc_iff_isProperSurface {D : Set X} :
    IsProperDisc D ↔ IsProperSurface D ∧ Nonempty (closedBall (0 : ℂ) 1 ≃ₜ ↥D) := by
  constructor
  · rintro ⟨f, hf, rfl, hB⟩
    exact ⟨(isProperSurface_range_iff hf).mpr hB, ⟨hf.toHomeomorph⟩⟩
  · rintro ⟨hS, ⟨e⟩⟩
    have hf : IsEmbedding fun z => (e z : X) := IsEmbedding.subtypeVal.comp e.isEmbedding
    have hr : range (fun z => (e z : X)) = D := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact (e z).2
      · intro hx
        exact ⟨e.symm ⟨x, hx⟩, by simp⟩
    refine ⟨_, hf, hr, ?_⟩
    rw [← hr] at hS
    exact (isProperSurface_range_iff hf).mp hS

/-- A compact Hausdorff subset that is locally homeomorphic to the plane and does not meet the
boundary of the ambient space is a properly embedded surface: a closed surface. -/
theorem isProperSurface_of_forall_exists_chart {S : Set X} (hc : IsCompact S) [T2Space ↥S]
    (hch : ∀ p : ↥S, ∃ ψ : OpenPartialHomeomorph ↥S (EuclideanSpace ℝ (Fin 2)), p ∈ ψ.source)
    (hd : Disjoint S (TopManifold.boundary 3 X)) : IsProperSurface S := by
  refine ⟨hc, inferInstance, fun p => ?_, ?_⟩
  · obtain ⟨ψ, hψ⟩ := hch p
    exact ⟨ψ.trans (EuclideanHalfSpace.expChart 2), by simpa using hψ⟩
  · rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hch]
    ext p
    simp only [mem_preimage, mem_empty_iff_false, iff_false]
    exact fun h => disjoint_left.mp hd p.2 h

/-- The empty set is a properly embedded surface. -/
theorem isProperSurface_empty : IsProperSurface (∅ : Set X) := by
  refine ⟨isCompact_empty, inferInstance, fun p => p.2.elim, ?_⟩
  ext p
  exact p.2.elim

/-- A homeomorphism of the ambient space maps properly embedded surfaces to properly embedded
surfaces. -/
theorem IsProperSurface.image {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X}
    (h : IsProperSurface S) : IsProperSurface (e '' S) := by
  obtain ⟨hc, ht, hch, hb⟩ := h
  have hg : ∀ q, (e.image S q : Y) = e q := fun q => rfl
  refine ⟨hc.image e.continuous, (e.image S).t2Space, fun p => ?_, ?_⟩
  · obtain ⟨Φ, hΦ⟩ := hch ((e.image S).symm p)
    exact ⟨(e.image S).symm.transOpenPartialHomeomorph Φ, hΦ⟩
  · rw [← TopManifold.image_boundary (n := 2) (e.image S), ← hb]
    ext q
    obtain ⟨z, rfl⟩ := (e.image S).surjective q
    rw [(e.image S).injective.mem_set_image, mem_preimage, mem_preimage, hg,
      TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding]

/-- The image of a set under a homeomorphism of the ambient space is a properly embedded surface
if and only if the set is. -/
theorem isProperSurface_image_iff {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X} :
    IsProperSurface (e '' S) ↔ IsProperSurface S := by
  refine ⟨fun h => ?_, fun h => h.image e⟩
  have h2 := h.image e.symm
  rwa [← image_comp, e.symm_comp_self, image_id] at h2

/-- A nonempty properly embedded surface does not lie in the boundary of the ambient space. -/
theorem not_isProperSurface_of_subset_boundary {S : Set X} (hS : S.Nonempty)
    (hSB : S ⊆ TopManifold.boundary 3 X) : ¬ IsProperSurface S := by
  rintro ⟨-, -, hch, hb⟩
  obtain ⟨p, hp⟩ := hS
  obtain ⟨Φ, hΦ⟩ := hch ⟨p, hp⟩
  obtain ⟨y, hy, hlt⟩ := EuclideanHalfSpace.exists_lt_of_isOpen Φ.open_target (Φ.map_source hΦ)
  have h1 : Φ.symm y ∈ TopManifold.boundary 2 ↥S := by
    rw [← hb]
    exact hSB (Φ.symm y).2
  have h2 := (TopManifold.mem_boundary_iff_of_mem_source Φ (Φ.map_target hy)).mp h1
  rw [Φ.right_inv hy] at h2
  have h3 := (Φ ⟨p, hp⟩).2
  linarith

/-- A properly embedded surface that is a relatively open part of a set gives that set its charts
and its boundary points. -/
theorem IsProperSurface.exists_chart_of_isOpen {A C : Set X} (hA : IsProperSurface A)
    (hAC : A ⊆ C) (ho : IsOpen {x : ↥C | (x : X) ∈ A}) (p : ↥C) (hp : (p : X) ∈ A) :
    (∃ φ : OpenPartialHomeomorph ↥C (EuclideanHalfSpace 2), p ∈ φ.source) ∧
      ((p : X) ∈ TopManifold.boundary 3 X ↔ p ∈ TopManifold.boundary 2 ↥C) := by
  have hj : IsOpenEmbedding (inclusion hAC) :=
    ⟨IsEmbedding.inclusion hAC, by rw [range_inclusion]; exact ho⟩
  have : Nonempty ↥A := ⟨⟨p, hp⟩⟩
  have hpe : inclusion hAC ⟨p, hp⟩ = p := rfl
  obtain ⟨Φ, hΦ⟩ := hA.2.2.1 ⟨p, hp⟩
  refine ⟨⟨(hj.toOpenPartialHomeomorph _).symm.trans Φ, ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨⟨p, hp⟩, rfl⟩
    · rw [mem_preimage, ← hpe, hj.toOpenPartialHomeomorph_left_inv]
      exact hΦ
  · rw [← hpe, TopManifold.mem_boundary_iff_of_isOpenEmbedding hj ⟨p, hp⟩, ← hA.2.2.2]
    rfl

/-- The union of two disjoint properly embedded surfaces of a Hausdorff space is a properly
embedded surface. -/
theorem IsProperSurface.union [T2Space X] {S₁ S₂ : Set X} (h₁ : IsProperSurface S₁)
    (h₂ : IsProperSurface S₂) (hd : Disjoint S₁ S₂) : IsProperSurface (S₁ ∪ S₂) := by
  have ho₁ : IsOpen {x : ↥(S₁ ∪ S₂) | (x : X) ∈ S₁} := by
    have h : {x : ↥(S₁ ∪ S₂) | (x : X) ∈ S₁} = Subtype.val ⁻¹' S₂ᶜ := by
      ext x
      exact ⟨fun hx hx' => disjoint_left.mp hd hx hx', fun hx => x.2.resolve_right hx⟩
    rw [h]
    exact h₂.1.isClosed.isOpen_compl.preimage continuous_subtype_val
  have ho₂ : IsOpen {x : ↥(S₁ ∪ S₂) | (x : X) ∈ S₂} := by
    have h : {x : ↥(S₁ ∪ S₂) | (x : X) ∈ S₂} = Subtype.val ⁻¹' S₁ᶜ := by
      ext x
      exact ⟨fun hx hx' => disjoint_left.mp hd hx' hx, fun hx => x.2.resolve_left hx⟩
    rw [h]
    exact h₁.1.isClosed.isOpen_compl.preimage continuous_subtype_val
  have key : ∀ p : ↥(S₁ ∪ S₂),
      (∃ φ : OpenPartialHomeomorph ↥(S₁ ∪ S₂) (EuclideanHalfSpace 2), p ∈ φ.source) ∧
        ((p : X) ∈ TopManifold.boundary 3 X ↔ p ∈ TopManifold.boundary 2 ↥(S₁ ∪ S₂)) := by
    intro p
    rcases p.2 with hp | hp
    · exact h₁.exists_chart_of_isOpen subset_union_left ho₁ p hp
    · exact h₂.exists_chart_of_isOpen subset_union_right ho₂ p hp
  exact ⟨h₁.1.union h₂.1, inferInstance, fun p => (key p).1, Set.ext fun p => (key p).2⟩

end Manifold3
