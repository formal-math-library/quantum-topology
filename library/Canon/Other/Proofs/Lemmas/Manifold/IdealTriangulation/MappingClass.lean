import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Map
import Canon.Other.Proofs.Manifold.Surface.ModularGroupoid

/-!
# Mapping classes and flips

The image of a triangulation under an isomorphism of the surface has the same gluing, and images
preserve re-indexings and flips. So a mapping class that fixes one indexed triangulation up to
isotopy fixes every triangulation joined to it by re-indexings and flips, once flips are unique up
to isotopy.

## Main results

* `Canon.IdealTriangulation.gluing_map`
* `Canon.IdealTriangulation.IsImage.self_of_steps`
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open Set

namespace Canon

variable {S T' : MarkedSurface}

/-- An isomorphism reflects isotopy of ideal arcs. -/
theorem IdealArc.IsIsotopic.of_map {f : S.Iso T'} {a b : IdealArc S}
    (h : (a.map f).IsIsotopic (b.map f)) : a.IsIsotopic b := by
  obtain ⟨H, hc, hH, h₀, h₁⟩ := h
  set g := f.toDiffeomorph.toHomeomorph
  have hg : ∀ x, g x ∈ T'.marked ↔ x ∈ S.marked := fun x => f.apply_mem_marked_iff
  refine ⟨fun z => g.symm (H z), g.symm.continuous.comp_continuousOn hc, fun t => ?_, ?_, ?_⟩
  · obtain ⟨m₀, m₁, hi, hm⟩ := hH t
    refine ⟨(hg _).1 ?_, (hg _).1 ?_, g.symm.injective.comp_injOn hi, fun s hs hmem => hm hs ?_⟩
    · rwa [g.apply_symm_apply]
    · rwa [g.apply_symm_apply]
    · have := (hg (g.symm (H (t, s)))).2 hmem
      rwa [g.apply_symm_apply] at this
  · rw [← g.symm.injective.injOn.image_eq_image_iff (subset_univ _) (subset_univ _)] at h₀
    rw [image_image] at h₀
    simpa [IdealArc.inner_map, image_image, g] using h₀
  · rw [← g.symm.injective.injOn.image_eq_image_iff (subset_univ _) (subset_univ _)] at h₁
    rw [image_image] at h₁
    simpa [IdealArc.inner_map, image_image, g] using h₁

namespace IdealTriangulation

variable {T U V : IdealTriangulation S} {f : S.Iso S}

/-- The image of a triangulation has the gluing of the triangulation. -/
theorem gluing_map (f : S.Iso T') (T : IdealTriangulation S) : (T.map f).gluing = T.gluing :=
  rfl

/-- A triangulation is carried onto its image. -/
theorem isImage_map (f : S.Iso S) (T : IdealTriangulation S) : IsImage f T (T.map f) :=
  ⟨rfl, Homeomorph.refl _, .refl, fun i => by simp [map, IdealArc.inner_map]⟩

/-- Being the image of `T` under `f` is being, up to isotopy, the triangulation `T.map f`. -/
theorem IsImage.isReindexing (h : IsImage f T U) :
    ∃ h' : T.numEdges = U.numEdges, IsReindexing U (T.map f) (finCongr h') := by
  obtain ⟨h', φ, hφ, e⟩ := h
  refine ⟨h', φ, hφ, fun i => ?_⟩
  show φ '' ((T.edge i).map f).inner = (U.edge (Fin.cast h' i)).inner
  rw [IdealArc.inner_map]
  exact e i

/-- A mapping class fixes an indexed triangulation exactly when the image is that triangulation,
with the same indices, up to isotopy. -/
theorem isImage_self_iff : IsImage f T T ↔ IsReindexing T (T.map f) (Equiv.refl _) := by
  constructor
  · intro h
    obtain ⟨h', hr⟩ := h.isReindexing
    exact hr
  · rintro ⟨φ, hφ, e⟩
    refine ⟨rfl, φ, hφ, fun i => ?_⟩
    have := e i
    rw [show ((T.map f).edge i).inner = f.toDiffeomorph '' (T.edge i).inner from
      IdealArc.inner_map f _] at this
    exact this

/-- The image of a re-indexing is a re-indexing. -/
theorem IsReindexing.map {τ : Fin U.numEdges ≃ Fin T.numEdges} (h : IsReindexing T U τ)
    (f : S.Iso S) : IsReindexing (T.map f) (U.map f) τ := by
  obtain ⟨φ, hφ, e⟩ := h
  set g := f.toDiffeomorph.toHomeomorph
  refine ⟨(g.symm.trans φ).trans g, hφ.conj f.image_marked, fun i => ?_⟩
  show _ '' ((U.edge i).map f).inner = ((T.edge (τ i)).map f).inner
  rw [IdealArc.inner_map, IdealArc.inner_map, ← e i]
  simp [image_image, g]

/-- The image of a flip is a flip. -/
theorem IsMarkedFlip.map {a : Fin T.numEdges} {π : Fin T.numEdges ≃ Fin U.numEdges}
    (h : IsMarkedFlip T U a π) (f : S.Iso S) : IsMarkedFlip (T.map f) (U.map f) a π := by
  obtain ⟨hne, φ, hφ, e⟩ := h
  set g := f.toDiffeomorph.toHomeomorph
  refine ⟨fun hiso => hne hiso.of_map, (g.symm.trans φ).trans g, hφ.conj f.image_marked,
    fun j hj => ?_⟩
  show _ '' ((T.edge j).map f).inner = ((U.edge (π j)).map f).inner
  rw [IdealArc.inner_map, IdealArc.inner_map, ← e j hj]
  simp [image_image, g]

/-- A diagonal exchange is a flip with the indices kept. -/
theorem IsFlip.isMarkedFlip {i : Fin T.numEdges} (h : IsFlip T U i) :
    ∃ h' : T.numEdges = U.numEdges, IsMarkedFlip T U i (finCongr h') := by
  obtain ⟨h', hne, hφ⟩ := h
  exact ⟨h', hne, hφ⟩

/-- A flip of a re-indexed triangulation is a flip of the triangulation. -/
theorem IsMarkedFlip.of_isReindexing_left {τ : Fin U.numEdges ≃ Fin T.numEdges}
    (h : IsReindexing T U τ) {a : Fin U.numEdges} {π : Fin U.numEdges ≃ Fin V.numEdges}
    (hf : IsMarkedFlip U V a π) : IsMarkedFlip T V (τ a) (τ.symm.trans π) := by
  obtain ⟨ψ, hψ, e'⟩ := h
  obtain ⟨hne, φ, hφ, e⟩ := hf
  refine ⟨fun hiso => hne ?_, ψ.symm.trans φ, hψ.symm.trans hφ, fun j hj => ?_⟩
  · rw [Equiv.trans_apply, τ.symm_apply_apply] at hiso
    exact (IdealArc.IsIsotopic.of_isotopicToId hψ (e' a)).trans hiso
  · obtain ⟨k, rfl⟩ := τ.surjective j
    rw [Equiv.trans_apply, τ.symm_apply_apply, ← e' k,
      ← e k fun h => hj (congrArg τ h), image_image]
    simp

/-- If flips are unique up to isotopy, a mapping class that fixes an indexed triangulation fixes
every triangulation joined to it by re-indexings and flips. -/
theorem IsImage.self_of_steps
    (huniq : ∀ (T U U₂ : IdealTriangulation S) (a : Fin T.numEdges)
      (π : Fin T.numEdges ≃ Fin U.numEdges) (π₂ : Fin T.numEdges ≃ Fin U₂.numEdges),
      IsMarkedFlip T U a π → IsMarkedFlip T U₂ a π₂ → IsReindexing U U₂ (π₂.symm.trans π))
    (h : IsImage f T T)
    (hs : Relation.ReflTransGen
      (fun T U => (∃ τ, IsReindexing T U τ) ∨ ∃ a π, IsMarkedFlip T U a π) T U) :
    IsImage f U U := by
  induction hs with
  | refl => exact h
  | @tail V W _ hVW ih =>
    rw [isImage_self_iff] at ih ⊢
    rcases hVW with ⟨τ, hτ⟩ | ⟨a, π, hπ⟩
    · obtain ⟨φ, hφ, e⟩ := (hτ.symm.trans ih).trans (hτ.map f)
      refine ⟨φ, hφ, fun i => (e i).trans (congrArg (fun j => (W.edge j).inner) ?_)⟩
      exact τ.symm_apply_apply i
    · have hπ' : IsMarkedFlip V (W.map f) a π := (hπ.map f).of_isReindexing_left ih
      obtain ⟨φ, hφ, e⟩ := huniq V W (W.map f) a π π hπ hπ'
      refine ⟨φ, hφ, fun i => (e i).trans (congrArg (fun j => (W.edge j).inner) ?_)⟩
      exact π.apply_symm_apply i

end IdealTriangulation

end Canon

end
