/-
Representatives from chains of diagonal exchanges.
-/
import Canon.Lemmas.FareySet.Holonomy
import Canon.Lemmas.FareySet.NondegenerateFlips
import Canon.Lemmas.FareySet.SurfaceLiftCorners
import Canon.Lemmas.Surface.FatGraph.FlipTransfer
import Canon.Lemmas.Surface.FatGraph.UnmarkedRepresents
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Representatives from chains of diagonal exchanges

Any two ideal triangulations on one Farey set are joined by diagonal exchanges, so their dual
graphs transfer.  When one of them lies under the image of the other by a homeomorphism, this
gives a fat map of the dual graph which represents the mapping class of the homeomorphism.

* `FareySet.IdealTriangulation.Realisation.nonempty`: every triangulation on the Farey set lies
  over one of the surface without boundary edges as soon as one does.
* `FareySet.IdealTriangulation.Realisation.transfers`: any two dual graphs transfer.
* `Surface.FatGraph.exists_represents_of_realisations`: the representative.
-/

noncomputable section

open Filter
open scoped Manifold

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {Γ : Type*} {C : Type*} [Group Γ] [CircularOrder C]
  [MulAction Γ C] {E : Type*} [TopologicalSpace E] [MulAction Γ E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T T' : IdealTriangulation Γ p cusp ι}

namespace Realisation

/-- Every triangulation on the Farey set lies over one of the surface without boundary edges as
soon as one does. -/
protected theorem nonempty (R : Realisation T) (U : IdealTriangulation Γ p cusp ι) :
    Nonempty (Realisation U) := by
  have hT : ∀ i, T.IsInnerEdge i := fun i =>
    (forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map T R.triangulation R.cornerMap
      R.isCornerMap.label_eq R.isCornerMap.rotate R.isCornerMap.surj R.isCornerMap.eq_iff i).2
      (R.not_isBoundaryEdge i)
  obtain ⟨n, T₀, π, h1, h2, h3, h4, h5⟩ := U.exists_surface
  exact ⟨⟨n, T₀, π, ⟨h1, h2, h3, h4⟩, h5, fun i =>
    (forall_exists_sbtw_iff_not_isBoundaryEdge_of_corner_map U T₀ π h1 h2 h3 h4 i).1
      (isInnerEdge_of_forall T U hT i)⟩⟩

/-- The dual graphs at the two ends of a chain of diagonal exchanges transfer. -/
theorem transfers_of_reflTransGen
    (h : Relation.ReflTransGen
      (fun U U' : IdealTriangulation Γ p cusp ι => ∃ i, U.IsFlip U' i) T T')
    (R : Realisation T) (R' : Realisation T') : R.Transfers R' := by
  induction h with
  | refl => exact R.transfers_of_isCorner_iff R' fun _ _ _ => Iff.rfl
  | tail _ hf ih =>
    obtain ⟨i, hf⟩ := hf
    obtain ⟨R₁⟩ := R.nonempty _
    exact (ih R₁).trans (hf.transfers R₁ R')

/-- **Any two dual graphs transfer.** -/
protected theorem transfers (R : Realisation T) (R' : Realisation T') : R.Transfers R' := by
  have := T.isFareyAction
  have := R.triangulation.finite_faces
  have : Finite ι := Finite.of_surjective (fun q : Fin R.size × Fin 3 =>
    R.triangulation.side q.1 q.2) fun i => by
      obtain ⟨f, j, h⟩ := R.triangulation.side_surjective i
      exact ⟨(f, j), h⟩
  obtain ⟨α, hα⟩ := exists_reflTransGen_isFlip T T'
  obtain ⟨R₁⟩ := R.nonempty (T'.reindex α)
  refine (R.transfers_of_reflTransGen hα R₁).trans (R₁.transfers_of_isCorner_iff R' fun v x y => ?_)
  simp only [IdealTriangulation.IsCorner, IdealTriangulation.reindex, Option.isSome_map]

end Realisation

end IdealTriangulation

end FareySet

namespace Surface

namespace FatGraph

open FareySet FareySet.IdealTriangulation

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] {o : Manifold.Orientation (𝓡 2) S} {Γ : Type*} {C : Type*} [Group Γ]
  [CircularOrder C] [MulAction Γ C] {E : Type*} [TopologicalSpace E] [MulAction Γ E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E} {ι : Type*}

/-- **The representative of a homeomorphism.**  Let a triangulation `A` of the surface without
boundary edges lie under the lifted triangulation `T`, and its image by the homeomorphism `φ`
under the lifted triangulation `T'`.  Then a fat map of the dual graph of `A` to itself represents
the mapping class of `φ`. -/
theorem exists_represents_of_realisations {n : ℕ} {T T' : FareySet.IdealTriangulation Γ p cusp ι}
    (A : Surface.IdealTriangulation S (Fin n) ι) (hA : ∀ e, ¬ A.IsBoundaryEdge e)
    (φ : homeoGroup o (∅ : Set S)) {π π' : C × C × C → Fin n × Fin 3}
    (hπ : IsCornerMap Γ T.label A.side π) (hL : HasFaceLifts p cusp T.label A π)
    (hπ' : IsCornerMap Γ T'.label A.side π')
    (hL' : HasFaceLifts p cusp T'.label (A.congr φ.1) π') :
    ∃ g : FatMap (ofTriangulation A hA) (ofTriangulation A hA),
      Represents g (QuotientGroup.mk φ) := by
  let R : Realisation T := ⟨n, A, π, hπ, hL, hA⟩
  let R' : Realisation T' := ⟨n, A.congr φ.1, π', hπ', hL', hA⟩
  obtain ⟨g, hg⟩ := R'.transfers R
  obtain ⟨F, hF⟩ := g.toWalkMap.exists_isSpaceMap
  refine ⟨g, Represents.of_homotopic (g := g) ofTriangulation_marked
    (triangulationHomeomorph A hA) φ hF ?_⟩
  exact (hg F hF).symm

end FatGraph

end Surface

end
