/-
Lemmas only: the track of a family of branes projects to the Lagrangian.
-/
import Canon.Geometry.SkeinCount.Brane

/-!
# The projection of a track

The Lagrangians of a family of branes at all times form the product of the line and one of them.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}

/-- The track is the product of the line and the Lagrangian. -/
theorem exists_trackProj (B : BraneFamily σ IM M) :
    ∃ p : C(track B.map, M), ∀ (s : ℝ) (m : M) (h : (B.map s m, s) ∈ track B.map),
      p ⟨(B.map s m, s), h⟩ = m := by
  let f : ℝ × M → X × ℝ := fun q => (B.map q.1 q.2, q.1)
  have hf : IsEmbedding f :=
    (Homeomorph.prodComm ℝ X).isEmbedding.comp B.isClosedEmbedding_map.isEmbedding
  have hr : track B.map = range f := by
    ext ⟨x, s⟩
    exact ⟨fun ⟨m, hm⟩ => ⟨(s, m), Prod.ext hm rfl⟩,
      fun ⟨⟨s', m⟩, h⟩ => ⟨m, by rw [← congrArg Prod.snd h]; exact congrArg Prod.fst h⟩⟩
  let e := hf.toHomeomorph
  let c : C(track B.map, range f) :=
    ⟨fun x => ⟨x.1, hr ▸ x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine ⟨⟨fun x => (e.symm (c x)).2, continuous_snd.comp (e.symm.continuous.comp c.continuous)⟩,
    fun s m h => ?_⟩
  have : c ⟨(B.map s m, s), h⟩ = e (s, m) := Subtype.ext rfl
  simp [this]

end SkeinsOnBranes
