/-
A finite geometric simplicial complex triangulates its space.
-/
import Canon.Lemmas.Triangulation.GeometricComplex
import Canon.Lemmas.Triangulation.SimplicialComplexLink
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The triangulation by a finite geometric complex

## Main results

* `TriangulationB.exists_of_space_monotone`, `TriangulationB.exists_of_space`: a finite geometric
  complex as a triangulation, with the barycentric coordinates of every point.
-/

open Set Function Geometry

namespace TriangulationB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {X : Type*}
  [TopologicalSpace X] (L : SimplicialComplex ℝ E)

/-- A finite geometric complex with a homeomorphism from its space onto `X` is a triangulation of
`X` on its vertices, in which each point has its barycentric coordinates. The vertices can be
numbered so that a given function increases. -/
theorem exists_of_space_monotone (hL : L.faces.Finite) (e : L.space ≃ₜ X) (r : E → ℕ) :
    ∃ (A : TriangulationB X) (p : Fin A.numVertices → E), Injective p ∧ Monotone (r ∘ p) ∧
      Finset.image p '' A.faces = L.faces ∧
      ∀ y, (e.symm (A.toHomeomorph y) : E) =
        ∑ i, (y : Fin A.numVertices → ℝ) i • p i := by
  classical
  let V : Finset E := hL.toFinset.biUnion id
  let q : Fin V.card ≃ V :=
    (Tuple.sort fun i => r (V.equivFin.symm i)).trans V.equivFin.symm
  let p : Fin V.card ↪ E := q.toEmbedding.trans (Embedding.subtype _)
  have hp : ∀ t ∈ L.faces, ∃ s : Finset (Fin V.card), s.image p = t := fun t ht =>
    ⟨Finset.univ.filter fun i => p i ∈ t, Finset.ext fun x => by
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, fun hx => ?_⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · have hxV : x ∈ V := Finset.mem_biUnion.2 ⟨t, hL.mem_toFinset.2 ht, hx⟩
        exact ⟨q.symm ⟨x, hxV⟩, by simpa [p] using hx, by simp [p]⟩⟩
  let K : AbstractSimplicialComplex (Fin V.card) :=
    { faces := {s | s.image p ∈ L.faces}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨Finset.image_nonempty.1 (L.nonempty_of_mem_faces hs), fun t hts ht =>
          L.down_closed hs (Finset.image_subset_image hts) (ht.image _)⟩
      singleton_mem := fun i => by
        obtain ⟨t, ht, hit⟩ := Finset.mem_biUnion.1 (q i).2
        exact L.down_closed (hL.mem_toFinset.1 ht)
          (by simpa [p] using hit) (Finset.image_nonempty.2 (Finset.singleton_nonempty i)) }
  let Φ : (Fin V.card → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ p
  have hface : ∀ s : Finset (Fin V.card),
      Φ '' AbstractSimplicialComplex.closedFace s =
        convexHull ℝ ((s.image p : Finset E) : Set E) := fun s => by
    rw [Finset.coe_image]
    exact linearCombination_image_closedFace p s
  have hinj : InjOn Φ K.stdRealization := by
    intro x hx y hy hxy
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hind : ∀ u ∈ K.faces, AffineIndependent ℝ fun i : u => p i := fun u hu =>
      (L.indep hu).comp_embedding ⟨fun i : u => (⟨p i, Finset.mem_image_of_mem p i.2⟩ :
        ↥(u.image p)), fun a b hab => Subtype.ext
          (p.injective (congrArg (fun z : ↥(u.image p) => (z : E)) hab))⟩
    have hz := L.inter_subset_convexHull hs ht
      ⟨hface s ▸ mem_image_of_mem _ hxs, hxy.symm ▸ hface t ▸ mem_image_of_mem _ hyt⟩
    rw [← Finset.coe_inter, ← Finset.image_inter _ _ p.injective, ← hface] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hxw : x = w := injOn_linearCombination_closedFace _ s (hind s hs) hxs
      (AbstractSimplicialComplex.closedFace_mono Finset.inter_subset_left hw) hwz.symm
    have hyw : y = w := injOn_linearCombination_closedFace _ t (hind t ht) hyt
      (AbstractSimplicialComplex.closedFace_mono Finset.inter_subset_right hw)
      (hxy ▸ hwz.symm)
    rw [hxw, hyw]
  have himg : Φ '' K.stdRealization = L.space := by
    rw [AbstractSimplicialComplex.stdRealization, image_iUnion₂]
    ext z
    simp only [hface, SimplicialComplex.mem_space_iff, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨s, hs, hz⟩
      exact ⟨_, hs, hz⟩
    · rintro ⟨t, ht, hz⟩
      obtain ⟨s, rfl⟩ := hp t ht
      exact ⟨s, ht, hz⟩
  have : CompactSpace K.stdRealization :=
    isCompact_iff_compactSpace.1 (AbstractSimplicialComplex.isCompact_realization _)
  let h : K.stdRealization ≃ₜ L.space :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun y : K.stdRealization =>
          (⟨Φ y, himg ▸ mem_image_of_mem Φ y.2⟩ : L.space))
        ⟨fun a b hab => Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab)), fun z => by
          obtain ⟨y, hy, hyz⟩ := (himg.symm ▸ z.2 : (z : E) ∈ Φ '' K.stdRealization)
          exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩⟩)
      ((Φ.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _)
  refine ⟨ofHomeomorph K (h.trans e), p, p.injective,
    Tuple.monotone_sort fun i => r (V.equivFin.symm i), ?_, fun y => ?_⟩
  · ext t
    refine ⟨?_, fun ht => ?_⟩
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · obtain ⟨s, rfl⟩ := hp t ht
      exact ⟨s, ht, rfl⟩
  · show ((e.symm (e (h y)) : L.space) : E) = _
    rw [Homeomorph.symm_apply_apply]
    exact Fintype.linearCombination_apply ℝ p _

/-- A finite geometric complex with a homeomorphism from its space onto `X` is a triangulation of
`X` on its vertices, in which each point has its barycentric coordinates. -/
theorem exists_of_space (hL : L.faces.Finite) (e : L.space ≃ₜ X) :
    ∃ (A : TriangulationB X) (p : Fin A.numVertices → E), Injective p ∧
      Finset.image p '' A.faces = L.faces ∧
      ∀ y, (e.symm (A.toHomeomorph y) : E) =
        ∑ i, (y : Fin A.numVertices → ℝ) i • p i :=
  (exists_of_space_monotone L hL e 0).imp fun _ h => h.imp fun _ h => ⟨h.1, h.2.2⟩

end TriangulationB
