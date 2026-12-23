/-
The arcs that cut a surface into triangles form an ideal triangulation, with one matrix.
-/
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.FareySet.OfSurface
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationLift
import Canon.Lemmas.Surface.IdealRealization.VertexLimit
import Canon.Lemmas.Surface.PuncturedFiniteType

/-!
# Realised arcs form an ideal triangulation

Arcs that cut a connected compact surface with marked points into ideal triangles are distinct,
pairwise compatible and maximal, and their signed adjacency matrix does not depend on the choice
of the triangles.
-/

open Filter Topology TopologicalSpace Set Surface
open scoped Manifold

namespace MarkedSurface

universe u

/-- A connected surface stays connected and non-empty without finitely many points. -/
theorem connectedSpace_notMem {K : Type u} [TopologicalSpace K] [T2Space K] [ConnectedSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] (M : Finset K) :
    ConnectedSpace {x : K // x ∉ M} := by
  suffices h : IsConnected {x : K | x ∉ M} from isConnected_iff_connectedSpace.1 h
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx⟩ := (dense_compl_of_finite M.finite_toSet).nonempty
    exact ⟨x, hx⟩
  · have key : ∀ P : Set K, P.Finite → IsPreconnected Pᶜ := fun P hP => by
      induction P, hP using Set.Finite.induction_on with
      | empty => rw [compl_empty]; exact isPreconnected_univ
      | @insert p P hp hP ih =>
        obtain ⟨D, hD, hpD, hDP, hD'⟩ :=
          exists_isOpen_diff_singleton_isPreconnected p (hP.isClosed.isOpen_compl.mem_nhds hp)
        have h := ih.diff_singleton_of_isOpen hD hDP hpD hD'
        have e : (insert p P)ᶜ = Pᶜ \ {p} := by
          ext x
          simp only [mem_compl_iff, mem_insert_iff, not_or, Set.mem_sdiff, mem_singleton_iff]
          tauto
        rw [e]
        exact h
    exact key _ M.finite_toSet

section

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {T : FareySet.IdealTriangulation G p cusp ι}
  {κ : Type*} [DecidableEq κ] {A : κ → Arc (𝓡∂ 2) M}

/-- An ideal triangulation has exactly one signed adjacency matrix. -/
theorem IsPositiveLift.existsUnique_isSignedAdjacencyMatrix (hT : IsPositiveLift o T)
    (hinj : Function.Injective A) (hA : IsIdealTriangulation (range A)) :
    ∃! B, IsSignedAdjacencyMatrix o A B := by
  classical
  obtain ⟨R⟩ := hT.exists_realisation hinj hA
  refine ⟨R.matrix, ⟨R, rfl⟩, fun B hB => ?_⟩
  exact FareySet.IdealTriangulation.isArcMatrix_unique
    ((hT.isSignedAdjacencyMatrix_iff hinj hA B).1 hB) (hT.isArcMatrix_realisation hinj hA R)

end

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {κ : Type*} [DecidableEq κ]
  {A : κ → Arc (𝓡∂ 2) M}

omit [DecidableEq κ] in
/-- The triangles of a realisation lift to a triangulation on a Farey set whose arcs are the
orbits of the realised arcs, which are distinct. -/
theorem Realisation.exists_isPositiveLift (R : Realisation o A) :
    ∃ (G C : Type) (_ : Group G) (_ : CircularOrder C) (_ : MulAction G C) (E : Type)
      (_ : TopologicalSpace E) (_ : MulAction G E) (_ : SimplyConnectedSpace E)
      (p : E → {x : S // x ∉ (↑M : Set S)}) (cusp : C → Filter E)
      (T : FareySet.IdealTriangulation G p cusp (κ ⊕ Fin R.segmentCount)),
      IsPositiveLift o T ∧ Function.Injective A ∧ IsIdealTriangulation (range A) := by
  let T₀ : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin R.faceCount)
      (κ ⊕ Fin R.segmentCount) := R.triangulation
  have : ConnectedSpace {x : S // x ∉ (↑M : Set S)} := connectedSpace_notMem M
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, π, hπ, hL⟩ :=
    FareySet.IdealTriangulation.exists_lift_of_surface T₀
  have := T.isFareyAction
  have hlift : IsPositiveLift o T := ⟨R.faceCount, T₀, π, hπ, hL, R.positive⟩
  have hin : ∀ i, T.IsInnerEdge (Sum.inl i) := fun i => by
    by_contra hi
    simpa using
      (R.isBoundaryEdge_iff (Sum.inl i)).1 ((isBoundaryEdge_iff_not_isInnerEdge T hπ _).2 hi)
  choose s hs using fun i => T.exists_label_eq (Sum.inl i)
  have horb : ∀ i, ∃ hi hsim,
      arcOrbit T (A i) = FareySet.ArcOrbit.mk (s i) hi hsim := fun i =>
    arcOrbit_eq_mk T (R.isRepresentative i) (hasCuspPair_closure_edgeSet T hπ hL (hin i) (hs i))
  have hinj : Function.Injective A := fun i j hij => by
    obtain ⟨_, _, h₁⟩ := horb i
    obtain ⟨_, _, h₂⟩ := horb j
    rw [hij, h₂] at h₁
    obtain ⟨g, hg⟩ := FareySet.ArcOrbit.mk_eq_mk_iff.mp h₁
    have h := hs i
    rw [← hg, T.label_smul, hs j] at h
    exact (Sum.inl_injective (Option.some_injective _ h)).symm
  have harcs : arcOrbit T '' range A = T.arcs := by
    refine Subset.antisymm ?_ fun a ha => ?_
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      obtain ⟨_, _, h⟩ := horb i
      rw [h, T.mk_mem_arcs_iff]
      exact T.isEdge_of_label_eq_some (hs i)
    · obtain ⟨t, hi, hsim, rfl⟩ := a.exists_mk
      obtain ⟨e, he⟩ := T.isEdge_iff_exists.1 (T.mk_mem_arcs_iff.1 ha)
      rcases e with i | r
      · refine ⟨A i, mem_range_self i, ?_⟩
        obtain ⟨_, _, h⟩ := horb i
        rw [h]
        exact FareySet.ArcOrbit.mk_eq_mk_iff.2 (T.exists_smul_eq _ _ _ (hs i) he)
      · exact absurd ((T.isInnerPair_iff he).1 hi)
          ((isBoundaryEdge_iff_not_isInnerEdge T hπ _).1 ((R.isBoundaryEdge_iff _).2 rfl))
  refine ⟨G, C, inferInstance, inferInstance, inferInstance, E, inferInstance, inferInstance,
    inferInstance, p, cusp, T, hlift, hinj, ?_⟩
  rw [isIdealTriangulation_iff_image_arcOrbit T, harcs]
  exact T.maximal_arcs

omit [DecidableEq κ] in
/-- Arcs that cut the surface into triangles form an ideal triangulation, each arc once. -/
theorem Realisation.isIdealTriangulation (R : Realisation o A) :
    Function.Injective A ∧ IsIdealTriangulation (range A) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, h⟩ := R.exists_isPositiveLift
  exact h

/-- Labelled arcs have at most one signed adjacency matrix. -/
theorem IsSignedAdjacencyMatrix.unique {B B' : Matrix κ κ ℤ}
    (h : IsSignedAdjacencyMatrix o A B) (h' : IsSignedAdjacencyMatrix o A B') : B = B' := by
  obtain ⟨R, hR⟩ := id h
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, T, hlift, hinj, hA⟩ := R.exists_isPositiveLift
  exact (hlift.existsUnique_isSignedAdjacencyMatrix hinj hA).unique h h'

end MarkedSurface
