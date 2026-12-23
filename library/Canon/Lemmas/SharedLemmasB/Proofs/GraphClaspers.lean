import Canon.Bridge.Proofs.Clasper.Incidence
import Canon.Bridge.Proofs.Clasper.Model.Forth

/-!
# Admissible and allowable graph claspers

Whether a graph clasper is admissible, or allowable, is read off the components of its surface in
`Clasper.GraphClasper`, and off chains of edges between its constituents in `Canon.GraphClasper`.
For claspers with the same kinds of constituents and the same incidences the two agree, and the
clasper that an atlas of star charts gives is one of this kind.

## Main results

* `SharedLemmasB.isAllowable_iff_other`: claspers with the same kinds and incidences are allowable
  together.
* `SharedLemmasB.isAllowable_toOtherClasper_iff`, `SharedLemmasB.isAdmissible_toOtherClasper_iff`: the
  clasper given by an atlas is allowable, or admissible, exactly when the clasper with this atlas
  is.
-/

open Clasper
open scoped Manifold ContDiff

namespace SharedLemmasB

section Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [T2Space M] {o : Manifold.Orientation I M} {γ : Set M}
  (G : GraphClasper o γ)
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}

/-- Every component of the surface contains a node exactly when a node can be reached from every
constituent. -/
theorem forall_exists_node_subset_iff_reachable
    (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) :
    (∀ x ∈ G.carrier, ∃ i, G.node i ⊆ connectedComponentIn G.carrier x) ↔
      ∀ c, ∃ i, (incidenceGraph ends).Reachable c (Sum.inr (Sum.inr i)) := by
  refine ⟨fun hG c => ?_, fun hG y hy => ?_⟩
  · have hp : ((0 : ℝ), (1 : ℂ)) ∈ stdStar c := Or.inl (zero_one_mem_stdPiece c)
    obtain ⟨i, hi⟩ := hG (χ c (0, 1))
      (h.iUnion_image_stdStar.subset (Set.mem_iUnion.2 ⟨c, Set.mem_image_of_mem _ hp⟩))
    exact ⟨i, (h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inr i)) hp).1 hi⟩
  · rw [GraphClasper.carrier, ← h.iUnion_image_stdStar] at hy
    obtain ⟨c, p, hp, rfl⟩ := Set.mem_iUnion.1 hy
    obtain ⟨i, hi⟩ := hG c
    exact ⟨i, (h.constituent_subset_connectedComponentIn_iff c (Sum.inr (Sum.inr i)) hp).2 hi⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]
  {o' : Canon.ManifoldOrientation J N} (P : Canon.GraphClasper o')
  {e : Fin P.numConstituents ≃ Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes}

/-- Claspers of the two parts of the library with the same kinds of constituents and the same incidences are
allowable together. -/
theorem isAllowable_iff_other (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ)
    (hk : ∀ v, P.kind v = kindOf (e v))
    (hadj : ∀ v w, v ≠ w → (P.Adjacent v w ↔
      ∃ x y, endConstituent x = e v ∧ endConstituent y = e w ∧ (ends x).1 = (ends y).1)) :
    G.IsAllowable ↔ P.IsAllowable := by
  refine and_congr ⟨fun h0 v hv => ?_, fun hP => ?_⟩
    ((forall_exists_node_subset_iff_reachable G h).trans ⟨fun hG v => ?_, fun hP c => ?_⟩)
  · rw [hk] at hv
    rcases hev : e v with l | d | i <;> rw [hev] at hv
    · cases hv
    · exact (h0 ▸ d).elim0
    · cases hv
  · by_contra h0
    let d : Fin G.numDiskLeaves := ⟨0, Nat.pos_of_ne_zero h0⟩
    refine hP (e.symm (Sum.inr (Sum.inl d))) ?_
    rw [hk, e.apply_symm_apply]
    rfl
  · obtain ⟨i, hi⟩ := hG (e v)
    refine ⟨e.symm (Sum.inr (Sum.inr i)), (G.inSameComponent_iff_reachable P hadj _ _).2 ?_, ?_⟩
    · rwa [e.apply_symm_apply]
    · rw [hk, e.apply_symm_apply]
      rfl
  · obtain ⟨w, hw, hwk⟩ := hP (e.symm c)
    have hr := (G.inSameComponent_iff_reachable P hadj _ _).1 hw
    rw [e.apply_symm_apply] at hr
    rw [hk] at hwk
    rcases hew : e w with l | d | i <;> rw [hew] at hwk hr
    · cases hwk
    · cases hwk
    · exact ⟨i, hr⟩

end Compare

section Atlas

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {γ : Set M} {G : GraphClasper o γ}
  {ends : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes × Fin 3 ≃
    Fin G.numEdges × Bool}
  {twist : Fin G.numEdges → Bool}
  {χ : Fin G.numLeaves ⊕ Fin G.numDiskLeaves ⊕ Fin G.numNodes → ℝ × ℂ → M}
  (h : IsAtlas o γ G.leaf G.diskLeaf G.node G.edge ends twist χ) (S : ForthModel)

/-- The clasper that an atlas gives is allowable exactly when the clasper with this atlas is. -/
theorem isAllowable_toOtherClasper_iff : (h.toOtherClasper S).IsAllowable ↔ G.IsAllowable :=
  (isAllowable_iff_other G (h.toOtherClasper S) (e := constituentEquiv _ _ _) h (fun _ => rfl)
    fun v w _ => h.adjacent_toOtherClasper_iff S v w).symm

/-- The clasper that an atlas gives is admissible exactly when the clasper with this atlas is. -/
theorem isAdmissible_toOtherClasper_iff : (h.toOtherClasper S).IsAdmissible ↔ G.IsAdmissible := by
  refine (G.isAdmissible_iff_other (h.toOtherClasper S) (e := constituentEquiv _ _ _) h
    (fun v => ?_) fun v w _ => h.adjacent_toOtherClasper_iff S v w).symm
  change kindOf (constituentEquiv _ _ _ v) = _ ↔ _
  rcases constituentEquiv _ _ _ v with l | d | i <;> simp [kindOf]

end Atlas

end SharedLemmasB
