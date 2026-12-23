/-
Sphere and disc components of listed surfaces, from a list.
-/
import Canon.Lemmas.NormalSurfaces.Haken.ListComponents
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.ExactPieces
import Canon.Other.Proofs.Lemmas.Manifold.ClosedBall

/-!
# Sphere and disc components of listed surfaces

A component of a listed surface is exact with a free edge exactly when it is a disc, and exact
without one exactly when it is a sphere.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.hasNoExactPiece`, with `computable_hasNoExactPiece`;
* `NormalSurfaces.Haken.Hierarchy.hasNoExactPiece_disc_iff`,
  `NormalSurfaces.Haken.Hierarchy.hasNoExactPiece_sphere_iff`.
-/

open Set Topology Metric Manifold3

namespace NormalSurfaces.Haken.Hierarchy

/-- No component of listed triangles is exact with a free edge as given. -/
def hasNoExactPiece (e : ℕ × List (List ℕ)) (free : Bool) : Bool :=
  (componentsList e).all fun f => !(isExactPiece f && (hasFreeEdge f == free))

/-- The test of the components is computable. -/
theorem computable_hasNoExactPiece : Computable₂ hasNoExactPiece :=
  (Conjugacy.computable_all (computable_componentsList.comp Computable.fst)
    ((Primrec.not.comp (Primrec.and.comp (primrec_isExactPiece.comp Primrec.snd)
      (Primrec.beq.comp (primrec_hasFreeEdge.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))).to_comp).to₂).to₂

variable {e : ℕ × List (List ℕ)}

/-- An exact connected surface has a free edge exactly when it is a disc. -/
theorem exact_and_free_iff (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e))
    [ConnectedSpace (tetrahedraSpace e)] :
    (isExactPiece e = true ∧ hasFreeEdge e = true ↔
        Nonempty (tetrahedraSpace e ≃ₜ closedBall (0 : ℂ) 1)) ∧
      (isExactPiece e = true ∧ hasFreeEdge e = false ↔
        Nonempty (tetrahedraSpace e ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) := by
  have hball : Nonempty (tetrahedraSpace e ≃ₜ closedBall (0 : ℂ) 1) →
      isExactPiece e = true ∧ hasFreeEdge e = true := by
    rintro ⟨g⟩
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have : SimplyConnectedSpace (tetrahedraSpace e) :=
      g.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
    refine ⟨isExactPiece_of_simplyConnected he hM, (hasFreeEdge_iff hM).2 ?_⟩
    let c : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
    rw [← Canon.image_manifoldBoundary (g.trans c).symm]
    refine Nonempty.image _ ⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩
    exact Canon.mem_manifoldBoundary_closedBall_iff.2 (by simp)
  have hsph : Nonempty (tetrahedraSpace e ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      isExactPiece e = true ∧ hasFreeEdge e = false := by
    rintro ⟨g⟩
    have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Canon.simplyConnectedSpace_sphere (by simp)
    have : SimplyConnectedSpace (tetrahedraSpace e) :=
      g.toHomotopyEquiv.simplyConnectedSpace_iff.2 inferInstance
    refine ⟨isExactPiece_of_simplyConnected he hM, Bool.eq_false_iff.2 fun h => ?_⟩
    have hne := (hasFreeEdge_iff hM).1 h
    rw [← Canon.image_manifoldBoundary g.symm, Canon.manifoldBoundary_eq_empty_iff.2
      Canon.isClosedTopologicalManifold_sphere.interior_eq_univ, image_empty] at hne
    exact not_nonempty_empty hne
  refine ⟨⟨fun h => ?_, hball⟩, fun h => ?_, hsph⟩ <;>
    rcases nonempty_homeomorph_of_isExactPiece he hM h.1 with hs | hb
  · simp [(hsph hs).2] at h
  · exact hb
  · exact hs
  · simp [(hball hb).2] at h

/-- The test fails exactly at a component of the tested kind. -/
theorem hasNoExactPiece_iff (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e)) {free : Bool}
    {T : Type} [TopologicalSpace T]
    (hT : ∀ f : ℕ × List (List ℕ), (∀ l ∈ f.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ f.1) →
      Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace f) →
      ConnectedSpace (tetrahedraSpace f) →
      (isExactPiece f = true ∧ hasFreeEdge f = free ↔ Nonempty (tetrahedraSpace f ≃ₜ T))) :
    hasNoExactPiece e free = true ↔
      ∀ x : tetrahedraSpace e, IsEmpty (connectedComponent x ≃ₜ T) := by
  have := hM.locallyPathConnectedSpace
  have hd : ∀ m ∈ e.2, m ≠ [] ∧ ∀ v ∈ m, v ≤ e.1 := fun m hm =>
    ⟨fun h => by simpa [h] using (he m hm).1, (he m hm).2.2⟩
  have key : ∀ l ∈ e.2, ∀ x : tetrahedraSpace e,
      (x : Fin (e.1 + 1) → ℝ) ∈ tetrahedraSpace (componentList e l) →
      (isExactPiece (componentList e l) = true ∧ hasFreeEdge (componentList e l) = free ↔
        Nonempty (connectedComponent x ≃ₜ T)) := fun l hl x hx => by
    let g : connectedComponent x ≃ₜ tetrahedraSpace (componentList e l) :=
      (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
        ((connectedComponentIn_eq_image x.2).symm.trans (connectedComponentIn_eq hd hl hx)))
    have : ConnectedSpace (connectedComponent x) :=
      Subtype.connectedSpace isConnected_connectedComponent
    rw [hT (componentList e l) (fun m hm => he m (mem_of_mem_componentList hl hm))
      ((hM.of_isOpenEmbedding isOpen_connectedComponent.isOpenEmbedding_subtypeVal).of_homeomorph g)
      (g.surjective.connectedSpace g.continuous)]
    exact ⟨fun ⟨h⟩ => ⟨g.trans h⟩, fun ⟨h⟩ => ⟨g.symm.trans h⟩⟩
  rw [hasNoExactPiece, List.all_eq_true]
  simp only [componentsList, List.forall_mem_map, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h x
    obtain ⟨l, hl, -, hx⟩ := exists_mem_componentsList x.2
    exact not_nonempty_iff.1 fun hne => h l hl ((key l hl x hx).2 hne)
  · intro h l hl hpos
    obtain ⟨z, hz⟩ := (isConnected_componentList hd hl).1
    let x : tetrahedraSpace e := ⟨z, tetrahedraSpace_componentList_subset hl hz⟩
    exact not_isEmpty_iff.2 ((key l hl x hz).1 hpos) (h x)

/-- **No disc components**, from the list. -/
theorem hasNoExactPiece_disc_iff (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e)) :
    hasNoExactPiece e true = true ↔
      ∀ x : tetrahedraSpace e, IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) :=
  hasNoExactPiece_iff he hM fun _ hf hfM _ => (exact_and_free_iff hf hfM).1

/-- **No sphere components**, from the list. -/
theorem hasNoExactPiece_sphere_iff (he : ∀ l ∈ e.2, l.length = 3 ∧ l.Nodup ∧ ∀ v ∈ l, v ≤ e.1)
    (hM : Canon.IsTopologicalManifoldWithBoundary 2 (tetrahedraSpace e)) :
    hasNoExactPiece e false = true ↔ ∀ x : tetrahedraSpace e,
      IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  hasNoExactPiece_iff he hM fun _ hf hfM _ => (exact_and_free_iff hf hfM).2

end NormalSurfaces.Haken.Hierarchy
