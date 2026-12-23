import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FurtherTheory.SurfaceGenusUnique
import Canon.Lemmas.Surface.TypeEuler

/-!
# The genus of a surface with boundary by its Euler characteristic

Every compact connected oriented surface `S` with boundary has a genus `g`. If it has `k` boundary
circles, then `χ(S) + k = 2 - 2 g`.

## Main results

* `Surface.exists_hasGenus`: every compact connected oriented surface has a genus.
* `Surface.eulerCharacteristic_add_card_boundary`: the genus by the Euler characteristic.
-/

open Set Metric Topology Manifold AlgebraicTopology
open Canon.Skein (Disc ClosedSurface BorderedSurface)
open StableMappingClass.Moduli.PolygonModel (isOfType_closedSurface)
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- A compact surface of type `(g, n, 0)` has the genus `g`. -/
theorem IsOfType.hasGenus {S : Type*} [TopologicalSpace S] {g n : ℕ} (h : IsOfType S g n 0) :
    HasGenus S g := by
  obtain ⟨D, P, hD, hdisj, -, hP, ⟨e⟩⟩ := h
  obtain rfl := Finset.card_eq_zero.1 hP
  obtain ⟨-, ⟨φ⟩⟩ := (isOfType_closedSurface g).homeomorph_standard_of_isPlanarAt
    (isOfType_closedSurface g).isPlanarAt_of_closed
  let q := Complex.orthonormalBasisOneI.repr
  have hq (z : ℂ) : ‖q z‖ = ‖z‖ := q.norm_map z
  refine ⟨⟨g, n, fun j z => φ.symm (D j (q z)), fun j => φ.symm.isEmbedding.comp
    ((hD j).isEmbedding.comp (q.toHomeomorph.isEmbedding.comp IsEmbedding.subtypeVal)), ?_⟩, rfl,
    ⟨e.trans (φ.symm.subtype fun x => ?_)⟩⟩
  · refine fun i j hij => disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hdisj hij)
      ⟨q z, mem_closedBall_zero_iff.2 ((hq z).trans_le (mem_closedBall_zero_iff.1 z.2)), rfl⟩
      ⟨q w, mem_closedBall_zero_iff.2 ((hq w).trans_le (mem_closedBall_zero_iff.1 w.2)),
        φ.symm.injective hw⟩
  · simp only [Finset.coe_empty, union_empty, mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun i => ⟨fun hx z hz hzx => hx ⟨q z, ?_, φ.symm.injective hzx⟩, ?_⟩
    · exact mem_ball_zero_iff.2 ((hq z).trans_lt hz)
    · rintro hx ⟨w, hw, rfl⟩
      have hw' : ‖q.symm w‖ < 1 := (q.symm.norm_map w).trans_lt (mem_ball_zero_iff.1 hw)
      exact hx ⟨q.symm w, mem_closedBall_zero_iff.2 hw'.le⟩ hw'
        (congrArg (φ.symm ∘ D i) (q.apply_symm_apply w))

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- **Every compact connected oriented surface has a genus.** -/
theorem exists_hasGenus (o : Manifold.Orientation (𝓡∂ 2) S) : ∃ g, HasGenus S g :=
  (FarFloer.Contact.exists_isOfType_of_orientation o).imp fun _ h => h.hasGenus

/-- **The genus by the Euler characteristic.** The genus of a compact connected oriented surface `S`
with `k` boundary circles is the number `g` with `χ(S) + k = 2 - 2 g`. -/
theorem eulerCharacteristic_add_card_boundary (o : Manifold.Orientation (𝓡∂ 2) S) :
    eulerCharacteristic S + Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) =
      2 - 2 * genus S := by
  obtain ⟨g, hg⟩ := FarFloer.Contact.exists_isOfType_of_orientation o
  rw [FurtherTheory.SurfaceGenus.genus_eq hg.hasGenus, hg.eulerCharacteristic_eq_of_compact.2]
  ring

end Surface
