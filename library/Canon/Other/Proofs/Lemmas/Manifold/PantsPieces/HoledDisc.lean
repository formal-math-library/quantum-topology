import Canon.Other.Proofs.Lemmas.Manifold.PantsPieces.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected

/-!
# Round discs with round holes in the plane

The open disc of radius three without closed round discs in it, and its closed counterpart, are
the standard domains of the charts of regions off a pants decomposition.

## Main definitions

* `Canon.holedDisc q R`: the disc of radius three without the open discs of radius `R` about `q`;
* `Canon.openHoledDisc q R`: the open disc without the closed ones.

## Main results

* `Canon.isPreconnected_diff_closedBalls`: separated round discs do not separate a domain.
-/

noncomputable section

open Set Function Filter Topology Metric TopologicalSpace

namespace Canon

variable {ι : Type*}

/-- The closed disc of radius three without the open discs of radius `R` about the centres. -/
def holedDisc (q : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  closedBall 0 3 \ ⋃ i, ball (q i) R

/-- The open disc of radius three without the closed discs of radius `R` about the centres. -/
def openHoledDisc (q : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ball 0 3 \ ⋃ i, closedBall (q i) R

/-- The open holed disc is open. -/
lemma isOpen_openHoledDisc [Finite ι] (q : ι → EuclideanSpace ℝ (Fin 2)) (R : ℝ) :
    IsOpen (openHoledDisc q R) :=
  isOpen_ball.sdiff (isClosed_iUnion_of_finite fun _ => isClosed_closedBall)

/-- A closed round disc inside a larger one in a connected open set of the plane does not separate
it. -/
lemma isPreconnected_diff_closedBall {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    (hUc : IsPreconnected U) {q : EuclideanSpace ℝ (Fin 2)} {R r : ℝ} (hR : 0 < R) (hRr : R < r)
    (hq : ball q r ⊆ U) : IsPreconnected (U \ closedBall q R) := by
  have hr : 0 < r := hR.trans hRr
  obtain ⟨ρ, hρ, hρb, -⟩ := exists_image_univBall hR hRr
  set u := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) r
  let M : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨U, hU⟩
  have hus : u.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hmem : ∀ v, q + u v ∈ M := fun v => hq (by
    have := u.map_source (hus ▸ mem_univ v)
    rw [OpenPartialHomeomorph.univBall_target _ hr, mem_ball_zero_iff] at this
    rwa [mem_ball_iff_norm, add_sub_cancel_left])
  have hcomp : IsOpenEmbedding fun v => q + u v :=
    (Homeomorph.addLeft q).isOpenEmbedding.comp (u.isOpenEmbedding hus)
  let c : EuclideanSpace ℝ (Fin 2) → M := fun v => ⟨q + u v, hmem v⟩
  have hc : IsOpenEmbedding c :=
    IsOpenEmbedding.of_comp _ hU.isOpenEmbedding_subtypeVal (show IsOpenEmbedding (Subtype.val ∘ c)
      from hcomp)
  have : PreconnectedSpace M := Subtype.preconnectedSpace hUc
  have h := (isPreconnected_compl_image_closedBall hc hρ.le).image _
    continuous_subtype_val.continuousOn
  have heq : Subtype.val '' (c '' closedBall 0 ρ)ᶜ = U \ closedBall q R := by
    rw [compl_eq_univ_sdiff, image_sdiff Subtype.val_injective, image_univ, Subtype.range_coe,
      image_image]
    refine congrArg _ ?_
    rw [show (fun v => (c v : EuclideanSpace ℝ (Fin 2))) = (q + ·) ∘ u from rfl, image_comp, hρb,
      image_add_left, preimage_add_closedBall]
    simp
  rwa [heq] at h

/-- Round discs with disjoint larger ones, each of which lies in a connected open set of the plane
or outside it, do not separate it. -/
theorem isPreconnected_diff_closedBalls [Finite ι] {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) (hUc : IsPreconnected U) {q : ι → EuclideanSpace ℝ (Fin 2)} {R r : ℝ}
    (hR : 0 < R) (hRr : R < r)
    (hq : ∀ i, ball (q i) r ⊆ U ∨ Disjoint (closedBall (q i) R) U)
    (hqd : Pairwise (Disjoint on fun i => ball (q i) r)) :
    IsPreconnected (U \ ⋃ i, closedBall (q i) R) := by
  classical
  have := Fintype.ofFinite ι
  suffices key : ∀ s : Finset ι, IsPreconnected (U \ ⋃ i ∈ s, closedBall (q i) R) by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using hUc
  | @insert j s hj ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    rcases hq j with hjU | hjU
    · refine isPreconnected_diff_closedBall (hU.sdiff (s.finite_toSet.isClosed_biUnion fun i _ =>
        isClosed_closedBall)) ih hR hRr fun v hv => ⟨hjU hv, fun h => ?_⟩
      obtain ⟨i, hi, hvi⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hqd fun h' : i = j => hj (h' ▸ hi))
        (closedBall_subset_ball hRr hvi) hv
    · rwa [(hjU.mono_right sdiff_subset).symm.sdiff_eq_left]

end Canon

end
