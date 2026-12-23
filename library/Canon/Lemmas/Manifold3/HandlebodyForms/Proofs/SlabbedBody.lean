/-
Orientable bodies which slabs cut into a ball.
-/
import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBody
import Canon.Lemmas.Links2.Proofs.Manifold.OrientableUniverse

/-!
# Orientable bodies which slabs cut into a ball

A compact orientable three-manifold with `g` disjoint slabs whose complement is a ball is the
handlebody of genus `g`.  Neither the genus of its boundary nor an embedding in space is asked for:
the boundary is orientable, since it has a collar.

## Main results

* `Manifold3.isOrientableManifold_boundary`: the boundary is orientable.
* `Manifold3.exists_homeomorph_handlebody_of_slabs`: the handlebody.
-/

noncomputable section

open Set Metric Function Topology

namespace Manifold3

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The boundary of a compact orientable three-manifold is an orientable surface. -/
theorem isOrientableManifold_boundary {X : Type} [TopologicalSpace X] [CompactSpace X]
    (hX : Canon.IsOrientableManifold 3 X) :
    Canon.IsOrientableManifold 2 (Canon.manifoldBoundary 3 X) := by
  have := hX.1.t2Space
  have := hX.1.secondCountable
  obtain ⟨S, c, -, hS, hco, -, -, -⟩ := hX.1.exists_collar isCompact_univ
  obtain rfl : S = univ := eq_univ_of_forall fun x => hS x trivial
  have hm := Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
    hX.1.manifoldInterior_boundary_eq_univ
  rcases isEmpty_or_nonempty (Canon.manifoldBoundary 3 X) with _ | _
  · exact ⟨hm, ∅, fun x _ => isEmptyElim x, by simp⟩
  let ρ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let j : ℝ → Ico (0 : ℝ) 1 := fun t =>
    ⟨(1 + (ρ t : ℝ)) / 2, by linarith [(ρ t).2.1], by linarith [(ρ t).2.2]⟩
  have hj : IsOpenEmbedding j := by
    have hr : range j = {s : Ico (0 : ℝ) 1 | 0 < (s : ℝ)} := by
      refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun s hs => ?_
      · show 0 < (1 + (ρ t : ℝ)) / 2
        linarith [(ρ t).2.1]
      · obtain ⟨t, ht⟩ := ρ.surjective ⟨2 * s - 1, by linarith [show 0 < (s : ℝ) from hs],
          by linarith [s.2.2]⟩
        exact ⟨t, Subtype.ext (by simp [j, ht])⟩
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ)
        (by norm_num))).isEmbedding.comp (IsEmbedding.subtypeVal.comp ρ.isEmbedding) :), ?_⟩
    exact hr ▸ isOpen_lt continuous_const continuous_subtype_val
  exact Canon.isOrientableManifold_two_of_prod_real hm (hX.of_isOpenEmbedding
    (hco.comp ((Homeomorph.Set.univ _).symm.isOpenEmbedding.prodMap hj)))

variable {X : Type*} [TopologicalSpace X]

/-- The boundary of a compact orientable three-manifold has a genus when it is connected. -/
theorem exists_isOfType_boundary [CompactSpace X] (hX : Canon.IsOrientableManifold 3 X)
    (hb : IsConnected (Canon.manifoldBoundary 3 X)) :
    ∃ g : ℕ, Surface.IsOfType (Canon.manifoldBoundary 3 X) g 0 0 := by
  have := hX.1.t2Space
  have := hX.1.secondCountable
  have := Published2.Links.Manifold.small_of_secondCountableTopology.{_, 0} X
  let e : X ≃ₜ Shrink.{0} X := Shrink.homeomorph X
  have := e.compactSpace
  have hY := Published2.Links.Manifold.isOrientableManifold_of_homeomorph e hX
  have he : e '' Canon.manifoldBoundary 3 X = Canon.manifoldBoundary 3 (Shrink.{0} X) :=
    Canon.image_manifoldBoundary e
  have hor := isOrientableManifold_boundary hY
  have := hor.1.t2Space
  have := hor.1.secondCountable
  have : CompactSpace (Canon.manifoldBoundary 3 (Shrink.{0} X)) :=
    isCompact_iff_compactSpace.1 Canon.isClosed_manifoldBoundary.isCompact
  have : ConnectedSpace (Canon.manifoldBoundary 3 (Shrink.{0} X)) :=
    isConnected_iff_connectedSpace.1 (he ▸ hb.image e e.continuous.continuousOn)
  obtain ⟨cs, -⟩ :=
    Canon.exists_chartedSpace_isManifold_of_surface hY.1.manifoldInterior_boundary_eq_univ
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_closed hor
  exact ⟨g, hg.of_homeomorph ((Homeomorph.setCongr he.symm).trans (e.image _).symm)⟩

variable [T2Space X] {U F : Set X} {g : ℕ} {e : Fin g → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → X}

/-- **An orientable body which `g` slabs cut into a ball is the handlebody of genus `g`**, its
surface to the frontier. -/
theorem exists_homeomorph_handlebody_of_slabs (h : Canon.SlabsInBody e U F)
    (ho : Canon.IsOrientableManifold 3 U) (ρ : Canon.slabComplement e U ≃ₜ closedBall (0 : E3) 1) :
    ∃ Φ : U ≃ₜ handlebody g, ∀ x : U, (x : X) ∈ F ↔ (Φ x : ℂ × ℝ) ∈ frontier (handlebody g) := by
  have hconn := FloerTheory.BorderedUniqueness.isConnected_sdiff_middleRim h ρ
  set K := Canon.slabComplement e U
  have : PreconnectedSpace (closedBall (0 : E3) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hK : IsPreconnected K := isPreconnected_iff_preconnectedSpace.2
    ⟨by simpa using isPreconnected_univ.image _ ρ.symm.continuous.continuousOn⟩
  have hF : IsConnected F := by
    refine hconn.subset_closure sdiff_subset fun x hx => ?_
    by_cases hm : x ∈ ⋃ i, Canon.middleRim e i
    · obtain ⟨i, w, ⟨hw, hw0⟩, rfl⟩ := mem_iUnion.1 hm
      let γ : ℝ → X := fun t => e i (w.1, projIcc (-1) 1 (by norm_num) t)
      have hγ : Continuous γ := (h.isEmbedding i).continuous.comp (by fun_prop)
      have h0 : γ 0 = e i w := congrArg (e i) (Prod.ext rfl (Subtype.ext
        (by simp [projIcc_of_mem (show (-1 : ℝ) ≤ 1 by norm_num) (x := 0) (by simp), hw0])))
      refine h0 ▸ mem_closure_of_tendsto (b := 𝓝[>] 0)
        ((hγ.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      refine ⟨(h.mem_iff i _).2 hw, fun hm => ?_⟩
      obtain ⟨j, w', ⟨-, hw'⟩, he⟩ := mem_iUnion.1 hm
      rw [(Canon.slab_apply_eq h.isEmbedding h.disjoint he).2,
        projIcc_of_mem _ ⟨by linarith [ht.1], ht.2.le⟩] at hw'
      exact ht.1.ne' hw'
    · exact subset_closure ⟨hx, hm⟩
  let φ : Canon.manifoldBoundary 3 U ≃ₜ F :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr h.boundary_eq)
  have : CompactSpace U := isCompact_iff_compactSpace.1 h.isCompact
  obtain ⟨g', hg'⟩ := exists_isOfType_boundary ho (by
    rw [isConnected_iff_connectedSpace] at hF ⊢
    exact φ.symm.surjective.connectedSpace φ.symm.continuous)
  exact (h.exists_homeomorph_handlebody_of_isOfType (fun z hz =>
    ⟨(Homeomorph.setCongr ((connectedComponentIn_subset _ _).antisymm
      (hK.subset_connectedComponentIn hz Subset.rfl))).trans ρ⟩) hconn (hg'.of_homeomorph φ)).2

end Manifold3
