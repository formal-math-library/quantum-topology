/-
Bodies in space which slabs cut into a ball.
-/
import Canon.Bridge.Proofs.Manifold3.HakenSurface
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CutGenus
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBody

/-!
# Bodies in space which slabs cut into a ball

A collar of its boundary shows that a compact body in three-space has an orientable boundary
surface.  So a body which `g` disjoint slabs cut into one ball is the handlebody of genus `g`: the
genus need not be known beforehand.

## Main results

* `SharedLemmasB.exists_isOfType_frontier`: the frontier has a genus.
* `SharedLemmasB.exists_homeomorph_handlebody_of_slabs`: the handlebody.
-/

noncomputable section

open Set Metric Function Topology

namespace SharedLemmasB

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {U : Set E3}

/-- The boundary of a compact body in space is an orientable surface. -/
theorem isOrientableManifold_boundary (hU : Canon.IsTopologicalManifoldWithBoundary 3 U)
    (hc : IsCompact U) : Canon.IsOrientableManifold 2 (Canon.manifoldBoundary 3 U) := by
  have : CompactSpace U := isCompact_iff_compactSpace.1 hc
  obtain ⟨S, c, -, hS, hco, -, hcb, -⟩ := hU.exists_collar isCompact_univ
  obtain rfl : S = univ := eq_univ_of_forall fun x => hS x trivial
  let ρ := (orderIsoIooNegOneOne ℝ).toHomeomorph
  let j : ℝ → Ico (0 : ℝ) 1 := fun t =>
    ⟨(1 + (ρ t : ℝ)) / 2, by linarith [(ρ t).2.1], by linarith [(ρ t).2.2]⟩
  have hj0 : ∀ t, 0 < (j t : ℝ) := fun t => by
    show 0 < (1 + (ρ t : ℝ)) / 2
    linarith [(ρ t).2.1]
  have hj : IsOpenEmbedding j := by
    have hr : range j = {s : Ico (0 : ℝ) 1 | 0 < (s : ℝ)} := by
      refine Subset.antisymm (range_subset_iff.2 hj0) fun s hs => ?_
      obtain ⟨t, ht⟩ := ρ.surjective ⟨2 * s - 1, by linarith [show 0 < (s : ℝ) from hs],
        by linarith [s.2.2]⟩
      exact ⟨t, Subtype.ext (by simp [j, ht])⟩
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (((Homeomorph.addLeft (1 : ℝ)).trans (Homeomorph.mulRight₀ (2⁻¹ : ℝ)
        (by norm_num))).isEmbedding.comp (IsEmbedding.subtypeVal.comp ρ.isEmbedding) :), ?_⟩
    exact hr ▸ isOpen_lt continuous_const continuous_subtype_val
  let f : Canon.manifoldBoundary 3 U × ℝ → U := c ∘ Prod.map (fun x => ⟨x, trivial⟩) j
  have hf : IsOpenEmbedding f :=
    hco.comp ((Homeomorph.Set.univ _).symm.isOpenEmbedding.prodMap hj)
  have hfi : ∀ p, (f p : E3) ∈ interior U := fun p => by
    by_contra hn
    have hfr : (f p : E3) ∈ frontier U := ⟨subset_closure (f p).2, hn⟩
    rw [← Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp) hc.isClosed] at hfr
    obtain ⟨y, hy, hyx⟩ := hfr
    exact (hj0 p.2).ne' (hcb _ (Subtype.ext hyx ▸ hy))
  refine Canon.isOrientableManifold_two_of_prod_real
    (Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      hU.manifoldInterior_boundary_eq_univ)
    (Canon.isOrientableManifold_of_isOpenEmbedding (f := fun p => (f p : E3))
      ⟨IsEmbedding.subtypeVal.comp hf.isEmbedding, ?_⟩)
  obtain ⟨O, hO, hOf⟩ := isOpen_induced_iff.1 hf.isOpen_range
  convert hO.inter isOpen_interior (s := O) (t := interior U) using 1
  ext z
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨hOf.symm.subset (mem_range_self p), hfi p⟩
  · rintro ⟨hz, hzi⟩
    obtain ⟨p, hp⟩ := hOf.subset (show (⟨z, interior_subset hzi⟩ : U) ∈ Subtype.val ⁻¹' O from hz)
    exact ⟨p, congrArg Subtype.val hp⟩

/-- **The frontier of a compact body in space is a closed orientable surface**, when it is
connected. -/
theorem exists_isOfType_frontier (hU : Canon.IsTopologicalManifoldWithBoundary 3 U)
    (hc : IsCompact U) (hF : IsConnected (frontier U)) :
    ∃ g : ℕ, Surface.IsOfType (frontier U) g 0 0 := by
  have hor := isOrientableManifold_boundary hU hc
  have hcl := Canon.image_manifoldBoundary_eq_frontier (n := 3) (by simp) hc.isClosed
  let e : Canon.manifoldBoundary 3 U ≃ₜ frontier U :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hcl)
  have : CompactSpace (frontier U) := isCompact_iff_compactSpace.1
    (hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset)
  have : CompactSpace (Canon.manifoldBoundary 3 U) := e.symm.compactSpace
  have : ConnectedSpace (frontier U) := isConnected_iff_connectedSpace.1 hF
  have : ConnectedSpace (Canon.manifoldBoundary 3 U) :=
    e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨cs, -⟩ :=
    Canon.exists_chartedSpace_isManifold_of_surface hU.manifoldInterior_boundary_eq_univ
  have := hor.1.secondCountable
  obtain ⟨g, hg⟩ := Surface.exists_isOfType_closed hor
  exact ⟨g, hg.of_homeomorph e⟩

/-- **A body in space which `g` slabs cut into a ball is the handlebody of genus `g`**, its
frontier to the frontier. -/
theorem exists_homeomorph_handlebody_of_slabs {g : ℕ}
    {e : Fin g → closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1 → E3}
    (h : Canon.SlabsInBody e U (frontier U))
    (ρ : Canon.slabComplement e U ≃ₜ closedBall (0 : E3) 1) :
    ∃ Φ : U ≃ₜ Manifold3.handlebody g, ∀ x : U,
      (x : E3) ∈ frontier U ↔ (Φ x : ℂ × ℝ) ∈ frontier (Manifold3.handlebody g) := by
  have hconn := FloerTheory.BorderedUniqueness.isConnected_sdiff_middleRim h ρ
  set K := Canon.slabComplement e U
  have : PreconnectedSpace (closedBall (0 : E3) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hK : IsPreconnected K := isPreconnected_iff_preconnectedSpace.2
    ⟨by simpa using isPreconnected_univ.image _ ρ.symm.continuous.continuousOn⟩
  have hF : IsConnected (frontier U) := by
    refine hconn.subset_closure sdiff_subset fun x hx => ?_
    by_cases hm : x ∈ ⋃ i, Canon.middleRim e i
    · obtain ⟨i, w, ⟨hw, hw0⟩, rfl⟩ := mem_iUnion.1 hm
      let γ : ℝ → E3 := fun t => e i (w.1, projIcc (-1) 1 (by norm_num) t)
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
  obtain ⟨g', hg'⟩ := exists_isOfType_frontier h.isManifold h.isCompact hF
  exact (h.exists_homeomorph_handlebody_of_isOfType (fun z hz =>
    ⟨(Homeomorph.setCongr ((connectedComponentIn_subset _ _).antisymm
      (hK.subset_connectedComponentIn hz Subset.rfl))).trans ρ⟩) hconn hg').2

end SharedLemmasB
