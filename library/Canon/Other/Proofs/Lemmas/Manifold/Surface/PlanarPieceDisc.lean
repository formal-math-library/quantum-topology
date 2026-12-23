import Canon.Other.Proofs.Lemmas.Manifold.Handlebody.Boundary
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies

/-!
# Pieces of a disc without holes

A compact connected surface in the plane whose complement is connected is a disc: a circle of its
frontier bounds a Jordan disc, which it fills. So where every point of the closed unit disc outside
a closed part of it is joined to the rim outside that part, the part is cut into discs if it is a
surface.

## Main results

* `Canon.nonempty_homeomorph_closedBall_of_isPreconnected_compl`
* `Canon.nonempty_homeomorph_closedBall_connectedComponentIn`
-/

noncomputable section

open Set Metric Topology

namespace Canon

/-- A compact connected surface in the plane with connected complement is a closed disc. -/
theorem nonempty_homeomorph_closedBall_of_isPreconnected_compl {E : Set ℂ} (hE : IsCompact E)
    (hconn : IsConnected E) (hX : IsTopologicalManifoldWithBoundary 2 E)
    (hcompl : IsPreconnected Eᶜ) : Nonempty (E ≃ₜ closedBall (0 : ℂ) 1) := by
  have hbd := image_manifoldBoundary_eq_frontier (n := 2) Complex.finrank_real_complex hE.isClosed
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have : ConnectedSpace E := isConnected_iff_connectedSpace.1 hconn
  obtain ⟨b, hb⟩ : (frontier E).Nonempty := by
    refine nonempty_frontier_iff.2 ⟨hconn.nonempty, fun h => ?_⟩
    exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ hE.isBounded)
  rw [← hbd] at hb
  obtain ⟨b₀, hb₀, rfl⟩ := hb
  obtain ⟨ψ⟩ := (hX.boundary_circles.2 ⟨b₀, hb₀⟩).2
  let γ : Circle → ℂ := fun u => ((ψ.symm u).1.1 : E)
  have hγc : Continuous γ := continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_subtype_val.comp ψ.symm.continuous))
  have hγi : Function.Injective γ := fun u v h =>
    ψ.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext h)))
  have hγE : range γ ⊆ frontier E := by
    rintro _ ⟨u, rfl⟩
    exact hbd ▸ mem_image_of_mem Subtype.val (ψ.symm u).1.2
  obtain ⟨F, hFc, hFi, hFs, hΩo, hΩb, -, hfr⟩ := exists_jordan_disc hγc hγi
  set Ω := F '' ball 0 1
  -- the disc has no room for the complement
  have hΩE : Ω ⊆ E := subset_closure.trans
    (closure_subset_of_frontier_subset hE.isBounded hcompl hΩo hΩb
      (hfr.subset.trans (hγE.trans hE.isClosed.frontier_subset)))
  -- nor the piece for the outside of the disc
  have himg : Subtype.val '' manifoldInterior 2 E = interior E := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_contra h
      obtain ⟨w, hw, hwz⟩ : (z : ℂ) ∈ Subtype.val '' manifoldBoundary 2 E :=
        hbd.symm ▸ ⟨subset_closure z.2, h⟩
      obtain rfl := Subtype.ext hwz
      exact hw hz
    · intro hy
      refine ⟨⟨y, interior_subset hy⟩, not_not.1 fun h => ?_, rfl⟩
      exact (hbd.subset ⟨⟨y, interior_subset hy⟩, h, rfl⟩ : y ∈ frontier E).2 hy
  have hint : IsPreconnected (interior E) :=
    himg ▸ hX.isPreconnected_manifoldInterior.image _ continuous_subtype_val.continuousOn
  have hintΩ : interior E ⊆ Ω := by
    refine hint.subset_left_of_subset_union hΩo isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) (fun y hy => ?_) ?_
    · refine (em (y ∈ Ω)).imp_right fun h hc => ?_
      exact (hγE (hfr.subset ⟨hc, fun h' => h (interior_subset h')⟩)).2 hy
    · obtain ⟨z, hz⟩ : Ω.Nonempty := ⟨F 0, mem_image_of_mem F (mem_ball_self one_pos)⟩
      exact ⟨z, interior_maximal hΩE hΩo hz, hz⟩
  have hball : F '' closedBall 0 1 = closure Ω := by
    rw [closure_eq_self_union_frontier, hfr, ← hFs, ← image_union, ball_union_sphere]
  have heq : F '' closedBall 0 1 = E := by
    refine hball.trans ((closure_minimal hΩE hE.isClosed).antisymm ?_)
    intro y hy
    have hdense : y ∈ closure (Subtype.val '' manifoldInterior 2 E) :=
      image_closure_subset_closure_image continuous_subtype_val
        ⟨⟨y, hy⟩, hX.dense_manifoldInterior.closure_eq.symm ▸ mem_univ _, rfl⟩
    exact closure_mono (himg ▸ hintΩ) hdense
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hbij : Function.Bijective
      (fun z : closedBall (0 : ℂ) 1 => (⟨F z, heq ▸ mem_image_of_mem F z.2⟩ : E)) := by
    refine ⟨fun u v h => Subtype.ext (hFi u.2 v.2 (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨z, hz, hzy⟩ := heq.ge y.2
    exact ⟨⟨z, hz⟩, Subtype.ext hzy⟩
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    (hFc.domRestrict.subtype_mk _)).symm⟩

/-- Where each point of the closed disc outside a closed part of it is joined to the rim outside
that part, the components of the part, if it is a surface, are discs. -/
theorem nonempty_homeomorph_closedBall_connectedComponentIn {A : Set ℂ} (hA : IsClosed A)
    (hAball : A ⊆ closedBall 0 1) (hX : IsTopologicalManifoldWithBoundary 2 A)
    (hreach : ∀ z ∈ closedBall (0 : ℂ) 1 \ A,
      (connectedComponentIn (closedBall 0 1 \ A) z ∩ sphere 0 1).Nonempty) {x : ℂ} (hx : x ∈ A) :
    Nonempty (connectedComponentIn A x ≃ₜ closedBall (0 : ℂ) 1) := by
  set E := connectedComponentIn A x
  have := hX.locallyPathConnectedSpace
  have : CompactSpace A := isCompact_iff_compactSpace.1
    ((isCompact_closedBall 0 1).of_isClosed_subset hA hAball)
  have hEA : E ⊆ A := connectedComponentIn_subset A x
  have hEeq : E = Subtype.val '' connectedComponent (⟨x, hx⟩ : A) :=
    connectedComponentIn_eq_image hx
  have hEc : IsCompact E :=
    hEeq ▸ isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hsurf : IsTopologicalManifoldWithBoundary 2 E := by
    have ho : IsOpenEmbedding (inclusion hEA) := by
      refine ⟨IsEmbedding.inclusion hEA, ?_⟩
      convert isOpen_connectedComponent (x := (⟨x, hx⟩ : A))
      rw [range_inclusion hEA]
      ext z
      exact ⟨fun h => by
        obtain ⟨w, hw, hwz⟩ := hEeq ▸ h
        exact Subtype.ext hwz ▸ hw, fun h => hEeq ▸ ⟨z, h, rfl⟩⟩
    exact hX.of_isOpenEmbedding ho
  refine nonempty_homeomorph_closedBall_of_isPreconnected_compl hEc
    (isConnected_connectedComponentIn_iff.2 hx) hsurf ?_
  -- the complement is joined to the outside of the disc
  have hWE : (closedBall (0 : ℂ) 1)ᶜ ⊆ Eᶜ := compl_subset_compl.2 (hEA.trans hAball)
  have hmeet : ∀ z ∈ Eᶜ, (connectedComponentIn Eᶜ z ∩ (closedBall (0 : ℂ) 1)ᶜ).Nonempty := by
    intro z hz
    set C := connectedComponentIn Eᶜ z
    have hCo : IsOpen C := hEc.isClosed.isOpen_compl.connectedComponentIn
    have hzC : z ∈ C := mem_connectedComponentIn hz
    by_contra hout
    have hCball : C ⊆ closedBall 0 1 := fun w hw => by_contra fun h => hout ⟨w, hw, h⟩
    by_cases hCA : C ⊆ A
    · -- an inner component would belong to the piece
      have hcl : closure C ⊆ A := closure_minimal hCA hA
      obtain ⟨p, hp⟩ : (frontier C).Nonempty := by
        refine nonempty_frontier_iff.2 ⟨⟨z, hzC⟩, fun h => ?_⟩
        exact NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_closedBall.subset hCball)
      have hpE : p ∈ E := by
        by_contra h
        have hsub : closure C ∩ Eᶜ ⊆ C := (isPreconnected_connectedComponentIn.subset_closure
          (subset_inter subset_closure (connectedComponentIn_subset _ _)) inter_subset_left
            ).subset_connectedComponentIn ⟨subset_closure hzC, hz⟩ inter_subset_right
        exact hp.2 (hCo.interior_eq.symm ▸ hsub ⟨hp.1, h⟩)
      refine hz ?_
      have hpx : connectedComponentIn A p = E := (connectedComponentIn_eq hpE).symm
      exact hpx ▸ isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn hp.1 hcl
        (subset_closure hzC)
    · obtain ⟨w, hwC, hwA⟩ := not_subset.1 hCA
      obtain ⟨y, hyT, hy⟩ := hreach w ⟨hCball hwC, hwA⟩
      have hTC : connectedComponentIn (closedBall 0 1 \ A) w ⊆ C := by
        rw [show C = connectedComponentIn Eᶜ w from connectedComponentIn_eq hwC]
        exact connectedComponentIn_mono w fun u hu h => hu.2 (hEA h)
      have hn : C ∈ 𝓝 y := hCo.mem_nhds (hTC hyT)
      have hyc : y ∈ closure (closedBall (0 : ℂ) 1)ᶜ := by
        rw [closure_compl, interior_closedBall _ one_ne_zero]
        exact fun h => (mem_ball_zero_iff.1 h).ne (mem_sphere_zero_iff_norm.1 hy)
      obtain ⟨u, huC, hu⟩ := mem_closure_iff_nhds.1 hyc C hn
      exact hu (hCball huC)
  obtain ⟨o, ho⟩ : ((closedBall (0 : ℂ) 1)ᶜ).Nonempty := ⟨2, by simp⟩
  refine isPreconnected_of_forall o fun z hz => ?_
  obtain ⟨w, hwC, hw⟩ := hmeet z hz
  exact ⟨connectedComponentIn Eᶜ z ∪ (closedBall 0 1)ᶜ,
    union_subset (connectedComponentIn_subset _ _) hWE, Or.inr ho,
    Or.inl (mem_connectedComponentIn hz),
    isPreconnected_connectedComponentIn.union w hwC hw (isPreconnected_compl_closedBall 0 1)⟩

end Canon

end
