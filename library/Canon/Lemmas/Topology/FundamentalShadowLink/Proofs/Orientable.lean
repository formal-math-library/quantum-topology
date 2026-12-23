/-
The space of a fundamental shadow link is an orientable manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.OrientationExtension
import Canon.Lemmas.Links2.Proofs.Manifold.OrientableUniverse
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorComplement
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorInterior
import Canon.TuraevViro.ShadowLinkGrowth.Proofs.ExteriorOrientation

/-!
# The orientation of the space of a fundamental shadow link

The complement of the link is the inside of its exterior, which is orientable.  The link has tubes
around it, so it has codimension two, and the orientation extends over it.

## Main results

* `FundamentalShadowLink.connectedSpace_of_link`: the space is connected.
* `FundamentalShadowLink.isOrientableManifold_space`: the space is orientable.
-/

open Set Topology Filter TopManifold

namespace FundamentalShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The complement of the link is dense. -/
theorem dense_compl_link : Dense D.linkᶜ := by
  obtain ⟨n, ν, hν, hcore, -⟩ := D.exists_isOpenEmbedding_tubes
  intro y
  by_cases hy : y ∈ D.link
  swap
  · exact subset_closure hy
  obtain ⟨⟨i, w, z⟩, rfl : z = 0, rfl⟩ := hcore ▸ hy
  have hγ : Tendsto (fun k : ℕ => ν (i, w, ((1 / (k + 1) : ℝ) : ℂ))) atTop (𝓝 (ν (i, w, 0))) := by
    refine (hν.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ?_))
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine mem_closure_of_tendsto hγ (Eventually.of_forall fun k hk => ?_)
  obtain ⟨⟨i', w', z'⟩, rfl : z' = 0, he⟩ := hcore ▸ hk
  have h0 : ((1 / (k + 1) : ℝ) : ℂ) = 0 := congrArg (fun p => p.2.2) (hν.injective he).symm
  rw [Complex.ofReal_eq_zero] at h0
  exact absurd h0 (by positivity)

/-- The space is connected. -/
theorem connectedSpace_of_link : ConnectedSpace D.Space := by
  have := D.connectedSpace_linkCompl
  have h : IsConnected D.linkᶜ := isConnected_iff_connectedSpace.2 this
  have h' := h.closure
  rw [D.dense_compl_link.closure_eq] at h'
  exact connectedSpace_iff_univ.2 h'

/-- **The space of a fundamental shadow link is orientable.** -/
theorem isOrientableManifold_space : Canon.IsOrientableManifold 3 D.Space := by
  have := D.t2Space_space
  have := D.t2Space_cellSpace
  obtain ⟨n, ν, hν, hcore, -⟩ := D.exists_isOpenEmbedding_tubes
  have hM := (isClosedManifold_iff_isTopologicalManifold.1 D.isClosedManifold_space).1
  have hcell : Canon.IsOrientableManifold 3 D.CellSpace :=
    (Published2.Links.Manifold.isOrientableManifold_iff_orientation (by norm_num)).2
      ⟨D.isTopologicalManifold_cellSpace, D.nonempty_orientation_cellSpace⟩
  have hbd : IsClosed D.cellBoundary := by
    rw [← D.boundary_cellSpace]
    have := D.compactSpace_cellSpace
    exact isClosed_boundary_of_forall_exists_chart fun z => ⟨_, D.mem_chart_frameAt_source z⟩
  let j : ↥(D.cellBoundaryᶜ) → D.Space := Subtype.val ∘ D.interiorHomeomorph
  have hj : IsOpenEmbedding j := D.isClosed_link.isOpen_compl.isOpenEmbedding_subtypeVal.comp
    D.interiorHomeomorph.isOpenEmbedding
  have hrange : range j = D.linkᶜ := by
    rw [range_comp, D.interiorHomeomorph.surjective.range_eq, image_univ, Subtype.range_coe]
  have : Nonempty ↥(D.cellBoundaryᶜ) := by
    have := D.connectedSpace_linkCompl
    exact ⟨D.interiorHomeomorph.symm (Classical.arbitrary _)⟩
  obtain ⟨hEm, B, hB, hBB⟩ := hcell.of_isOpenEmbedding hbd.isOpen_compl.isOpenEmbedding_subtypeVal
  let φ := hj.toOpenPartialHomeomorph j
  refine Canon.isOrientableManifold_of_atlas_compl (by norm_num) hM.toOther D.isClosed_link
    D.dense_compl_link ((φ.symm.trans ·) '' B) (fun y hy hyc => ?_) ?_ fun x ⟨_, hx⟩ => ?_
  · obtain ⟨p, rfl⟩ := hrange.superset hyc
    have hp : p ∈ Canon.manifoldInterior 3 ↥(D.cellBoundaryᶜ) :=
      (Canon.OpenPartialHomeomorph.mem_manifoldInterior_iff φ
        (by simp [φ] : p ∈ φ.source)).2 hy
    obtain ⟨e, he, hpe⟩ := hB p hp
    refine ⟨_, mem_image_of_mem _ he, φ.map_source (by simp [φ]), ?_⟩
    show φ.symm (φ p) ∈ e.source
    rwa [φ.left_inv (by simp [φ])]
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ y ⟨hy, hy'⟩
    refine Canon.HasLocalClass.congr (hBB e he e' he' (φ.symm y) ⟨hy.2, hy'.2⟩) ?_
    refine Eventually.of_forall fun z => ?_
    show e' (e.symm z) = e' (φ.symm (φ (e.symm z)))
    rw [φ.left_inv (by simp [φ])]
  · obtain ⟨⟨i, w, z⟩, rfl : z = 0, rfl⟩ := hcore ▸ hx
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
    let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℂ × ℝ :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [Complex.finrank_real_complex])
    let I : OpenPartialHomeomorph ℝ ℝ := OpenPartialHomeomorph.univBall θ Real.pi
    have hI : IsOpenEmbedding I := I.isOpenEmbedding (OpenPartialHomeomorph.univBall_source θ _)
    have harc : IsOpenEmbedding fun t => Circle.exp (I t) := by
      refine .of_continuous_injective_isOpenMap (Circle.exp.continuous.comp hI.continuous)
        (fun s t hst => ?_) (Circle.isCoveringMap_exp.isOpenMap.comp hI.isOpenMap)
      have hmem : ∀ t, |I t - θ| < Real.pi := fun t => by
        have := I.map_source (show t ∈ I.source by
          rw [OpenPartialHomeomorph.univBall_source]; trivial)
        rwa [OpenPartialHomeomorph.univBall_target θ Real.pi_pos, Metric.mem_ball,
          Real.dist_eq] at this
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hst
      have h1 := abs_lt.1 (hmem s)
      have h2 := abs_lt.1 (hmem t)
      have h3 : (m : ℝ) = 0 := by
        have h4 : -1 < (m : ℝ) := by nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
        have h5 : (m : ℝ) < 1 := by nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
        norm_cast at h4 h5 ⊢
        omega
      refine hI.injective ?_
      rw [hm, h3]
      ring
    let F : EuclideanSpace ℝ (Fin 3) → D.Space := fun a => ν (i, Circle.exp (I (L a).2), (L a).1)
    have hi : IsOpenEmbedding (Prod.mk i : Circle × ℂ → Fin n × (Circle × ℂ)) :=
      ⟨isEmbedding_prodMkRight i, by
        rw [show range (Prod.mk i : Circle × ℂ → Fin n × (Circle × ℂ)) = Prod.fst ⁻¹' {i} by
          ext ⟨k, y⟩
          simp [eq_comm]]
        exact (isOpen_discrete _).preimage continuous_fst⟩
    have hF : IsOpenEmbedding F := hν.comp (hi.comp ((harc.prodMap .id).comp
      ((Homeomorph.prodComm ℂ ℝ).isOpenEmbedding.comp L.toHomeomorph.isOpenEmbedding)))
    let ψ := hF.toOpenPartialHomeomorph F
    refine ⟨ψ.symm, ⟨L.symm (0, 0), trivial, ?_⟩, ?_⟩
    · show ν (i, Circle.exp (I (L (L.symm (0, 0))).2), (L (L.symm (0, 0))).1) = _
      rw [L.apply_symm_apply, OpenPartialHomeomorph.univBall_apply_zero]
    · have h : ψ.symm.target ∩ ψ.symm.symm ⁻¹' D.linkᶜ = L ⁻¹' ({0}ᶜ ×ˢ univ) := by
        ext a
        have : F a ∈ D.link ↔ (L a).1 = 0 := by
          rw [← hcore]
          refine ⟨fun ⟨x, hx, he⟩ => ?_, fun h => ⟨_, h, rfl⟩⟩
          rwa [hν.injective he] at hx
        show True ∧ F a ∈ D.linkᶜ ↔ (L a).1 ∈ ({0}ᶜ : Set ℂ) ∧ True
        rw [mem_compl_iff, this, mem_compl_singleton_iff, true_and, and_true]
      rw [h]
      have hc : IsPreconnected (({0}ᶜ : Set ℂ) ×ˢ (univ : Set ℝ)) :=
        (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected.prod
          isPreconnected_univ
      exact L.toHomeomorph.isPreconnected_preimage.2 hc

end FundamentalShadowLink
