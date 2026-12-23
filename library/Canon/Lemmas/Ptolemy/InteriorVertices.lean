/-
Vertices of a triangulation over interior points of the manifold.
-/
import Canon.Lemmas.Ptolemy.InteriorEquivalence
import Canon.Lemmas.Topology.ConvexPuncture
import Canon.Lemmas.Topology.FinitePunctureTransport

/-!
# Triangulations with vertices in the interior

For a triangulation of a compact 3-manifold with collapsed boundary that may have vertices over
interior points, the complement of the vertices maps onto the interior without finitely many
points. As points do not disconnect balls of dimension three, paths of the manifold between its
points come from it and its path transports extend to the manifold.

## Main results

* `TetrahedralGluing.range_complementMap_eq`: the image of the complement of the vertices.
* `TetrahedralGluing.exists_map_complementMap_eq`: paths between image points come from it.
* `TetrahedralGluing.exists_transport_complementMap_eq`: path transports extend.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v w

namespace Topology

/-- Interior points of a three-dimensional manifold with boundary have disjoint neighbourhoods,
inside any given open set, that are simply connected also without the point. -/
theorem exists_isolating_balls {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {D O : Set M} (hD : D.Finite) (hO : IsOpen O)
    (hDO : D ⊆ O) (hint : ∀ x ∈ D, x ∉ (𝓡∂ 3).boundary M) :
    ∃ V : D → Set M, (∀ d, IsOpen (V d)) ∧ (∀ d : D, ↑d ∈ V d) ∧ (∀ d, V d ⊆ O) ∧
      (Pairwise fun d d' => Disjoint (V d) (V d')) ∧ (∀ d, IsSimplyConnected (V d)) ∧
      ∀ d : D, IsSimplyConnected (V d \ {↑d}) := by
  obtain ⟨U, hU, hdisj⟩ := hD.t2_separation
  suffices ∀ d : D, ∃ V, IsOpen V ∧ ↑d ∈ V ∧ V ⊆ U d ∩ O ∧ IsSimplyConnected V ∧
      IsSimplyConnected (V \ {↑d}) by
    choose V hV hm hs h1 h2 using this
    exact ⟨V, hV, hm, fun d => (hs d).trans inter_subset_right, fun d d' hne =>
      (hdisj d.2 d'.2 fun e => hne (Subtype.ext e)).mono ((hs d).trans inter_subset_left)
        ((hs d').trans inter_subset_left), h1, h2⟩
  intro d
  set Φ := chartAt (EuclideanHalfSpace 3) (d : M)
  have hd : ↑d ∈ Φ.source := mem_chart_source _ _
  have hpos : 0 < (Φ d).1 0 := lt_of_le_of_ne (Φ d).2 fun h => hint d d.2 (by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact (TopManifold.mem_boundary_iff_of_mem_source Φ hd).2 h.symm)
  obtain ⟨A, hA, hAW⟩ := isOpen_induced_iff.1 (Φ.isOpen_inter_preimage_symm ((hU d).2.inter hO))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hA.inter (isOpen_lt continuous_const
    ((continuous_apply (0 : Fin 3)).comp (PiLp.continuous_ofLp 2 fun _ : Fin 3 => ℝ)))) (Φ d).1
    ⟨by
      show Φ d ∈ Subtype.val ⁻¹' A
      rw [hAW]
      exact ⟨Φ.map_source hd, by
        rw [mem_preimage, Φ.left_inv hd]
        exact ⟨(hU d).1, hDO d.2⟩⟩, hpos⟩
  let B := Metric.ball (Φ d).1 r
  let j : ↥Φ.target → EuclideanSpace ℝ (Fin 3) := fun z => z.1.1
  let q : ↥Φ.target → M := fun z => Φ.symm z.1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hq : IsOpenEmbedding q := Φ.symm.isOpenEmbedding_restrict
  have hjB : B ⊆ range j := fun z hz => by
    have h : (⟨z, le_of_lt (hball hz).2⟩ : EuclideanHalfSpace 3) ∈ Subtype.val ⁻¹' A := (hball hz).1
    rw [hAW] at h
    exact ⟨⟨_, h.1⟩, rfl⟩
  have key : ∀ S ⊆ B, IsSimplyConnected S → IsSimplyConnected (q '' (j ⁻¹' S)) := fun S hS h => by
    rw [hq.isEmbedding.isSimplyConnected_image, ← hj.isSimplyConnected_image,
      image_preimage_eq_of_subset (hS.trans hjB)]
    exact h
  have hdT : Φ d ∈ Φ.target := Φ.map_source hd
  have hqd : q ⟨Φ d, hdT⟩ = d := Φ.left_inv hd
  have hball' : IsSimplyConnected B := by
    have := (convex_ball (Φ d).1 r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
    exact SimplyConnectedSpace.ofContractible _
  refine ⟨q '' (j ⁻¹' B), hq.isOpenMap _ (Metric.isOpen_ball.preimage hj.continuous),
    ⟨⟨Φ d, hdT⟩, Metric.mem_ball_self hr, hqd⟩, ?_, key B subset_rfl hball', ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h : (z.1 : EuclideanHalfSpace 3) ∈ Subtype.val ⁻¹' A := (hball hz).1
    rw [hAW] at h
    exact h.2
  · have := key (B \ {(Φ d).1}) sdiff_subset
      ((convex_ball _ _).isSimplyConnected_diff_singleton (by simp) Metric.isOpen_ball
        (Metric.mem_ball_self hr))
    rwa [preimage_sdiff, image_sdiff hq.injective,
      show j ⁻¹' {(Φ d).1} = {⟨Φ d, hdT⟩} by ext z; exact ⟨fun h => hj.injective h, congrArg j⟩,
      image_singleton, hqd] at this

end Topology

namespace TetrahedralGluing

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v}
  (g : TetrahedralGluing τ) (h : g.space ≃ₜ BoundaryCollapse M)
  (hcone : BoundaryCollapse.conePoints M ⊆ h '' g.idealVertices)

/-- The points of the manifold over the vertices: the boundary and the interior vertices. -/
private def vertexSet : Set M :=
  (fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' g.idealVertices

include hcone in
private lemma boundary_subset_vertexSet : (𝓡∂ 3).boundary M ⊆ g.vertexSet h := fun x hx => by
  obtain ⟨v, hv, he⟩ := hcone ⟨x, hx, rfl⟩
  show h.symm _ ∈ g.idealVertices
  rwa [← he, h.symm_apply_apply]

private lemma isClosed_vertexSet : IsClosed (g.vertexSet h) :=
  (isClosed_of_subset_idealVertices subset_rfl).preimage
    (h.symm.continuous.comp continuous_quot_mk)

/-- The complement of the vertices maps onto the points over no vertex. -/
theorem range_complementMap_eq : range (g.complementMap h hcone) =
    ((fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' g.idealVertices)ᶜ := by
  refine Subset.antisymm (range_subset_iff.2 fun z hz => z.2 ?_) fun x hx => ?_
  · rwa [mem_preimage, g.mk_complementMap h hcone, h.symm_apply_apply] at hz
  · refine ⟨⟨_, hx⟩, ?_⟩
    have := congrArg BoundaryCollapse.interiorLift
      ((g.mk_complementMap h hcone ⟨_, hx⟩).trans (h.apply_symm_apply _))
    rw [BoundaryCollapse.interiorLift_mk (g.notMem_boundary_complementMap h hcone _),
      BoundaryCollapse.interiorLift_mk fun hb => hx (g.boundary_subset_vertexSet h hcone hb)]
      at this
    exact Option.some_injective _ this

/-- Finitely many tetrahedra have finitely many vertices in the interior. -/
theorem finite_interior_vertices [Finite τ] :
    ((fun x => h.symm (Quot.mk _ x : BoundaryCollapse M)) ⁻¹' g.idealVertices \
      (𝓡∂ 3).boundary M).Finite := by
  refine Set.Finite.of_finite_image ((finite_range _).subset (image_subset_iff.2 fun x hx => hx.1))
    fun x hx y hy e => ?_
  have := congrArg BoundaryCollapse.interiorLift (h.symm.injective e)
  rw [BoundaryCollapse.interiorLift_mk hx.2, BoundaryCollapse.interiorLift_mk hy.2] at this
  exact Option.some_injective _ this

variable [CompactSpace M] [T2Space M]

omit [CompactSpace M] in
/-- The interior vertices as a closed set of isolated points of the interior. -/
private lemma exists_vertex_nhds [Finite τ] :
    ∃ V : ↥(Subtype.val ⁻¹' g.vertexSet h : Set ↥((𝓡∂ 3).boundary M)ᶜ) →
        Set ↥((𝓡∂ 3).boundary M)ᶜ,
      (∀ d, IsOpen (V d)) ∧ (∀ d, ↑d ∈ V d) ∧ (Pairwise fun d d' => Disjoint (V d) (V d')) ∧
        (∀ d, IsSimplyConnected (V d)) ∧ ∀ d, IsSimplyConnected (V d \ {↑d}) := by
  have hb : IsClosed ((𝓡∂ 3).boundary M) := by
    rw [← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.isClosed_boundary_of_forall_exists_chart fun x =>
      ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨V, hV, hm, hsub, hdisj, h1, h2⟩ := Topology.exists_isolating_balls
    (g.finite_interior_vertices h) hb.isOpen_compl (fun x hx => hx.2) fun x hx => hx.2
  refine ⟨fun d => Subtype.val ⁻¹' V ⟨d.1.1, d.2, d.1.2⟩,
    fun d => (hV _).preimage continuous_subtype_val, fun d => hm _,
    fun d d' hne => (hdisj fun e => hne ?_).preimage _, fun d => ?_, fun d => ?_⟩
  · exact Subtype.ext (Subtype.ext (congrArg Subtype.val e :))
  · rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (hsub _)]
    exact h1 _
  · rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image,
      image_sdiff Subtype.val_injective, Subtype.image_preimage_coe, inter_eq_right.2 (hsub _),
      image_singleton]
    exact h2 ⟨d.1.1, d.2, d.1.2⟩

/-- Every class of paths of the manifold between image points comes from the complement of the
vertices. -/
theorem exists_map_complementMap_eq [Finite τ] (p q : ↥(g.idealVerticesᶜ))
    (η : Path.Homotopic.Quotient (g.complementMap h hcone p) (g.complementMap h hcone q)) :
    ∃ γ : Path p q,
      Path.Homotopic.Quotient.mk (γ.map (g.complementMap h hcone).continuous) = η := by
  induction η using Path.Homotopic.Quotient.ind with | mk l => ?_
  let ι := g.complementMap h hcone
  obtain ⟨G, h0, h1, hB⟩ := (exists_push_and_collar (M := M)).1
  let i : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let push : C(M, ↥((𝓡∂ 3).boundary M)ᶜ) := ⟨fun x => ⟨G (x, 1), h1 x⟩,
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let F : (ContinuousMap.id M).Homotopy (i.comp push) :=
    { toFun := fun z => G (z.2, z.1)
      continuous_toFun := G.continuous.comp continuous_swap
      map_zero_left := h0
      map_one_left := fun _ => rfl }
  have htr : ∀ x : ↥(g.idealVerticesᶜ), ∀ s, F.evalAt (ι x) s ∈ ((𝓡∂ 3).boundary M)ᶜ :=
    fun x s => hB _ (g.notMem_boundary_complementMap h hcone x) s
  let l' := ((F.evalAt (ι p)).subtypeMk (htr p)).trans
    ((l.map push.continuous).trans ((F.evalAt (ι q)).subtypeMk (htr q)).symm)
  have hz : ∀ x, ι x ∉ g.vertexSet h := fun x =>
    (g.range_complementMap_eq h hcone ▸ mem_range_self x : ι x ∈ (g.vertexSet h)ᶜ)
  obtain ⟨V, hV, hm, hdisj, hsc, hps⟩ := g.exists_vertex_nhds h
  obtain ⟨l'', hl, hlD⟩ := l'.exists_homotopic_avoid
    ((g.isClosed_vertexSet h).preimage continuous_subtype_val) hV hm hdisj hsc
    (fun d => (hps d).isPathConnected) (hz p) (hz q)
  let e := (g.isEmbedding_complementMap h hcone).toHomeomorph
  let φ : C(↥((g.vertexSet h)ᶜ), ↥(g.idealVerticesᶜ)) := ⟨fun x => e.symm ⟨x.1, by
    rw [g.range_complementMap_eq h hcone]; exact x.2⟩, by fun_prop⟩
  have hφ : ∀ x, ι (φ x) = x.1 := fun x =>
    (congrArg Subtype.val (e.apply_symm_apply ⟨x.1, _⟩) :)
  let γ : Path p q := (((l''.map i.continuous).subtypeMk hlD).map φ.continuous).cast
    ((g.isEmbedding_complementMap h hcone).injective (hφ ⟨ι p, hz p⟩).symm)
    ((g.isEmbedding_complementMap h hcone).injective (hφ ⟨ι q, hz q⟩).symm)
  have hγ : γ.map ι.continuous = (l''.map i.continuous : Path (ι p) (ι q)) :=
    Path.ext (funext fun s => hφ ⟨(l'' s).1, hlD s⟩)
  refine ⟨γ, ?_⟩
  rw [hγ]
  refine (Path.Homotopic.Quotient.eq.2 (hl.map i)).trans ?_
  have hl' : l'.map i.continuous =
      (F.evalAt (ι p)).trans (((l.map push.continuous).map i.continuous).trans
        (F.evalAt (ι q)).symm) := by
    simp only [l', Path.map_trans]
    rfl
  have hnat := Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt F l)
  rw [hl']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at hnat ⊢
  rw [show (l.map push.continuous).map i.continuous = l.map (i.comp push).continuous from
    Path.ext rfl]
  refine (Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans
    ((congrArg (fun v => Path.Homotopic.Quotient.trans v _) hnat.symm).trans ?_)
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

/-- A path transport on the complement of the vertices extends to the manifold. -/
theorem exists_transport_complementMap_eq [Finite τ] {K : Type w} [Group K]
    (P : PathTransport ↥(g.idealVerticesᶜ) K) :
    ∃ T : PathTransport M K, ∀ {p q : ↥(g.idealVerticesᶜ)} (γ : Path p q),
      T.toFun (γ.map (g.complementMap h hcone).continuous) = P.toFun γ := by
  classical
  let ι := g.complementMap h hcone
  let Z : Set ↥((𝓡∂ 3).boundary M)ᶜ := Subtype.val ⁻¹' g.vertexSet h
  let e := (g.isEmbedding_complementMap h hcone).toHomeomorph
  let φ : C(↥(Zᶜ), ↥(g.idealVerticesᶜ)) := ⟨fun x => e.symm ⟨x.1.1, by
    rw [g.range_complementMap_eq h hcone]; exact x.2⟩, by fun_prop⟩
  let P' : PathTransport ↥(Zᶜ) K :=
    { toFun := fun γ => P.toFun (γ.map φ.continuous)
      map_trans := fun γ γ' => by rw [Path.map_trans, P.map_trans]
      map_homotopic := fun hγ => P.map_homotopic (hγ.map φ) }
  obtain ⟨V, hV, hm, hdisj, -, hps⟩ := g.exists_vertex_nhds h
  obtain ⟨T₀, hT₀⟩ := PathTransport.exists_comap_compl_eq
    ((g.isClosed_vertexSet h).preimage continuous_subtype_val) hV hm hdisj hps P'
  obtain ⟨G, h0, h1, hB⟩ := (exists_push_and_collar (M := M)).1
  let push : C(M, ↥((𝓡∂ 3).boundary M)ᶜ) := ⟨fun x => ⟨G (x, 1), h1 x⟩,
    (G.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  let i : C(↥((𝓡∂ 3).boundary M)ᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : (ContinuousMap.id ↥((𝓡∂ 3).boundary M)ᶜ).Homotopy (push.comp i) :=
    { toFun := fun z => ⟨G (z.2.1, z.1), hB _ z.2.2 _⟩
      continuous_toFun := (G.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk
        continuous_fst)).subtype_mk _
      map_zero_left := fun x => Subtype.ext (h0 x.1)
      map_one_left := fun _ => rfl }
  let k : M → K := fun x => if hx : x ∈ ((𝓡∂ 3).boundary M)ᶜ then
    (T₀.toFun (F.evalAt ⟨x, hx⟩))⁻¹ else 1
  refine ⟨(T₀.comap push).gauge k, fun {p q} γ => ?_⟩
  let ι' : C(↥(g.idealVerticesᶜ), ↥((𝓡∂ 3).boundary M)ᶜ) :=
    ⟨fun x => ⟨ι x, g.notMem_boundary_complementMap h hcone x⟩, ι.continuous.subtype_mk _⟩
  have hz : ∀ x, ι' x ∉ Z := fun x =>
    (g.range_complementMap_eq h hcone ▸ mem_range_self x : ι x ∈ (g.vertexSet h)ᶜ)
  have hF := T₀.map_homotopic (Path.Homotopic.map_trans_evalAt F (γ.map ι'.continuous))
  rw [T₀.map_trans, T₀.map_trans] at hF
  have hk : ∀ x, k (ι x) = (T₀.toFun (F.evalAt (ι' x)))⁻¹ := fun x =>
    dif_pos (g.notMem_boundary_complementMap h hcone x)
  have hP : T₀.toFun (γ.map ι'.continuous) = P.toFun γ := by
    have h2 := congrArg (fun T : PathTransport ↥(Zᶜ) K =>
      T.toFun (γ.map (ι'.continuous.subtype_mk hz))) hT₀
    refine ((T₀.toFun_congr _ _ fun _ => rfl).trans h2).trans (P.toFun_congr _ _ fun s => ?_)
    exact (g.isEmbedding_complementMap h hcone).injective
      (congrArg Subtype.val (e.apply_symm_apply ⟨ι (γ s), mem_range_self _⟩) :)
  rw [PathTransport.gauge_toFun, hk, hk, inv_inv, ← hP]
  have hmid : (T₀.comap push).toFun (γ.map ι.continuous) =
      T₀.toFun ((γ.map ι'.continuous).map (push.comp i).continuous) :=
    T₀.toFun_congr _ _ fun _ => rfl
  have hid : T₀.toFun ((γ.map ι'.continuous).map
      (ContinuousMap.id ↥((𝓡∂ 3).boundary M)ᶜ).continuous) = T₀.toFun (γ.map ι'.continuous) :=
    T₀.toFun_congr _ _ fun _ => rfl
  rw [hid] at hF
  rw [hmid, ← hF, mul_inv_cancel_right]

end TetrahedralGluing

end
