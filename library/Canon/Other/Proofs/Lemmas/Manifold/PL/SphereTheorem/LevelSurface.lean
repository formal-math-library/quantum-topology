import Canon.Other.Proofs.Lemmas.Manifold.PL.Arrangement
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SeparatingSurface
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.SideMap
import Canon.Other.Proofs.Lemmas.Manifold.PL.SphereTheorem.VertexValues
import Canon.Other.Proofs.Lemmas.Topology.CoveringLocallyCompact
import Canon.Other.Proofs.Lemmas.Topology.CoveringSecondCountable
import Canon.Other.Proofs.Lemmas.Topology.SeparatingComponent

/-!
# The surface of a nested large cut

A level just above one half of the function of a nested large cut meets none of its other
translates, so it covers a piece of a level of a vertex map on a fine subdivision of the
polyhedron; one component of it gives a surface with a separating lift.
-/

open Set Topology Geometry Filter
open scoped Manifold Classical Pointwise

noncomputable section

namespace Canon.SphereTheorem

variable {M X E : Type*} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- A finite complex has a subdivision on each face of which all barycentric coordinates of the
given complex together vary by less than a given amount. -/
theorem exists_subdivision_bary_lt [FiniteDimensional ℝ E] (hK : K.faces.Finite) {η : ℝ}
    (hη : 0 < η) : ∃ K' : SimplicialComplex ℝ E, K'.faces.Finite ∧ IsSubdivision K' K ∧
      ∀ u ∈ K'.faces, ∀ x ∈ convexHull ℝ (u : Set E), ∀ x' ∈ convexHull ℝ (u : Set E),
        ∀ s ∈ K.faces, ∑ v ∈ s, |bary K v x - bary K v x'| < η := by
  let V := hK.toFinset.biUnion id
  set δ := η / (V.card + 1) with hδdef
  have hδ : 0 < δ := by positivity
  have hcpt : IsCompact K.space :=
    hK.isCompact_biUnion fun s _ ↦ s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hcont : ∀ v, ContinuousOn (bary K v) K.space := fun v ↦
    (isPiecewiseAffineOn_vertexMap hK fun y ↦ if y = v then (1 : ℝ) else 0).1.congr
      fun x hx ↦ bary_eq_vertexMap v hx
  choose r hr hrd using fun v : V ↦
    Metric.uniformContinuousOn_iff.1 (hcpt.uniformContinuousOn_of_continuous (hcont v)) δ hδ
  obtain ⟨ε, hε, hεr⟩ : ∃ ε > 0, ∀ v : V, ε ≤ r v := by
    rcases (Finset.univ : Finset V).eq_empty_or_nonempty with hu | hu
    · exact ⟨1, one_pos, fun v ↦ absurd (hu ▸ Finset.mem_univ v) (Finset.notMem_empty v)⟩
    · exact ⟨_, (Finset.lt_inf'_iff hu).2 fun v _ ↦ hr v,
        fun v ↦ Finset.inf'_le r (Finset.mem_univ v)⟩
  obtain ⟨L₀, hL₀⟩ := exists_isSignClosed_convexHull hK
  obtain ⟨L₁, hL₁⟩ := exists_dist_le_of_isSignFace hcpt.isBounded (show 0 < ε / 3 by positivity)
  have hsub : IsSubdivision (signComplex (L₀ ∪ L₁) K.space) K :=
    isSubdivision_signComplex (fun t ht ↦ (hL₀ t ht).mono Finset.subset_union_left) hcpt.isBounded
  refine ⟨_, finite_faces_signComplex _ _, hsub, fun u hu x hx x' hx' s hs ↦ ?_⟩
  have hdist : dist x x' < ε :=
    lt_of_le_of_lt (dist_le_of_mem_signComplex
      (fun y hy z hz ↦ hL₁ y hy z (hz.anti Finset.subset_union_right)) hu hx hx') (by linarith)
  have hmem : ∀ y ∈ convexHull ℝ (u : Set E), y ∈ K.space := fun y hy ↦
    hsub.1 ▸ SimplicialComplex.convexHull_subset_space hu hy
  have hsV : s ⊆ V := fun v hv ↦ Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩
  calc ∑ v ∈ s, |bary K v x - bary K v x'| ≤ ∑ _v ∈ s, δ := Finset.sum_le_sum fun v hv ↦
        (hrd ⟨v, hsV hv⟩ x (hmem x hx) x' (hmem x' hx') (hdist.trans_le (hεr _))).le
    _ = s.card * δ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V.card * δ := by gcongr
    _ < η := by
      rw [hδdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

variable [ChartedSpace (EuclideanHalfSpace 3) M] [T2Space M] {p : X → M}
  {K₂ : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E} {A : Set (Finset X)}

/-- **Nested cuts give surfaces.** A large cut nested with its translates gives, on a subdivision
of the polyhedron, a surface with a separating lift. -/
theorem IsCoveredPolyhedron.exists_isSeparatingSurface [FiniteDimensional ℝ E]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (h : IsCoveredPolyhedron p K K₂ ρ coord) (hA : IsLargeCut p K ρ A)
    (hnest : ∀ g : X ≃ₜ X, (∀ z, p (g z) = p z) →
      Disjoint A (Finset.image g '' A) ∨ A ⊆ Finset.image g '' A ∨ Finset.image g '' A ⊆ A ∨
        tetrahedra p K ρ ⊆ A ∪ Finset.image g '' A) :
    ∃ (K' : SimplicialComplex ℝ E) (P : E → ℝ) (S : Set E) (H : X → ℝ),
      IsSubdivision K' K ∧ IsSeparatingSurface p K' ρ P S H := by
  obtain ⟨hcut, hns, hns'⟩ := hA
  obtain ⟨f, c₀, η, hη, hlo, hhi, hf, hinv, hsep⟩ := h.exists_vertexValues hcut hnest
  set G := sideMap p K ρ A f with hGdef
  have hG : Continuous G := h.continuous_sideMap hcut hf
  have hp := h.isCoveringMap
  have : T2Space X := t2Space_of_isCoveringMap hp
  have : LocallyCompactSpace (EuclideanHalfSpace 3) := (𝓡∂ 3).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 3) M
  have : LocallyCompactSpace X := locallyCompactSpace_of_isCoveringMap hp
  -- in the band the function is off the outside and takes one value over each point
  have hin : ∀ {z}, |G z - c₀| < 3 * η → p z ∉ outside K ρ := fun {z} hz hzo ↦ by
    rw [abs_lt] at hz
    rcases h.sideMap_eq_zero_or_eq_one hcut hf hzo with e | e <;> rw [← hGdef] at e <;> linarith
  have hone : ∀ {z z'}, p z = p z' → |G z - c₀| < 3 * η → |G z' - c₀| < 3 * η → G z' = G z := by
    intro z z' hzz' hz hz'
    obtain ⟨g, rfl⟩ := exists_deckTransformation_apply_eq hp hzz'.symm
    obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through
      (by_contra fun hzK ↦ hin hz (mem_outside_of_notMem hzK))
    have hy' := openFace_subset_convexHull s hy
    obtain ⟨hw, -, hw₁, -⟩ := bary_spec hs hy'
    have hgσ : IsSimplexLift p ρ s fun x ↦ g • σ x :=
      ⟨g.1.continuous.comp_continuousOn hσ.1, fun x hx ↦ (g.2 _).trans (hσ.2 x hx)⟩
    have e₁ : G (σ y) = _ := h.sideMap_lift hs hσ hy'
    have e₂ : G (g • σ y) = _ := h.sideMap_lift hs hgσ hy'
    by_cases hg : g • A = A
    · rw [e₁, e₂]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [hinv g hg]
    · rw [e₁] at hz
      rw [e₂] at hz'
      exact absurd hz' (not_lt.2 (hsep g hg s hs σ hσ _ (fun u _ ↦ hw u) hw₁ hz))
  -- the subdivision and the level
  obtain ⟨K', hK', hsub, hmesh⟩ := exists_subdivision_bary_lt h.finite_K hη
  have hV : (⋃ t ∈ K'.faces, (t : Set E)).Finite := hK'.biUnion fun t _ ↦ t.finite_toSet
  let ψ : E → ℝ := fun v ↦ if hv : ∃ z, p z = ρ v ∧ |G z - c₀| < 3 * η then G hv.choose else 0
  obtain ⟨c, hc, hcψ⟩ : ∃ c ∈ Ioo (c₀ - η) (c₀ + η), c ∉ ψ '' ⋃ t ∈ K'.faces, (t : Set E) :=
    ((Ioo_infinite (by linarith : c₀ - η < c₀ + η)).sdiff (hV.image ψ)).nonempty
  let P : E → ℝ := fun v ↦ if ∃ z, p z = ρ v ∧ |G z - c₀| < 3 * η then ψ v - c else 1
  have hP : ∀ t ∈ K'.faces, ∀ v ∈ t, P v ≠ 0 := fun t ht v hv ↦ by
    simp only [P]
    split_ifs
    · exact sub_ne_zero.2 fun e ↦ hcψ ⟨v, mem_iUnion₂.2 ⟨t, ht, hv⟩, e⟩
    · exact one_ne_zero
  -- near the level the vertex map downstairs is the function less the level
  have hkey : ∀ z, |G z - c₀| < 2 * η → ∀ᶠ w in 𝓝 z,
      p w ∈ ρ '' K.space ∧ vertexMap K' P (coord (p w)) = G w - c := by
    intro z hz
    have hzo := hin (z := z) (by linarith)
    obtain ⟨s, hs, σ, hσ, y, hy, rfl⟩ := h.exists_lift_through
      (by_contra fun hzK ↦ hzo (mem_outside_of_notMem hzK))
    have hy' := openFace_subset_convexHull s hy
    obtain ⟨W, hW, hWl⟩ := h.exists_nhds_lift_through hs hσ hy
    obtain ⟨u₀, hu₀, hyu₀⟩ := exists_face_mem_openFace K'
      (hsub.1.symm ▸ openFace_subset_space hs hy : y ∈ K'.space)
    obtain ⟨U, hU, hyU, hUs⟩ := exists_star_nhds hK' hu₀ hyu₀
    have hnU : ∀ᶠ w in 𝓝 (σ y), coord (p w) ∈ U :=
      (h.continuous_coord.comp hp.continuous).continuousAt.preimage_mem_nhds (hU.mem_nhds (by
        rwa [Function.comp_apply, h.coord_lift (h.subset hs) hσ hy']))
    have hnK : ∀ᶠ w in 𝓝 (σ y), p w ∈ ρ '' K.space :=
      mem_of_superset (hp.continuous.continuousAt.preimage_mem_nhds
        (h.isClosed_outside.isOpen_compl.mem_nhds hzo))
        fun w hw ↦ by_contra fun hwK ↦ hw (mem_outside_of_notMem hwK)
    filter_upwards [hW, hnU, hnK] with w hwW hwU hwK
    refine ⟨hwK, ?_⟩
    obtain ⟨t₁, ht₁, hst₁, τ₁, hτ₁, hτ₁y, -, x, hx, rfl⟩ := hWl w hwW hwK
    have hx' := openFace_subset_convexHull t₁ hx
    rw [h.coord_lift (h.subset ht₁) hτ₁ hx'] at hwU ⊢
    obtain ⟨u, hu, hu₀u, hxu⟩ :=
      hUs x ⟨hsub.1.symm ▸ openFace_subset_space ht₁ hx, hwU⟩
    obtain ⟨t, ht, hut⟩ := hsub.2 u hu
    have hut' : convexHull ℝ (u : Set E) ⊆ convexHull ℝ (t : Set E) :=
      convexHull_min hut (convex_convexHull ℝ _)
    have hyu : y ∈ convexHull ℝ (u : Set E) :=
      convexHull_mono (Finset.coe_subset.2 hu₀u) (openFace_subset_convexHull u₀ hyu₀)
    obtain ⟨τ, hτ, hτy⟩ := h.exists_lift (h.subset ht) (hut' hyu) (hσ.2 y hy')
    have hxu' := openFace_subset_convexHull u hxu
    have e : τ₁ x = τ x := h.eqOn_lift hτ₁ (hτ.mono (face_subset_of_mem ht₁ ht hx (hut' hxu')))
      (convexHull_mono (Finset.coe_subset.2 hst₁) hy') (hτ₁y.trans hτy.symm) hx'
    have hlift : ∀ x' ∈ convexHull ℝ (t : Set E),
        G (τ x') = ∑ v ∈ t, bary K v x' * f (τ v) := fun x' hx'' ↦ h.sideMap_lift ht hτ hx''
    have hclose : ∀ v ∈ u, P v = G (τ v) - c := by
      intro v hv
      have hvu : v ∈ convexHull ℝ (u : Set E) := subset_convexHull ℝ _ hv
      have hd : |G (τ v) - G (σ y)| < η := by
        rw [← hτy, hlift v (hut' hvu), hlift y (hut' hyu), ← Finset.sum_sub_distrib]
        refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ ?_)) (hmesh u hu v hvu y hyu t ht)
        rw [← sub_mul, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.2 ⟨by linarith [(hf.mem_Icc (τ i)).1], (hf.mem_Icc (τ i)).2⟩)
      have hτv : |G (τ v) - c₀| < 3 * η := by
        linarith [abs_sub_le (G (τ v)) (G (σ y)) c₀]
      have hex : ∃ z, p z = ρ v ∧ |G z - c₀| < 3 * η :=
        ⟨τ v, hτ.2 v (hut' hvu), hτv⟩
      simp only [P, ψ, if_pos hex, dif_pos hex]
      rw [hone (hex.choose_spec.1.trans (hτ.2 v (hut' hvu)).symm) hex.choose_spec.2 hτv]
    obtain ⟨a, ha⟩ := exists_affine_interpolation (K.indep ht) fun v ↦ f (τ v)
    have hlin : ∀ x' ∈ convexHull ℝ (t : Set E), G (τ x') = a x' := fun x' hx'' ↦ by
      rw [hlift x' hx'', ← vertexMap_eq_affine ht hx'' ha, vertexMap_eq_sum ht hx'']
      rfl
    rw [e, hlin x (hut' hxu'),
      vertexMap_eq_affine (g := a - ContinuousAffineMap.const ℝ E c) hu hxu' fun v hv ↦ by
        rw [hclose v hv, hlin v (hut' (subset_convexHull ℝ _ hv))]
        simp]
    simp
  -- a large component of the level
  have hzero : ∀ {z}, G z - c = 0 → |G z - c₀| < 2 * η := fun {z} hz ↦ by
    rw [abs_lt]
    constructor <;> linarith [hc.1, hc.2]
  have hout : p ⁻¹' (𝓡∂ 3).boundary M ⊆ p ⁻¹' outside K ρ :=
    fun z hz hzi ↦ disjoint_left.1 h.interior_off_boundary hzi hz
  obtain ⟨H, hH, hHc, hHconn, hHsub, hHeq, -, hpos, hneg⟩ :=
    exists_large_component (h := fun z ↦ G z - c) (hG.sub continuous_const)
      ((h.isCompact_sideMap_mem_Icc hcut hf (show 3 / 8 ≤ c by linarith [hc.1])
        (show c ≤ 5 / 8 by linarith [hc.2])).of_isClosed_subset
        (isClosed_eq (hG.sub continuous_const) continuous_const) fun z hz ↦ by
          rw [mem_ofPred_eq, sub_eq_zero] at hz
          rw [mem_ofPred_eq, ← hGdef, hz, Icc_self, mem_singleton_iff])
      (fun z hz ↦ by
        have hzc : G z = c := sub_eq_zero.1 hz
        have hzK := (hkey z (hzero hz)).self_of_nhds.1
        filter_upwards [h.eventually_mem_component_sideMap hzK hzc,
          hkey z (hzero hz)] with w hw hw' hw0
        simpa only [sub_eq_zero, hGdef] using hw hw'.1 (sub_eq_zero.1 hw0))
      (B := p ⁻¹' (𝓡∂ 3).boundary M)
      (disjoint_left.2 fun z hz hz0 ↦ hin (z := z) (by linarith [hzero hz0])
        (closure_minimal hout (h.isClosed_outside.preimage hp.continuous) hz))
      (fun hcpt ↦ by
        obtain ⟨z, hz, hzb⟩ := h.exists_mem_boundary_of_isCompact_le hcut hf hns
          (c := c) (by linarith [hc.2]) (by simpa only [sub_nonneg] using hcpt)
        exact ⟨z, sub_nonneg.2 hz, hzb⟩)
      (fun hcpt ↦ by
        have hcut' : IsCut p K ρ (tetrahedra p K ρ \ A) := by
          refine ⟨sdiff_subset, hcut.finite.subset ?_, fun q hq q' hq' v hv v' hv' hvo hc ↦
            and_congr (iff_of_true hq hq') (hcut.mem_iff q hq q' hq' v hv v' hv' hvo hc).not⟩
          rintro t ⟨ht, q, hq, q', ⟨hq', hq'A⟩, htq, htq'⟩
          exact ⟨ht, q', by_contra fun h ↦ hq'A ⟨hq', h⟩, q, hq, htq', htq⟩
        have hneA : A.Nonempty :=
          nonempty_iff_ne_empty.2 fun e ↦ hns (by simp [IsSmall, e])
        have e := h.sideMap_sdiff hcut hf hneA hcut'
        obtain ⟨z, hz, hzb⟩ := h.exists_mem_boundary_of_isCompact_le hcut' hf.sdiff hns'
          (c := 1 - c) (by linarith [hc.1]) (by
            simpa only [e, sub_le_sub_iff_left, sub_nonpos] using hcpt)
        rw [e] at hz
        exact ⟨z, sub_nonpos.2 (by rw [hGdef]; linarith), hzb⟩)
  have hHz : ∀ {z}, H z = 0 → G z - c = 0 := fun {z} hz ↦ hHsub hz
  have hlift : ∀ {z}, H z = 0 → p z ∈ ρ '' K.space := fun {z} hz ↦
    (hkey z (hzero (hHz hz))).self_of_nhds.1
  have hρ : ∀ {z}, H z = 0 → ρ (coord (p z)) = p z := fun {z} hz ↦ by
    obtain ⟨x, hx, hxz⟩ := hlift hz
    rw [← hxz, h.coord_apply x (h.space_subset hx)]
  have hspace : K'.space = K.space := hsub.1
  refine ⟨K', P, coord '' (p '' {z | H z = 0}), H, hsub, hK', hspace ▸ h.manifold,
    hspace ▸ h.isPLMapOn.mono h.space_subset, hspace ▸ h.injOn.mono h.space_subset,
    hspace ▸ h.isOpen_interior, hspace ▸ h.interior_off_boundary, hP, ?_,
    (hHc.image hp.continuous).image h.continuous_coord,
    (hHconn.image _ hp.continuous.continuousOn).image _ h.continuous_coord.continuousOn, ?_, hH,
    hHc, hHconn, ?_, fun z hz ↦ ?_, hpos, hneg⟩
  · refine ⟨interior {x | x ∈ K'.space → vertexMap K' P x = 0 → x ∈ coord '' (p '' {z | H z = 0})},
      _root_.isOpen_interior, Subset.antisymm ?_ fun x hx ↦ interior_subset hx.1 hx.2.1 hx.2.2⟩
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨x₀, hx₀, hxz⟩ := hlift hz
    have hx₀eq : coord (p z) = x₀ := by rw [← hxz, h.coord_apply x₀ (h.space_subset hx₀)]
    refine ⟨?_, hspace.symm ▸ hx₀eq ▸ hx₀, ?_⟩
    · obtain ⟨e, hze, hpe⟩ := hp.isLocalHomeomorph z
      have hev : ∀ᶠ w in 𝓝 z, p w ∈ ρ '' K.space → G w - c = vertexMap K' P (coord (p w)) ∧
          H w = G w - c := by
        filter_upwards [hkey z (hzero (hHz hz)), hHeq z hz] with w hw hw' _
        exact ⟨hw.2.symm, hw'⟩
      have hnhds : ∀ᶠ m in 𝓝 (p z), m ∈ e.target ∧
          (p (e.symm m) ∈ ρ '' K.space → G (e.symm m) - c = vertexMap K' P (coord (p (e.symm m))) ∧
            H (e.symm m) = G (e.symm m) - c) := by
        rw [hpe]
        refine (e.open_target.eventually_mem (e.map_source hze)).and ?_
        rw [hpe] at hev
        exact (e.tendsto_symm hze).eventually hev
      rw [mem_interior_iff_mem_nhds, hx₀eq]
      have hpull := eventually_nhdsWithin_iff.1
        ((h.isPLMapOn.1.mono h.space_subset x₀ hx₀).eventually (hxz.symm ▸ hnhds))
      filter_upwards [hpull] with x hx hxK hx0
      rw [hspace] at hxK
      obtain ⟨hxt, himp⟩ := hx hxK
      have hpw : p (e.symm (ρ x)) = ρ x := by rw [hpe]; exact e.right_inv hxt
      obtain ⟨h₁, h₂⟩ := himp (by rw [hpw]; exact mem_image_of_mem ρ hxK)
      rw [hpw, h.coord_apply x (h.space_subset hxK), hx0] at h₁
      exact ⟨p (e.symm (ρ x)), mem_image_of_mem p (h₂.trans h₁), by
        rw [hpw, h.coord_apply x (h.space_subset hxK)]⟩
    · rw [(hkey z (hzero (hHz hz))).self_of_nhds.2, hHz hz]
  · rw [disjoint_left, hspace]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hb
    have hzo := hin (z := z) (by linarith [hzero (hHz hz)])
    obtain ⟨x, ⟨hx, hxb⟩, hxz⟩ := notMem_compl_iff.1 hzo
    rw [← hxz, h.coord_apply x (h.space_subset hx)] at hb
    exact hxb hb
  · ext m
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, mem_image_of_mem coord (mem_image_of_mem p hz), hρ hz⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
      exact ⟨z, hz, (hρ hz).symm⟩
  · filter_upwards [hkey z (hzero (hHz hz)), hHeq z hz] with w hw hw' x hx hxw
    rw [hw', ← hw.2, ← hxw, h.coord_apply x (h.space_subset (hspace ▸ hx))]

end Canon.SphereTheorem
