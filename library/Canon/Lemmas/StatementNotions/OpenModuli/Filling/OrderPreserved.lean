/-
Lifts of orientation-preserving homeomorphisms of surfaces with boundary keep the cyclic order.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.InteriorCover
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.TopManifold.Basic

/-!
# Orientation-preserving homeomorphisms and the cyclic order of the cusps

Let `q : E → W` be a local homeomorphism from a connected space to an oriented surface with
boundary, and let `d` draw `E` in the plane. The part of `E` over the interior of `W` is open and
connected, and so is its drawing `V`. The map `V → W` has one local sign on `V`, so a map of `E`
over an orientation-preserving homeomorphism of `W` is drawn as an orientation-preserving map.

## Main results

* `StatementNotions.OpenModuli.exists_localSign_iff`: local signs in the drawing and on the surface.
* `StatementNotions.OpenModuli.localSign_lift_eq`: such a map keeps the local signs in the drawing.
* `StatementNotions.OpenModuli.sbtw_map_iff_of_homeomorphPreserves`: it keeps the cyclic order of the
  cusps of a triangulated surface.
-/

open Set Filter Topology Function Manifold
open scoped Manifold ComplexConjugate

noncomputable section

namespace StatementNotions.OpenModuli

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W] {E : Type*}
  {q : E → W}

/-- A map to `W` as a map to the complement of no points. -/
private def toCompl (q : E → W) (e : E) : ↥(((∅ : Finset W) : Set W)ᶜ) := ⟨q e, by simp⟩

private theorem preimage_interior_eq :
    q ⁻¹' (𝓡∂ 2).interior W = {x | (toCompl q x : W) ∈ TopManifold.manifoldInterior 2 W} := by
  ext x
  have h : q x ∈ TopManifold.boundary 2 W ↔ (𝓡∂ 2).IsBoundaryPoint (q x) := by
    rw [TopManifold.boundary_eq_modelBoundary]
    rfl
  show (𝓡∂ 2).IsInteriorPoint (q x) ↔ _
  rw [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  exact ⟨fun hx _ hb => hx (h.1 hb), fun hx hb => hx (h.2 hb)⟩

variable [TopologicalSpace E] {d : E → ℂ}

omit [ChartedSpace (EuclideanHalfSpace 2) W] in
private theorem isLocalHomeomorph_toCompl (hq : IsLocalHomeomorph q) :
    IsLocalHomeomorph (toCompl q) :=
  IsLocalHomeomorph.of_comp (g := Subtype.val) hq
    (IsOpen.isOpenEmbedding_subtypeVal (by simp)).isLocalHomeomorph (hq.continuous.subtype_mk _)

variable [T2Space W] [SecondCountableTopology W]

private theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 2 W :=
  TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2
    ⟨inferInstance, inferInstance, ⟨inferInstance⟩⟩

/-- The points over the interior form a connected set. -/
theorem isPreconnected_preimage_interior [PreconnectedSpace E] (hq : IsLocalHomeomorph q) :
    IsPreconnected (q ⁻¹' (𝓡∂ 2).interior W) := by
  rw [preimage_interior_eq]
  exact GarsideBaxter.DonaldsonThomas.isPreconnected_over_interior isTopologicalManifold
    (isLocalHomeomorph_toCompl hq)

/-- An open set of points over the interior is drawn as an open set. -/
private theorem isOpen_image_drawing (hq : IsLocalHomeomorph q) (hd : Continuous d)
    (hdi : Injective d) {O : Set E} (hO : IsOpen O) (hOI : O ⊆ q ⁻¹' (𝓡∂ 2).interior W) :
    IsOpen (d '' O) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨e, he, rfl⟩
  obtain ⟨σ, heσ, -⟩ := GarsideBaxter.DonaldsonThomas.exists_parametrisation isTopologicalManifold
    (isLocalHomeomorph_toCompl hq) (preimage_interior_eq.le (hOI he))
  have hS : IsOpen (σ.source ∩ σ ⁻¹' O) := σ.isOpen_inter_preimage hO
  have himg := Complex.isOpen_image_of_continuousOn_of_injOn hS
    (hd.comp_continuousOn (σ.continuousOn.mono inter_subset_left))
    fun x hx y hy hxy => σ.injOn hx.1 hy.1 (hdi hxy)
  refine mem_of_superset (himg.mem_nhds ⟨σ.symm e, ⟨σ.map_target heσ, ?_⟩, ?_⟩) ?_
  · rwa [mem_preimage, σ.right_inv heσ]
  · rw [Function.comp_apply, σ.right_inv heσ]
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_image_of_mem d hx.2

/-- The plane as the model of the local signs. -/
private def plane : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
  Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv

variable [IsManifold (𝓡∂ 2) 1 W]

omit [T2Space W] [SecondCountableTopology W] in
private theorem isOpen_preimage_interior (hq : IsLocalHomeomorph q) :
    IsOpen (q ⁻¹' (𝓡∂ 2).interior W) :=
  ((𝓡∂ 2).isOpen_interior (n := 1) one_ne_zero).preimage hq.continuous

/-- The inverse of a drawing is continuous on the drawing of the points over the interior. -/
private theorem continuousOn_invFun_drawing [Nonempty E] (hq : IsLocalHomeomorph q)
    (hd : Continuous d) (hdi : Injective d) :
    ContinuousOn (invFun d) (d '' (q ⁻¹' (𝓡∂ 2).interior W)) := by
  have hinv : ∀ x, invFun d (d x) = x := leftInverse_invFun hdi
  have hJ := isOpen_preimage_interior (W := W) hq
  rw [continuousOn_open_iff (isOpen_image_drawing hq hd hdi hJ subset_rfl)]
  intro O hO
  have e : d '' (q ⁻¹' (𝓡∂ 2).interior W) ∩ invFun d ⁻¹' O =
      d '' (O ∩ q ⁻¹' (𝓡∂ 2).interior W) := by
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hzO⟩
      rw [mem_preimage, hinv] at hzO
      exact mem_image_of_mem d ⟨hzO, hx⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem d hx.2, by rw [mem_preimage, hinv]; exact hx.1⟩
  rw [e]
  exact isOpen_image_drawing hq hd hdi (hO.inter hJ) inter_subset_right

/-- Near a point of the drawing the map to the surface is injective. -/
private theorem exists_injOn_drawing [Nonempty E] (hq : IsLocalHomeomorph q) (hd : Continuous d)
    (hdi : Injective d) {z : ℂ} (hz : z ∈ d '' (q ⁻¹' (𝓡∂ 2).interior W)) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U ∧ plane.symm z ∈ U ∧
      MapsTo plane U (d '' (q ⁻¹' (𝓡∂ 2).interior W)) ∧
      ContinuousOn (fun w => q (invFun d (plane w))) U ∧
      InjOn (fun w => q (invFun d (plane w))) U := by
  have hinv : ∀ x, invFun d (d x) = x := leftInverse_invFun hdi
  have hc := continuousOn_invFun_drawing (W := W) hq hd hdi
  obtain ⟨Q, hQ, hQq⟩ := hq (invFun d z)
  have hV := isOpen_image_drawing hq hd hdi (isOpen_preimage_interior (W := W) hq) subset_rfl
  have hQi : ∀ x ∈ Q.source, ∀ y ∈ Q.source, q x = q y → x = y := fun x hx y hy h =>
    Q.injOn hx hy (by rwa [← hQq])
  refine ⟨plane ⁻¹' (d '' (q ⁻¹' (𝓡∂ 2).interior W) ∩ invFun d ⁻¹' Q.source),
    (hc.isOpen_inter_preimage hV Q.open_source).preimage plane.continuous, ?_, fun w hw => hw.1,
    hq.continuous.comp_continuousOn (hc.comp plane.continuous.continuousOn fun w hw => hw.1), ?_⟩
  · rw [mem_preimage, plane.apply_symm_apply]
    exact ⟨hz, hQ⟩
  · intro w hw w' hw' h
    have h1 := hQi _ hw.2 _ hw'.2 h
    obtain ⟨⟨x, -, hx⟩, -⟩ := hw
    obtain ⟨⟨x', -, hx'⟩, -⟩ := hw'
    rw [← hx, ← hx', hinv, hinv] at h1
    exact plane.injective (by rw [← hx, ← hx', h1])

variable [PreconnectedSpace E] {Ψ : E ≃ₜ E} {φ : W ≃ₜ W} {o : Manifold.Orientation (𝓡∂ 2) W}

/-- The map from the drawing to the surface has one local sign. -/
private theorem exists_hasLocalSign [Nonempty E] (o : Manifold.Orientation (𝓡∂ 2) W)
    (hq : IsLocalHomeomorph q) (hd : Continuous d) (hdi : Injective d) :
    ∃ s, ∀ z ∈ d '' (q ⁻¹' (𝓡∂ 2).interior W),
      o.HasLocalSign (fun w => q (invFun d (plane w))) (plane.symm z) s := by
  set V := d '' (q ⁻¹' (𝓡∂ 2).interior W) with hVdef
  set f : EuclideanSpace ℝ (Fin 2) → W := fun w => q (invFun d (plane w)) with hf
  have hVc : IsPreconnected V :=
    (isPreconnected_preimage_interior hq).image d hd.continuousOn
  have hopen : ∀ s, IsOpen {z | z ∈ V ∧ o.HasLocalSign f (plane.symm z) s} := fun s =>
    isOpen_iff_mem_nhds.2 fun z ⟨hz, hs⟩ => by
      obtain ⟨U, hU, hzU, hUV, hUc, hUi⟩ := exists_injOn_drawing hq hd hdi hz
      have h1 := (hs.eventually hU hUc hUi hzU).and (hU.eventually_mem hzU)
      filter_upwards [plane.symm.continuous.continuousAt.eventually h1] with w hw
      exact ⟨plane.apply_symm_apply w ▸ hUV hw.2, hw.1⟩
  rcases V.eq_empty_or_nonempty with h0 | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => absurd hz (h0 ▸ notMem_empty z)⟩
  have hcov : ∀ z ∈ V, ∃ s, o.HasLocalSign f (plane.symm z) s := fun z hz => by
    obtain ⟨U, hU, hzU, -, hUc, hUi⟩ := exists_injOn_drawing hq hd hdi hz
    exact Orientation.exists_hasLocalSign le_rfl o hU hUc hUi hzU
  obtain ⟨s, hs⟩ := hcov z₀ hz₀
  refine ⟨s, fun z hz => (hVc.subset_left_of_subset_union (hopen s)
    (isOpen_iUnion fun s' : {s' // s' ≠ s} => hopen s') ?_ (fun w hw => ?_) ⟨z₀, hz₀, hz₀, hs⟩
    hz).2⟩
  · rw [disjoint_left]
    rintro w ⟨hw, h⟩ hw'
    obtain ⟨⟨s', hs'⟩, -, h'⟩ := mem_iUnion.1 hw'
    obtain ⟨U, hU, hwU, -, hUc, hUi⟩ := exists_injOn_drawing hq hd hdi hw
    exact hs' (h'.unique hU hUc hUi hwU h)
  · obtain ⟨s', hs'⟩ := hcov w hw
    by_cases h : s' = s
    · exact Or.inl ⟨hw, h ▸ hs'⟩
    · exact Or.inr (mem_iUnion.2 ⟨⟨s', h⟩, hw, hs'⟩)

/-- **Local signs in a drawing.** A parametrisation of the cover preserves orientation in a drawing
in the plane if and only if its projection to the surface has a certain local sign. -/
theorem exists_localSign_iff (o : Manifold.Orientation (𝓡∂ 2) W) (hq : IsLocalHomeomorph q)
    (hd : Continuous d) (hdi : Injective d) :
    ∃ s : ℤ, ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
      (Complex.localSign (fun z => d (g z)) w = 1 ↔
        o.HasLocalSign (fun y => q (g (planeToComplex y))) (planeToComplex.symm w) s) := by
  rcases isEmpty_or_nonempty E with h0 | h0
  · exact ⟨0, fun g => (h0.false (g 0)).elim⟩
  have hinv : ∀ x, invFun d (d x) = x := leftInverse_invFun hdi
  obtain ⟨s, hs⟩ := exists_hasLocalSign o hq hd hdi
  set f : EuclideanSpace ℝ (Fin 2) → W := fun w => q (invFun d (plane w)) with hf
  refine ⟨s, fun g U hU hgc hgi w hw => ?_⟩
  set V := d '' (q ⁻¹' (𝓡∂ 2).interior W) with hV
  have hgw : d (g w) ∈ V := mem_image_of_mem d (preimage_interior_eq.ge
    (GarsideBaxter.DonaldsonThomas.apply_mem_manifoldInterior (isLocalHomeomorph_toCompl hq) hd hdi
      hU hgc hgi hw))
  have hfg : f ∘ (plane.symm ∘ (fun z => d (g z)) ∘ plane) = fun y => q (g (planeToComplex y)) :=
    funext fun y => by
      show q (invFun d (plane (plane.symm (d (g (plane y)))))) = _
      rw [plane.apply_symm_apply, hinv]
      rfl
  have hdg : ContinuousOn (fun z => d (g z)) U := hd.comp_continuousOn hgc
  have hdgi : InjOn (fun z => d (g z)) U := fun x hx y hy h => hgi hx hy (hdi h)
  rcases Complex.isOrientationPreservingAt_or_conj hU hdg hdgi hw with hop | hrev
  · have h1 : o.HasLocalSign f ((plane.symm ∘ (fun z => d (g z)) ∘ plane) (plane.symm w)) s := by
      simpa using hs _ hgw
    exact iff_of_true (if_pos hop)
      (hfg ▸ h1.comp_isOrientationPreservingAt (hop.conj plane.symm))
  -- the sign, read through the reversing change of the drawing
  refine iff_of_false (fun h => ?_) fun h => ?_
  · have h1 : IsOrientationPreservingAt (fun z => d (g z)) w := by
      by_contra h1
      rw [Complex.localSign, if_neg h1] at h
      norm_num at h
    exact Complex.not_isOrientationPreservingAt_conj h1 hrev
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    plane.trans (Complex.conjCLE.trans plane.symm)
  have hL : LinearMap.det L.toLinearEquiv.toLinearMap < 0 := by
    have h := LinearMap.det_conj (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ)
      plane.symm.toLinearEquiv
    rw [Complex.det_conjLIE] at h
    exact (show LinearMap.det L.toLinearEquiv.toLinearMap = -1 from h) ▸ neg_one_lt_zero
  have h2 : o.HasLocalSign (fun w => f (L w + 0)) (plane.symm (conj (d (g w)))) (-1 * s) := by
    refine Orientation.HasLocalSign.comp_linear_add L 0 (Or.inr ⟨rfl, hL⟩) ?_
    simpa [L] using hs _ hgw
  have h3 := (show o.HasLocalSign (fun w => f (L w + 0))
      ((plane.symm ∘ (fun z => conj (d (g z))) ∘ plane) (plane.symm w)) (-1 * s) by
    simpa using h2).comp_isOrientationPreservingAt (hrev.conj plane.symm)
  have h4 : (fun w => f (L w + 0)) ∘ (plane.symm ∘ (fun z => conj (d (g z))) ∘ plane) =
      fun y => q (g (planeToComplex y)) := by
    rw [← hfg]
    exact funext fun w => by simp [L]
  have h5 : o.HasLocalSign (fun y => q (g (planeToComplex y))) (planeToComplex.symm w) (-1 * s) :=
    h4 ▸ h3
  obtain ⟨Q, hQ, hQq⟩ := hq (g w)
  have h6 : s = -1 * s := h.unique (U := planeToComplex ⁻¹' (U ∩ g ⁻¹' Q.source))
    ((hgc.isOpen_inter_preimage hU Q.open_source).preimage planeToComplex.continuous)
    (hq.continuous.comp_continuousOn (hgc.comp planeToComplex.continuous.continuousOn
      fun y hy => hy.1))
    (fun x hx y hy hxy => planeToComplex.injective (hgi hx.1 hy.1 (Q.injOn hx.2 hy.2 (by
      rwa [← hQq]))))
    (by rw [mem_preimage, planeToComplex.apply_symm_apply]; exact ⟨hw, hQ⟩) h5
  rcases h.eq_one_or_neg_one with rfl | rfl <;> norm_num at h6

/-- A map over a homeomorphism of the surface that preserves the orientation keeps the local signs
of parametrisations in a drawing of the cover in the plane. -/
theorem localSign_lift_eq (hφ : o.HomeomorphPreserves o φ) (hq : IsLocalHomeomorph q)
    (hd : Continuous d) (hdi : Injective d) (hΨ : ∀ e, q (Ψ e) = φ (q e)) {g : ℂ → E} {U : Set ℂ}
    (hU : IsOpen U) (hgc : ContinuousOn g U) (hgi : InjOn g U) {w : ℂ} (hw : w ∈ U) :
    Complex.localSign (fun z => d (Ψ (g z))) w = Complex.localSign (fun z => d (g z)) w := by
  obtain ⟨s, hs⟩ := exists_localSign_iff o hq hd hdi
  -- near the point the projection is injective
  obtain ⟨Q, hQ, hQq⟩ := hq (g w)
  set F : EuclideanSpace ℝ (Fin 2) → W := fun y => q (g (planeToComplex y)) with hF
  set U' : Set (EuclideanSpace ℝ (Fin 2)) := planeToComplex ⁻¹' (U ∩ g ⁻¹' Q.source)
  have hU' : IsOpen U' :=
    (hgc.isOpen_inter_preimage hU Q.open_source).preimage planeToComplex.continuous
  have hFc : ContinuousOn F U' := hq.continuous.comp_continuousOn
    (hgc.comp planeToComplex.continuous.continuousOn fun y hy => hy.1)
  have hFi : InjOn F U' := fun x hx y hy hxy => planeToComplex.injective
    (hgi hx.1 hy.1 (Q.injOn hx.2 hy.2 (by rwa [← hQq])))
  have hwU' : planeToComplex.symm w ∈ U' := by
    rw [mem_preimage, planeToComplex.apply_symm_apply]
    exact ⟨hw, hQ⟩
  obtain ⟨s', hs'⟩ := Orientation.exists_hasLocalSign le_rfl o hU' hFc hFi hwU'
  have hint : (𝓡∂ 2).IsInteriorPoint (F (planeToComplex.symm w)) := by
    show (𝓡∂ 2).IsInteriorPoint (q (g (planeToComplex (planeToComplex.symm w))))
    rw [planeToComplex.apply_symm_apply]
    exact preimage_interior_eq.ge (GarsideBaxter.DonaldsonThomas.apply_mem_manifoldInterior
      (isLocalHomeomorph_toCompl hq) hd hdi hU hgc hgi hw)
  have hφs := hs'.comp_homeomorphPreserves (hFc.continuousAt (hU'.mem_nhds hwU')) hint hφ
  have key : Complex.localSign (fun z => d (Ψ (g z))) w = 1 ↔
      Complex.localSign (fun z => d (g z)) w = 1 := by
    rw [hs (fun z => Ψ (g z)) U hU (Ψ.continuous.comp_continuousOn hgc)
      (Ψ.injective.comp_injOn hgi) w hw, hs g U hU hgc hgi w hw]
    have h1 : (fun y => q (Ψ (g (planeToComplex y)))) = φ ∘ F := funext fun y => hΨ _
    rw [h1]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (h.unique hU' (φ.continuous.comp_continuousOn hFc) (φ.injective.comp_injOn hFi) hwU'
        hφs) ▸ hs'
    · exact (h.unique hU' hFc hFi hwU' hs') ▸ hφs
  unfold Complex.localSign at key ⊢
  split_ifs at key ⊢ <;> simp_all

omit [PreconnectedSpace E] in
/-- **A lift of an orientation-preserving homeomorphism of a surface with boundary preserves the
cyclic order of the cusps.** -/
theorem sbtw_map_iff_of_homeomorphPreserves {P : Set W} (hP : IsClosed P) {G C ι : Type*} [Group G]
    [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
    {p : E → {x : W // x ∉ P}} {cusp : C → Filter E}
    (T : FareySet.IdealTriangulation G p cusp ι) (hφ : o.HomeomorphPreserves o φ)
    (hΨ : ∀ e, (p (Ψ e) : W) = φ (p e)) {Φ : Equiv.Perm C}
    (hΦ : ∀ c, Filter.map Ψ (cusp c) = cusp (Φ c)) (a b c : C) :
    sbtw (Φ a) (Φ b) (Φ c) ↔ sbtw a b c := by
  obtain ⟨d, θ, hd, hdi, hlt, hlim, hθ⟩ := T.exists_disc
  exact FareySet.IdealTriangulation.sbtw_map_iff_of_localSign T hd hdi hlt hlim hθ hΦ
    (fun _ _ hU hgc hgi _ hw => localSign_lift_eq hφ
      (hP.isOpen_compl.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
        T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph) hd hdi hΨ hU hgc hgi hw) a b c

end StatementNotions.OpenModuli
