/-
Components of a marked surface that are spheres with at most one marked point.
-/
import Mathlib.Geometry.Manifold.Instances.Sphere
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.MarkedSurface.Basis.SubIrreducible
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.MarkedSurface.GeneralPosition.Open
import Canon.Lemmas.MarkedSurface.RoundCircle

/-!
# Spheres with at most one marked point in a marked surface

A connected component of a marked surface that is a sphere with at most one marked point carries
no irreducible diagram: a curve of a diagram without crossings on it is a Jordan curve, which
bounds a disc with at most one marked point.  So an ambient isotopy between two irreducible
diagrams can be replaced by one that does not move such components.

## Main statements

* `MarkedSurface.exists_isEmbedding_onePoint`: a subset that is a sphere, seen from one of its
  points.
* `MarkedSurface.IsIrreducible.disjoint_connectedComponent`: an irreducible diagram misses the
  spheres with at most one marked point.
* `MarkedSurface.exists_isLoopRemoval_pair`: on a sphere with exactly one marked point there is a
  loop that bounds a disc without marked points and also a disc with one marked point.
* `MarkedSurface.AmbientIsotopic.of_disjoint`: an isotopy between subsets off an open and closed
  set can be stopped on that set.
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- A subset of a space that is a sphere is the image of an embedding of `ℂ ∪ {∞}` which sends
`∞` to a given point of it. -/
theorem exists_isEmbedding_onePoint {C : Set S}
    (g : C ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {q : S} (hq : q ∈ C) :
    ∃ ψ : OnePoint ℂ → S, IsEmbedding ψ ∧ range ψ = C ∧ ψ OnePoint.infty = q := by
  have hfin : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  set v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := g ⟨q, hq⟩ with hv
  have hs : IsOpenEmbedding (stereographic' 2 v).symm :=
    (stereographic' 2 v).symm.isOpenEmbedding (stereographic'_target v)
  have hf : IsEmbedding ((stereographic' 2 v).symm ∘ Complex.orthonormalBasisOneI.repr) :=
    hs.isEmbedding.comp Complex.orthonormalBasisOneI.repr.toHomeomorph.isEmbedding
  have hr : range ((stereographic' 2 v).symm ∘ Complex.orthonormalBasisOneI.repr) = {v}ᶜ := by
    rw [Complex.orthonormalBasisOneI.repr.surjective.range_comp, ← image_univ,
      ← stereographic'_target (n := 2) v, ← stereographic'_source (n := 2) v]
    exact (stereographic' 2 v).symm_image_target_eq_source
  let e := OnePoint.equivOfIsEmbeddingOfRangeEq v _ hf hr
  refine ⟨fun x => g.symm (e x), IsEmbedding.subtypeVal.comp (e.trans g.symm).isEmbedding, ?_, ?_⟩
  · change range (Subtype.val ∘ (e.trans g.symm)) = C
    rw [(e.trans g.symm).surjective.range_comp, Subtype.range_coe]
  · change ((g.symm v : C) : S) = q
    rw [hv, g.symm_apply_apply]

/-- A closed disc of the plane and the part of the sphere outside it are two discs with the same
boundary circle on every subset of a space that is a sphere. -/
theorem exists_isDisk_pair {ψ : OnePoint ℂ → S} (hψ : IsEmbedding ψ) :
    IsDisk ((fun z : ℂ => ψ z) '' closedBall 0 1) ((fun z : ℂ => ψ z) '' sphere 0 1) ∧
      IsDisk (range ψ \ (fun z : ℂ => ψ z) '' ball 0 1) ((fun z : ℂ => ψ z) '' sphere 0 1) := by
  have hcoe : IsEmbedding fun z : closedBall (0 : ℂ) 1 => ((z : ℂ) : OnePoint ℂ) :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal
  constructor
  · refine ⟨fun z => ψ (z : ℂ), hψ.comp hcoe, ?_, ?_⟩
    · ext x
      simp
    · ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, by simpa using hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, sphere_subset_closedBall hz⟩, by simpa using hz, rfl⟩
  · refine ⟨fun z => ψ (sphereInv (z : ℂ)), hψ.comp (sphereInv.isEmbedding.comp hcoe), ?_, ?_⟩
    · ext x
      constructor
      · rintro ⟨z, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        rintro ⟨w, hw, hwz⟩
        have h1 := hψ.injective hwz
        by_cases hz : (z : ℂ) = 0
        · rw [hz, sphereInv_zero] at h1
          exact OnePoint.coe_ne_infty w h1
        · rw [sphereInv_coe hz, OnePoint.coe_eq_coe] at h1
          rw [h1, mem_ball_zero_iff, norm_inv] at hw
          have h2 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
          have h3 : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz
          exact absurd hw (not_lt.2 ((one_le_inv₀ h3).2 h2))
      · rintro ⟨⟨y, rfl⟩, hy⟩
        induction y using OnePoint.rec with
        | infty => exact ⟨⟨0, by simp⟩, congrArg ψ sphereInv_zero⟩
        | coe w =>
          have hw : 1 ≤ ‖w‖ := by
            by_contra h
            exact hy ⟨w, by simpa using h, rfl⟩
          have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hw)
          refine ⟨⟨w⁻¹, ?_⟩, ?_⟩
          · rw [mem_closedBall_zero_iff, norm_inv]
            exact inv_le_one_of_one_le₀ hw
          · change ψ (sphereInv ((w⁻¹ : ℂ) : OnePoint ℂ)) = ψ w
            rw [sphereInv_coe (inv_ne_zero hw0), inv_inv]
    · ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz1 : ‖(z : ℂ)‖ = 1 := hz
        have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (by rw [hz1]; exact zero_lt_one)
        refine ⟨(z : ℂ)⁻¹, ?_, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_inv, hz1, inv_one]
        · exact congrArg ψ (sphereInv_coe hz0).symm
      · rintro ⟨w, hw, rfl⟩
        have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
        have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw1]; exact zero_lt_one)
        have hi : ‖w⁻¹‖ = 1 := by rw [norm_inv, hw1, inv_one]
        refine ⟨⟨w⁻¹, mem_closedBall_zero_iff.2 hi.le⟩, hi, ?_⟩
        change ψ (sphereInv ((w⁻¹ : ℂ) : OnePoint ℂ)) = ψ w
        rw [sphereInv_coe (inv_ne_zero hw0), inv_inv]

/-- The image of the unit circle under an open embedding of the plane is a line in a planar chart
at each of its points. -/
theorem planarAt_image_unit_circle {φ : ℂ → S} (hφ : IsOpenEmbedding φ) {x : S}
    (hx : x ∈ φ '' sphere 0 1) : PlanarAt (φ '' sphere 0 1) x {z | z.im = 0} := by
  obtain ⟨w, hw, rfl⟩ := hx
  rw [← setOf_norm_eq_one] at hw ⊢
  obtain ⟨e, hwe, he0, heK⟩ := exists_chart_unit_circle hw
  rw [image_inter_source_eq_iff] at heK
  have hright : ∀ y ∈ range φ, φ ((hφ.toOpenPartialHomeomorph φ).symm y) = y := fun y hy =>
    (hφ.toOpenPartialHomeomorph φ).right_inv (by simpa using hy)
  have hleft : ∀ z, (hφ.toOpenPartialHomeomorph φ).symm (φ z) = z := fun z =>
    (hφ.toOpenPartialHomeomorph φ).left_inv (by simp)
  refine ⟨(hφ.toOpenPartialHomeomorph φ).symm.trans e, ?_, ?_, ?_⟩
  · simpa [OpenPartialHomeomorph.trans_source, hleft] using hwe
  · change e ((hφ.toOpenPartialHomeomorph φ).symm (φ w)) = 0
    rw [hleft, he0]
  · rw [image_inter_source_eq_iff]
    intro y hy
    have hy' : y ∈ range φ ∧ (hφ.toOpenPartialHomeomorph φ).symm y ∈ e.source := by
      simpa [OpenPartialHomeomorph.trans_source] using hy
    obtain ⟨⟨z, rfl⟩, hz⟩ := hy'
    rw [hleft] at hz
    change _ ↔ e ((hφ.toOpenPartialHomeomorph φ).symm (φ z)) ∈ _
    rw [hleft, ← heK z hz, hφ.injective.mem_set_image]

/-- An ambient isotopy between two subsets that miss an open and closed set `U` can be stopped on
`U`: it can be chosen to fix the points of `U` as well. -/
theorem AmbientIsotopic.of_disjoint {M M' U K K' : Set S} (h : AmbientIsotopic M K K')
    (hU : IsClopen U) (hK : Disjoint K U) (hM : M' ⊆ M ∪ U) : AmbientIsotopic M' K K' := by
  classical
  obtain ⟨H, hH, h0, hfix, rfl⟩ := h
  -- the isotopy maps `U` to itself
  have hmem : ∀ t x, H t x ∈ U ↔ x ∈ U := by
    intro t x
    have hc : Continuous fun s : unitInterval => H s x := hH.comp (Continuous.prodMk_left x)
    have h1 : IsClopen {s : unitInterval | H s x ∈ U} := hU.preimage hc
    rcases isClopen_iff.1 h1 with h2 | h2
    · have h3 : ∀ s : unitInterval, H s x ∉ U := fun s hs => by
        have : s ∈ {s : unitInterval | H s x ∈ U} := hs
        rw [h2] at this
        exact this
      refine iff_of_false (h3 t) fun hx => h3 0 ?_
      rw [h0]
      exact hx
    · have h3 : ∀ s : unitInterval, H s x ∈ U := fun s => by
        have : s ∈ {s : unitInterval | H s x ∈ U} := h2 ▸ mem_univ s
        exact this
      refine iff_of_true (h3 t) ?_
      have := h3 0
      rw [h0] at this
      exact this
  have hmem' : ∀ t x, (H t).symm x ∈ U ↔ x ∈ U := fun t x => by
    rw [← hmem t, (H t).apply_symm_apply]
  have hfront : ∀ x ∈ frontier U, False := fun x hx => by
    rw [hU.frontier_eq] at hx
    exact hx
  let G : unitInterval → S ≃ₜ S := fun t =>
    { toFun := U.piecewise id (H t)
      invFun := U.piecewise id (H t).symm
      left_inv := fun x => by
        by_cases hx : x ∈ U
        · simp [hx]
        · have h1 : H t x ∉ U := fun h => hx ((hmem t x).1 h)
          simp [hx, h1]
      right_inv := fun x => by
        by_cases hx : x ∈ U
        · simp [hx]
        · have h1 : (H t).symm x ∉ U := fun h => hx ((hmem' t x).1 h)
          simp [hx, h1]
      continuous_toFun := continuous_id.piecewise (fun x hx => (hfront x hx).elim) (H t).continuous
      continuous_invFun :=
        continuous_id.piecewise (fun x hx => (hfront x hx).elim) (H t).symm.continuous }
  have hG : ∀ t x, G t x = U.piecewise id (H t) x := fun _ _ => rfl
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · have h1 : (fun x : unitInterval × S => G x.1 x.2) =
        (Prod.snd ⁻¹' U).piecewise (fun x => x.2) fun x => H x.1 x.2 := by
      funext x
      by_cases hx : x.2 ∈ U
      · simp [hG, hx]
      · simp [hG, hx]
    rw [h1]
    refine continuous_snd.piecewise (fun x hx => ?_) hH
    rw [(hU.preimage continuous_snd).frontier_eq] at hx
    exact hx.elim
  · ext x
    by_cases hx : x ∈ U
    · simp [hG, hx]
    · simp [hG, hx, h0]
  · intro t x hx
    by_cases hxU : x ∈ U
    · simp [hG, hxU]
    · simp [hG, hxU, hfix t x ((hM hx).resolve_right hxU)]
  · refine image_congr fun x hx => ?_
    have hxU : x ∉ U := fun h => Set.disjoint_left.1 hK hx h
    simp [hG, hxU]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [T2Space S] [SecondCountableTopology S] [ChartedSpace H S]
  [IsManifold I ∞ S] {M : Set S}

/-- **A sphere with at most one marked point carries no irreducible diagram.**  An irreducible
diagram on a marked surface misses every connected component that is a sphere with at most one
marked point: each curve on such a component is a Jordan curve, which bounds a disc with at most
one marked point. -/
theorem IsIrreducible.disjoint_connectedComponent (hSM : IsMarkedSurface I S M) {K : Set S}
    (hK : IsIrreducible M K) {x : S}
    (hx : Nonempty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hxM : (connectedComponent x ∩ M).Subsingleton) : Disjoint K (connectedComponent x) := by
  have hloc : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
  have hopen : IsOpen (connectedComponent x) := isOpen_connectedComponent
  rw [Set.disjoint_left]
  intro y hyK hyx
  obtain ⟨g⟩ := hx
  -- a point of the component off the diagram
  obtain ⟨q, hqx, hqK⟩ : ∃ q ∈ connectedComponent x, q ∉ K := by
    by_contra! h
    have h1 : connectedComponent x ⊆ interior K := interior_maximal h hopen
    rw [hK.1.interior_eq_empty] at h1
    exact h1 mem_connectedComponent
  obtain ⟨ψ, hψ, hψr, hψq⟩ := exists_isEmbedding_onePoint g hqx
  -- the curve through the given point
  have hc : ∀ p, ¬ IsCrossing M K p := fun p hp => (hK.2.1 p hp.1 hp.2.1).not_cross hp.2.2
  obtain ⟨𝒞, -, hU, -, hmem⟩ := hK.1.exists_finite_curves hc
  obtain ⟨Z, hZ, hyZ⟩ : ∃ Z ∈ 𝒞, y ∈ Z := by
    rw [← hU] at hyK
    exact hyK
  obtain ⟨-, hZconn, hZcl, hZJ⟩ := hmem Z hZ
  have hZK : Z ⊆ K := hU ▸ subset_sUnion_of_mem hZ
  have hZx : Z ⊆ connectedComponent x := by
    rw [connectedComponent_eq hyx]
    exact (hZconn.isPreconnected.subset_closure sdiff_subset hZcl).subset_connectedComponent hyZ
  obtain ⟨γ, hγ, hinj, rfl⟩ := hZJ (hxM.anti (inter_subset_inter_left M hZx))
  -- in the plane it is a Jordan curve, and it bounds a disc
  have hpre : ∀ t, ∃ z : ℂ, ψ z = γ t := by
    intro t
    obtain ⟨w, hw⟩ : γ t ∈ range ψ := hψr ▸ hZx (mem_range_self t)
    induction w using OnePoint.rec with
    | infty => exact (hqK (hψq ▸ hw ▸ hZK (mem_range_self t))).elim
    | coe z => exact ⟨z, hw⟩
  choose δ hδ using hpre
  have hφ : IsEmbedding fun z : ℂ => ψ z := hψ.comp OnePoint.isOpenEmbedding_coe.isEmbedding
  have hJ : Jordan.IsJordanCurve (range δ) :=
    ⟨δ, hφ.continuous_iff.2 (by simpa only [Function.comp_def, hδ] using hγ),
      fun s t hst => hinj (by rw [← hδ s, ← hδ t, hst]), rfl⟩
  have himage : (fun z : ℂ => ψ z) '' range δ = range γ := by
    rw [← range_comp]
    exact congrArg range (funext hδ)
  have hdisk : IsDisk ((fun z : ℂ => ψ z) '' Jordan.cell (range δ)) (range γ) := by
    rw [← himage]
    exact (isDisk_cell hJ).image_of_injOn hφ.continuous.continuousOn hφ.injective.injOn
  have hsub : (fun z : ℂ => ψ z) '' Jordan.cell (range δ) ⊆ connectedComponent x := by
    rw [← hψr]
    rintro _ ⟨z, -, rfl⟩
    exact mem_range_self _
  rcases hK.1.exists_reduction_of_isDisk hK.2.1 hdisk (hdisk.isOpen_diff_of_isMarkedSurface hSM)
    hZK (hxM.anti (inter_subset_inter_left M hsub)) with ⟨K', h⟩ | ⟨K', p, h⟩ | h
  · exact hK.2.2.1 K' h
  · exact hK.2.2.2.1 K' p h
  · exact hK.2.2.2.2 h

omit [SecondCountableTopology S] in
/-- On a connected component that is a sphere with exactly one marked point `p` there is a loop
that bounds a disc without marked points and also a disc with the marked point `p`.  It can be
added to every diagram that misses the component, and then removed with either disc. -/
theorem exists_isLoopRemoval_pair (I : ModelWithCorners ℝ E H) {K : Set S}
    (hK : IsCurveDiagram M K) {p : S}
    (hp : Nonempty (connectedComponent p ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hpM : connectedComponent p ∩ M = {p}) (hKp : Disjoint K (connectedComponent p)) :
    ∃ L, IsCurveDiagram M L ∧ IsLoopRemoval M L K ∅ ∧ IsLoopRemoval M L K {p} := by
  have hloc : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners I S
  obtain ⟨g⟩ := hp
  obtain ⟨ψ, hψ, hψr, hψp⟩ := exists_isEmbedding_onePoint g mem_connectedComponent
  obtain ⟨h₁, h₂⟩ := exists_isDisk_pair hψ
  have hcoe : ∀ z : ℂ, ψ z ≠ p := fun z h =>
    OnePoint.coe_ne_infty z (hψ.injective (h.trans hψp.symm))
  -- the finite points of the sphere form an open set
  have hφ : IsOpenEmbedding fun z : ℂ => ψ z := by
    refine ⟨hψ.comp OnePoint.isOpenEmbedding_coe.isEmbedding, ?_⟩
    have h3 : range (fun z : ℂ => ψ z) = connectedComponent p \ {p} := by
      rw [← hψr]
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        exact ⟨mem_range_self _, hcoe z⟩
      · rintro ⟨⟨w, rfl⟩, hw⟩
        induction w using OnePoint.rec with
        | infty => exact (hw hψp).elim
        | coe z => exact ⟨z, rfl⟩
    rw [h3]
    exact isOpen_connectedComponent.sdiff isClosed_singleton
  have hKψ : ∀ w, ψ w ∉ K := fun w h =>
    Set.disjoint_left.1 hKp h (hψr ▸ mem_range_self w)
  have hMψ : ∀ z : ℂ, ψ z ∉ M := fun z h => by
    have h3 : ψ z ∈ connectedComponent p ∩ M := ⟨hψr ▸ mem_range_self _, h⟩
    rw [hpM] at h3
    exact hcoe z h3
  have hJ : IsCompact ((fun z : ℂ => ψ z) '' sphere 0 1) :=
    (isCompact_sphere 0 1).image hφ.continuous
  refine ⟨K ∪ (fun z : ℂ => ψ z) '' sphere 0 1, hK.union_of_planarAt hJ ?_ ?_
    fun x hx => planarAt_image_unit_circle hφ hx, ⟨_, _, h₁, rfl, ?_, ?_, empty_inter _⟩,
    ⟨_, _, h₂, rfl, ?_, ?_, ?_⟩⟩
  · rw [Set.disjoint_left]
    rintro _ hx ⟨z, -, rfl⟩
    exact hKψ _ hx
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact hMψ z hz
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact hKψ _ hz
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨z, -, rfl⟩, hz⟩
    exact hMψ z hz
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨⟨⟨w, rfl⟩, -⟩, hz⟩
    exact hKψ _ hz
  · rw [hψr]
    refine Subset.antisymm (fun x hx => hpM ▸ ⟨hx.1.1, hx.2⟩) ?_
    rw [singleton_subset_iff]
    have h3 : p ∈ connectedComponent p ∩ M := by
      rw [hpM]
      exact mem_singleton p
    exact ⟨⟨h3.1, fun ⟨z, _, hz⟩ => hcoe z hz⟩, h3.2⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro _ ⟨rfl, z, -, hz⟩
    exact hcoe z hz

end MarkedSurface
