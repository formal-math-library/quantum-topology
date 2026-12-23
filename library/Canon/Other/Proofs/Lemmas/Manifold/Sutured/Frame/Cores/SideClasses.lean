import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSideTopology
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.EdgeComponent
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelSphere
import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HandleClasses
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder
import Canon.Other.Proofs.Lemmas.Topology.CircleMapKernel

/-!
# The classes of a side in the three-sphere

A compact side in the three-sphere with connected edge has as many independent real classes as
the genus of the edge: a class that is zero on the edge is zero, as the sphere is simply connected,
and by half lives, half dies the classes give a Lagrangian subspace of those of the edge. So if a
side inside another has the edge of greater Euler characteristic, some map to the circle on the
outer one has a lift on the inner one and none on the outer edge.

## Main results

* `Canon.Sutured.exists_genus_finrank_side`
* `Canon.Sutured.exists_circleMap_of_euler_lt`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {h k : SphereThree → ℝ}

/-- A side with connected edge is a path connected space with finitely generated first homology,
with simply connected neighbourhoods, and its edge is path connected. -/
private theorem side_spaces (hh : Chartwise.IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x})
    (hE : IsConnected {x | h x = 0}) :
    PathConnectedSpace {x // 0 ≤ h x} ∧ LocallyPathConnectedSpace {x // 0 ≤ h x} ∧
      CompactSpace {x // 0 ≤ h x} ∧ AddGroup.FG (singularHomology 1 {x // 0 ≤ h x}) ∧
      (∀ x : {x // 0 ≤ h x}, ∃ U : Set {x // 0 ≤ h x},
        IsOpen U ∧ x ∈ U ∧ SimplyConnectedSpace U) ∧
      PathConnectedSpace {x // h x = 0} ∧ LocallyPathConnectedSpace {x // h x = 0} := by
  have h1 : LocallyPathConnectedSpace {x // 0 ≤ h x} := hh.locallyPathConnectedSpace
  have : ConnectedSpace {x // 0 ≤ h x} := isConnected_iff_connectedSpace.1 hc
  have h2 : PathConnectedSpace {x // 0 ≤ h x} :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have h3 : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  obtain ⟨cs, hM, -, -, -⟩ := hh.exists_sideManifold
  let := cs
  have := hM
  obtain ⟨g, -, hg, ⟨m⟩⟩ := hh.exists_levelModel (ManifoldOrientation.sphere 3)
  let φ : m.surface.carrier ≃ₜ {x // h x = 0} :=
    m.zeroHomeomorph.trans (Homeomorph.setCongr (Set.ext hg))
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) m.surface.carrier
  have h4 : LocallyPathConnectedSpace {x // h x = 0} :=
    φ.symm.isOpenEmbedding.locallyPathConnectedSpace
  have : ConnectedSpace {x // h x = 0} := isConnected_iff_connectedSpace.1 hE
  refine ⟨h2, h1, h3, addGroup_fg_singularHomology_one (hasConvexNhds_of_modelWithCorners (𝓡∂ 3)),
    fun x => ?_, pathConnectedSpace_iff_connectedSpace.2 inferInstance, h4⟩
  obtain ⟨U, -, hU, hxU, hs⟩ := exists_isOpen_isSimplyConnected_subset (𝓡∂ 3) x _ univ_mem
  exact ⟨U, hU, hxU, hs.simplyConnectedSpace⟩

/-- A map to the circle on a side as one of the sphere. -/
private theorem exists_extend (f : C({x // 0 ≤ h x}, Circle)) :
    ∃ g : SphereThree → Circle, ContinuousOn g {x | 0 ≤ h x} ∧ ∀ x : {x // 0 ≤ h x}, g x = f x := by
  classical
  refine ⟨fun x => if hx : 0 ≤ h x then f ⟨x, hx⟩ else 1, ?_, fun x => dif_pos x.2⟩
  exact continuousOn_iff_continuous_domRestrict.2
    (f.continuous.congr fun x => (dif_pos x.2 :
      (if hx : 0 ≤ h x.1 then f ⟨x.1, hx⟩ else 1) = f x).symm)

/-- The inclusion of the edge in the side. -/
private def edgeMap (h : SphereThree → ℝ) : C({x // h x = 0}, {x // 0 ≤ h x}) :=
  ⟨fun x => ⟨x.1, x.2.ge⟩, continuous_subtype_val.subtype_mk _⟩

/-- A real class of the side that is zero on the edge is zero. -/
private theorem injective_map_edge (hh : Chartwise.IsCompactSide h)
    (hc : IsConnected {x | 0 ≤ h x}) (hE : IsConnected {x | h x = 0}) :
    Injective (RealFirstCohomology.map (edgeMap h)) := by
  obtain ⟨_, _, _, _, hloc, _, _⟩ := side_spaces hh hc hE
  refine (injective_iff_map_eq_zero _).2 fun u hu => by_contra fun hne => ?_
  obtain ⟨f, ⟨θ, hθ⟩, hf⟩ := exists_circleMap_of_realClass hloc (edgeMap h) hne hu
  obtain ⟨g, hg, hgf⟩ := exists_extend f
  classical
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have hl : HasLiftOn g {x | h x = 0} := by
    refine ⟨fun x => if hx : h x = 0 then θ ⟨x, hx⟩ else 0,
      continuousOn_iff_continuous_domRestrict.2 (θ.continuous.congr fun x => by
        simp [Set.domRestrict, show h x.1 = 0 from x.2]), fun x hx => ?_⟩
    have hx0 : h x = 0 := hx
    simp only [dif_pos hx0, hθ]
    exact (hgf ⟨x, hx0.ge⟩).symm
  obtain ⟨L, hL, hLg⟩ := hl.side_of_edge hh.contMDiff.continuous hg
  exact hf ⟨⟨fun x => L x.1, continuousOn_iff_continuous_domRestrict.1 hL⟩,
    fun x => (hLg x.1 x.2).trans (hgf x)⟩

/-- The pullback along a homeomorphism as an equivalence. -/
private def cohomologyEquiv {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) :
    RealFirstCohomology B ≃ₗ[ℝ] RealFirstCohomology A :=
  { RealFirstCohomology.map (e : C(A, B)) with
    invFun := RealFirstCohomology.map (e.symm : C(B, A))
    left_inv := fun u => RealFirstCohomology.map_map_of_leftInverse (e.symm : C(B, A))
      (e : C(A, B)) e.apply_symm_apply u
    right_inv := fun u => RealFirstCohomology.map_map_of_leftInverse (e : C(A, B))
      (e.symm : C(B, A)) e.symm_apply_apply u }

/-- A side in the sphere with connected edge of genus `g` has `g` independent real classes. -/
theorem exists_genus_finrank_side (hh : Chartwise.IsCompactSide h)
    (hc : IsConnected {x | 0 ≤ h x}) (hE : IsConnected {x | h x = 0}) :
    ∃ g : ℕ, HasEulerChar ↥{x | h x = 0} (2 - 2 * (g : ℤ)) ∧
      FiniteDimensional ℝ (RealFirstCohomology {x // 0 ≤ h x}) ∧
      Module.finrank ℝ (RealFirstCohomology {x // 0 ≤ h x}) = g := by
  obtain ⟨z, hz⟩ := hE.nonempty
  obtain ⟨g, hg, -⟩ := hh.exists_genus_component (ManifoldOrientation.sphere 3) hz
  have hcc : connectedComponentIn {y | h y = 0} z = {y | h y = 0} :=
    (connectedComponentIn_subset _ _).antisymm
      (hE.isPreconnected.subset_connectedComponentIn hz subset_rfl)
  rw [hcc] at hg
  obtain ⟨_, _, _, hfg, _, _, _⟩ := side_spaces hh hc hE
  refine ⟨g, hg, RealFirstCohomology.finiteDimensional _, ?_⟩
  -- seen from a point outside, the side is a collared domain of space
  obtain ⟨p, hp⟩ : ∃ p, h p < 0 := by
    by_contra! hall
    have h1 := hh.interior_eq
    rw [show {x | 0 ≤ h x} = univ from eq_univ_of_forall hall, interior_univ] at h1
    have h2 : (0 : ℝ) < h z := h1.le (mem_univ z)
    exact h2.ne' hz
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set φ := chartAt (EuclideanSpace ℝ (Fin 3)) (-p)
  have hsrc : φ.source = {p}ᶜ := by
    have : φ = stereographic' 3 (-(-p)) := rfl
    rw [this, stereographic'_source, neg_neg]
  have ht : φ.target = univ := stereographic'_target _
  have hTc : Continuous φ.symm := continuousOn_univ.1 (ht ▸ φ.continuousOn_symm)
  have hinS : ∀ y, 0 ≤ h y → y ∈ φ.source := fun y hy => by
    rw [hsrc]
    exact fun he : y = p => hp.not_ge (he ▸ hy)
  set h' : EuclideanSpace ℝ (Fin 3) → ℝ := h ∘ φ.symm
  have hside : Chartwise.IsCompactSide h' := by
    have hφ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ φ.symm φ.target := contMDiffOn_chart_symm
    refine ⟨hh.contMDiff.comp (contMDiffOn_univ.1 (ht ▸ hφ')), fun x hx => ?_, ?_⟩
    · exact mfderiv_comp_ne_zero (e := φ.symm) hφ' contMDiffOn_chart
        (show x ∈ φ.target from ht ▸ mem_univ x) EventuallyEq.rfl
        ((hh.contMDiff _).mdifferentiableAt (by simp)) (hh.regular _ hx)
    · have himage : φ '' {y | 0 ≤ h y} = {x | 0 ≤ h' x} := by
        ext x
        refine ⟨?_, fun hx => ⟨φ.symm x, hx, φ.right_inv (ht ▸ mem_univ x)⟩⟩
        rintro ⟨y, hy, rfl⟩
        simpa [h', φ.left_inv (hinS y hy)] using hy
      exact himage ▸ hh.isCompact.image_of_continuousOn (φ.continuousOn.mono hinS)
  obtain ⟨g', hpos, hzero, ⟨m⟩⟩ := hside.exists_levelModel (standardOrientation 3)
  let D : Manifold.CollaredDomain 2 m.surface.carrier :=
    { carrier := {x | 0 ≤ h' x}
      collarMap := m.collar
      isCompact_carrier := hside.isCompact
      injective_collarMap := m.injective
      isLocalDiffeomorph_collarMap := m.isLocalDiffeomorph
      mem_carrier_iff := fun q => by
        show 0 ≤ h' _ ↔ _
        rw [← hpos, le_iff_lt_or_eq, le_iff_lt_or_eq, m.pos_iff, eq_comm, m.zero_iff]
        exact or_congr_right eq_comm
      isOpen_diff := by
        convert hside.isOpen_pos using 1
        ext x
        constructor
        · rintro ⟨hx, hn⟩
          refine lt_of_le_of_ne (show 0 ≤ h' x from hx) fun h0 => hn ?_
          obtain ⟨s, hs⟩ := m.range_zero.ge ((hzero x).2 h0.symm)
          exact ⟨(s, 0), rfl, hs⟩
        · rintro (hx : 0 < h' x)
          refine ⟨hx.le, ?_⟩
          rintro ⟨⟨s, t⟩, rfl : t = 0, rfl⟩
          exact hx.ne' ((hzero _).1 ((m.zero_iff s 0).2 rfl)) }
  let W := D.cofilling fun q => m.preservesOrientation q
  let Θ : D.Space ≃ₜ {y // 0 ≤ h y} :=
    { toFun := fun x => ⟨φ.symm (D.val x), D.val_mem x⟩
      invFun := fun y => (⟨φ y.1, show 0 ≤ h (φ.symm (φ y.1)) by
        rw [φ.left_inv (hinS _ y.2)]; exact y.2⟩ : D.carrier)
      left_inv := fun x => Subtype.ext (φ.right_inv (ht ▸ mem_univ _))
      right_inv := fun y => Subtype.ext (φ.left_inv (hinS _ y.2))
      continuous_toFun := (hTc.comp D.continuous_val).subtype_mk _
      continuous_invFun := (φ.continuousOn.comp_continuous continuous_subtype_val
        fun y => hinS _ y.2).subtype_mk _ }
  let eS : m.surface.carrier ≃ₜ {y // h y = 0} :=
    { toFun := fun s => ⟨φ.symm (m.collar (s, 0)), (hzero _).1 ((m.zero_iff s 0).2 rfl)⟩
      invFun := fun y => m.zeroHomeomorph.symm ⟨φ y.1, (hzero _).2 (show h (φ.symm (φ y.1)) = 0 by
        rw [φ.left_inv (hinS _ y.2.ge)]; exact y.2)⟩
      left_inv := fun s => by
        refine m.zeroHomeomorph.symm_apply_eq.2 (Subtype.ext ?_)
        exact φ.right_inv (ht ▸ mem_univ _)
      right_inv := fun y => Subtype.ext <| by
        show φ.symm (m.zeroHomeomorph (m.zeroHomeomorph.symm _)).1 = _
        rw [Homeomorph.apply_symm_apply]
        exact φ.left_inv (hinS _ y.2.ge)
      continuous_toFun := (hTc.comp (m.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const))).subtype_mk _
      continuous_invFun := m.zeroHomeomorph.symm.continuous.comp
        ((φ.continuousOn.comp_continuous continuous_subtype_val
          fun y => hinS _ y.2.ge).subtype_mk _) }
  have : ConnectedSpace {y // h y = 0} := isConnected_iff_connectedSpace.1 hE
  have : ConnectedSpace m.surface.carrier :=
    eS.symm.surjective.connectedSpace eS.symm.continuous
  let ι : C(m.surface.carrier, W.carrier) := FiniteGauge.inInclusion W
  have hι : ∀ v : RealFirstCohomology {y // 0 ≤ h y}, RealFirstCohomology.map ι
      (cohomologyEquiv Θ v) = cohomologyEquiv eS (RealFirstCohomology.map (edgeMap h) v) :=
    fun v => by
      refine (RealFirstCohomology.map_map _ _ v).trans
        (Eq.trans ?_ (RealFirstCohomology.map_map _ _ v).symm)
      refine congrArg (fun c => RealFirstCohomology.map c v) (ContinuousMap.ext fun s => ?_)
      apply Subtype.ext
      show φ.symm (m.collar (s, Manifold.halfLineCoord 0)) = φ.symm (m.collar (s, 0))
      rw [Manifold.halfLineCoord_eq_zero.2 rfl]
  have hinj : Injective (RealFirstCohomology.map ι) := fun a b hab => by
    obtain ⟨a', rfl⟩ := (cohomologyEquiv Θ).surjective a
    obtain ⟨b', rfl⟩ := (cohomologyEquiv Θ).surjective b
    rw [hι, hι] at hab
    rw [injective_map_edge hh hc hE ((cohomologyEquiv eS).injective hab)]
  set B := m.surface.cupForm
  set L := LinearMap.range (RealFirstCohomology.map ι)
  have hmem : ∀ v, v ∈ L → ((v, 0) : RealFirstCohomology m.surface.carrier ×
      RealFirstCohomology (ClosedOrientedManifold.empty 2).carrier) ∈ W.boundaryRelation := by
    rintro v ⟨a, rfl⟩
    exact Bordism.mem_boundaryRelation.2 ⟨a, rfl, Subsingleton.elim _ _⟩
  have hlag : B.orthogonal L = L := by
    refine le_antisymm (fun v hv => ?_) fun v hv => fun w hw => ?_
    · have h0 : ((v, 0) : RealFirstCohomology m.surface.carrier ×
          RealFirstCohomology (ClosedOrientedManifold.empty 2).carrier) ∈ W.boundaryRelation := by
        rw [← W.isLagrangian_boundaryRelation]
        intro q hq
        obtain ⟨a, ha, -⟩ := Bordism.mem_boundaryRelation.1 hq
        show relationForm _ _ q (v, 0) = 0
        rw [relationForm_apply, hv q.1 ⟨a, ha⟩]
        simp
      obtain ⟨a, ha, -⟩ := Bordism.mem_boundaryRelation.1 h0
      exact ⟨a, ha⟩
    · have h0 := W.isLagrangian_boundaryRelation.ge (hmem v hv) _ (hmem w hw)
      simp only [relationForm_apply, map_zero, add_zero, neg_eq_zero] at h0
      exact h0
  have hdim := m.surface.finrank_realFirstCohomology_of_hasEulerChar
    (hg.of_homeomorph eS.symm)
  have h2 : Module.finrank ℝ L = 2 * g - Module.finrank ℝ L := by
    conv_lhs => rw [← hlag]
    rw [LinearMap.BilinForm.finrank_orthogonal m.surface.cupForm_nondegenerate, hdim]
  rw [(cohomologyEquiv Θ).finrank_eq]
  have h3 : Module.finrank ℝ L = Module.finrank ℝ (RealFirstCohomology W.carrier) :=
    LinearMap.finrank_range_of_inj hinj
  change Module.finrank ℝ (RealFirstCohomology W.carrier) = g
  omega

/-- A side inside another with the edge of greater Euler characteristic: a map to the circle on
the outer one has a lift on the inner one and none on the outer edge. -/
theorem exists_circleMap_of_euler_lt (hk : Chartwise.IsCompactSide k)
    (hkc : IsConnected {x | 0 ≤ k x}) (hkE : IsConnected {x | k x = 0})
    (hh : Chartwise.IsCompactSide h) (hc : IsConnected {x | 0 ≤ h x})
    (hE : IsConnected {x | h x = 0}) (hsub : {x | 0 ≤ h x} ⊆ {x | 0 ≤ k x}) {a b : ℤ}
    (ha : HasEulerChar ↥{x | k x = 0} a) (hb : HasEulerChar ↥{x | h x = 0} b) (hab : a < b) :
    ∃ g : SphereThree → Circle, ContinuousOn g {x | 0 ≤ k x} ∧ HasLiftOn g {x | 0 ≤ h x} ∧
      ¬ HasLiftOn g {x | k x = 0} := by
  classical
  obtain ⟨G, hG, _, hGd⟩ := exists_genus_finrank_side hk hkc hkE
  obtain ⟨G', hG', hfin, hG'd⟩ := exists_genus_finrank_side hh hc hE
  obtain ⟨_, _, _, _, hloc, _, _⟩ := side_spaces hk hkc hkE
  obtain ⟨_, _, _, _, _, _, _⟩ := side_spaces hh hc hE
  let j : C({x // 0 ≤ h x}, {x // 0 ≤ k x}) :=
    ⟨fun x => ⟨x.1, hsub x.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hlt : G' < G := by
    have h1 := hG.unique ha
    have h2 := hG'.unique hb
    omega
  obtain ⟨u, hu, hu0⟩ : ∃ u, RealFirstCohomology.map j u = 0 ∧ u ≠ 0 := by
    by_contra! hall
    have := LinearMap.finrank_le_finrank_of_injective
      ((injective_iff_map_eq_zero (RealFirstCohomology.map j)).2 hall)
    omega
  obtain ⟨f, ⟨θ, hθ⟩, hf⟩ := exists_circleMap_of_realClass hloc j hu0 hu
  obtain ⟨g, hg, hgf⟩ := exists_extend f
  refine ⟨g, hg, ⟨fun x => if hx : 0 ≤ h x then θ ⟨x, hx⟩ else 0,
    continuousOn_iff_continuous_domRestrict.2 (θ.continuous.congr fun x => by
      simp [Set.domRestrict, show 0 ≤ h x.1 from x.2]), fun x hx => ?_⟩, fun hl => ?_⟩
  · have hx0 : 0 ≤ h x := hx
    simp only [dif_pos hx0, hθ]
    exact (hgf ⟨x, hsub hx⟩).symm
  · have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
    obtain ⟨L, hL, hLg⟩ := hl.side_of_edge hk.contMDiff.continuous hg
    exact hf ⟨⟨fun x => L x.1, continuousOn_iff_continuous_domRestrict.1 hL⟩,
      fun x => (hLg x.1 x.2).trans (hgf x)⟩

end Canon.Sutured

end
