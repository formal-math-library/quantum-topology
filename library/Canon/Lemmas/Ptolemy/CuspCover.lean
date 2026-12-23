/-
The universal cover of a compact three-manifold over its interior and over its boundary.
-/
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Ptolemy.ToManifold

/-!
# The cover of a manifold and its cusps

For a compact connected 3-manifold `M` with boundary the fundamental group acts freely on the
universal cover, a loop `p` by `[γ] ↦ p⁻¹ [γ]`, over the interior with orbits the fibres. The
components of the cover over the boundary are the cusps; each has a cone point of the collapsed
manifold.

## Main definitions and results

* `Ptolemy.CuspCover`, `Ptolemy.cuspProj`: the cover over the interior.
* `Ptolemy.Cusp`, `Ptolemy.cuspCone`: the cusps and their cone points.
* `Ptolemy.toCollapse`: the interior in the collapsed manifold.
-/

noncomputable section

open Set Topology
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M]

section Action

variable {x₀ : M}

/-- The fundamental group acts on classes of paths from the base point, a loop `p` by putting
`p⁻¹` in front. -/
instance instMulActionUniversalCover :
    MulAction (FundamentalGroup M x₀) (UniversalCover M x₀) :=
  letI := UniversalCover.mulAction x₀
  MulAction.compHom _ (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom

/-- The action keeps the end point. -/
@[simp]
theorem proj_coverSMul (p : FundamentalGroup M x₀) (z : UniversalCover M x₀) :
    (p • z).proj = z.proj :=
  rfl

/-- The action on the universal cover is free. -/
theorem eq_one_of_coverSMul_eq (p : FundamentalGroup M x₀) (z : UniversalCover M x₀)
    (h : p • z = z) : p = 1 := by
  obtain ⟨y, c⟩ := z
  have h' : (FundamentalGroup.toPath p⁻¹).trans c =
      (Path.Homotopic.Quotient.refl x₀).trans c := by
    rw [Path.Homotopic.Quotient.refl_trans]
    exact eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact inv_eq_one.1 ((Path.Homotopic.Quotient.trans_right_cancel_iff c).1 h')

/-- The orbits are the fibres of the end point map. -/
theorem proj_eq_iff_exists_coverSMul_eq (z w : UniversalCover M x₀) :
    z.proj = w.proj ↔ ∃ p : FundamentalGroup M x₀, p • z = w := by
  refine ⟨fun h => ?_, fun ⟨p, hp⟩ => hp ▸ rfl⟩
  obtain ⟨y, c⟩ := z
  obtain ⟨y', d⟩ := w
  obtain rfl : y = y' := h
  refine ⟨(FundamentalGroup.fromPath (d.trans c.symm))⁻¹, ?_⟩
  refine congrArg (Sigma.mk y) ?_
  show (FundamentalGroup.toPath (FundamentalGroup.fromPath (d.trans c.symm))⁻¹⁻¹).trans c = d
  rw [inv_inv]
  show (d.trans c.symm).trans c = d
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

end Action

variable [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- The end point map of the universal cover of the manifold is a covering map. -/
theorem isCoveringMap_coverProj (x₀ : M) :
    IsCoveringMap (UniversalCover.proj : UniversalCover M x₀ → M) :=
  haveI := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  haveI := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  UniversalCover.isCoveringMap_proj
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)

/-- Every point of the manifold has a point over it. -/
theorem exists_proj_eq (x₀ y : M) : ∃ z : UniversalCover M x₀, z.proj = y :=
  haveI := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  ⟨⟨y, UniversalCover.anchor x₀ y⟩, rfl⟩

variable {x₀ : M}

/-- The action is by homeomorphisms. -/
instance instContinuousConstSMulUniversalCover :
    ContinuousConstSMul (FundamentalGroup M x₀) (UniversalCover M x₀) := by
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  let _ := UniversalCover.mulAction x₀
  exact ⟨fun p => (UniversalCover.isQuotientCoveringMap_proj
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 3) M)).continuous_const_smul
      (MulEquiv.inv' (FundamentalGroup M x₀) p)⟩

section Interior

variable (x₀) in
/-- The universal cover over the interior. -/
abbrev CuspCover : Type u :=
  {z : UniversalCover M x₀ // z.proj ∉ (𝓡∂ 3).boundary M}

/-- The action on the cover over the interior. -/
instance instMulActionCuspCover : MulAction (FundamentalGroup M x₀) (CuspCover x₀) where
  smul p z := ⟨p • z.1, z.2⟩
  one_smul z := Subtype.ext (one_smul _ z.1)
  mul_smul p q z := Subtype.ext (mul_smul p q z.1)

/-- The action on the cover over the interior is by homeomorphisms. -/
instance instContinuousConstSMulCuspCover :
    ContinuousConstSMul (FundamentalGroup M x₀) (CuspCover x₀) :=
  ⟨fun p => ((continuous_const_smul p).comp continuous_subtype_val).subtype_mk _⟩

omit [ConnectedSpace M] in
/-- The action on the cover over the interior is free. -/
theorem eq_one_of_smul_eq_cuspCover (p : FundamentalGroup M x₀) (z : CuspCover x₀)
    (h : p • z = z) : p = 1 :=
  eq_one_of_coverSMul_eq p z.1 (congrArg Subtype.val h)

variable (x₀) in
/-- The projection onto the interior. -/
def cuspProj : C(CuspCover x₀, ↥((𝓡∂ 3).boundary M)ᶜ) :=
  ⟨((𝓡∂ 3).boundary M)ᶜ.restrictPreimage UniversalCover.proj,
    (isCoveringMap_coverProj x₀).continuous.restrictPreimage⟩

/-- The projection of a point. -/
@[simp]
theorem coe_cuspProj (z : CuspCover x₀) : (cuspProj x₀ z : M) = z.1.proj :=
  rfl

/-- The projection onto the interior is a covering map. -/
theorem isCoveringMap_cuspProj : IsCoveringMap (cuspProj x₀) :=
  ((isCoveringMap_coverProj x₀).isCoveringMapOn.mono (subset_univ
    ((𝓡∂ 3).boundary M)ᶜ)).isCoveringMap_restrictPreimage

/-- The projection onto the interior is surjective. -/
theorem cuspProj_surjective : Function.Surjective (cuspProj x₀) := fun y => by
  obtain ⟨z, hz⟩ := exists_proj_eq x₀ y.1
  exact ⟨⟨z, hz ▸ y.2⟩, Subtype.ext hz⟩

/-- The orbits are the fibres. -/
theorem cuspProj_eq_iff (z w : CuspCover x₀) :
    cuspProj x₀ z = cuspProj x₀ w ↔ ∃ p : FundamentalGroup M x₀, p • z = w := by
  rw [Subtype.ext_iff, coe_cuspProj, coe_cuspProj, proj_eq_iff_exists_coverSMul_eq]
  exact exists_congr fun p => ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

end Interior

section Cusps

variable (x₀) in
/-- The cusps: the components of the universal cover over the boundary. -/
abbrev Cusp : Type u :=
  ConnectedComponents
    ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)

/-- Translation of the cover over the boundary. -/
def boundaryTranslate (p : FundamentalGroup M x₀) :
    C(↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M),
      ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) :=
  ⟨fun w => ⟨p • w.1, w.2⟩, ((continuous_const_smul p).comp continuous_subtype_val).subtype_mk _⟩

/-- The action on the cusps. -/
instance instMulActionCusp : MulAction (FundamentalGroup M x₀) (Cusp x₀) where
  smul p := (boundaryTranslate p).continuous.connectedComponentsMap
  one_smul c := by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (one_smul _ w.1))
  mul_smul p q c := by
    obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg ConnectedComponents.mk (Subtype.ext (mul_smul p q w.1))

/-- The translate of a cusp. -/
theorem smul_cusp_mk (p : FundamentalGroup M x₀)
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) :
    p • (ConnectedComponents.mk w : Cusp x₀) = ConnectedComponents.mk (boundaryTranslate p w) :=
  rfl

/-- Points of one cusp lie over one component of the boundary. -/
theorem mem_connectedComponentIn_of_mk_eq
    {w w' : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)}
    (h : (ConnectedComponents.mk w : Cusp x₀) = ConnectedComponents.mk w') :
    w'.1.proj ∈ connectedComponentIn ((𝓡∂ 3).boundary M) w.1.proj := by
  have hc : Continuous fun v : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹'
      (𝓡∂ 3).boundary M) => v.1.proj :=
    (isCoveringMap_coverProj x₀).continuous.comp continuous_subtype_val
  refine (isPreconnected_connectedComponent.image _ hc.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ mem_connectedComponent) ?_ ⟨w', ?_, rfl⟩
  · rintro _ ⟨v, -, rfl⟩
    exact v.2
  · rw [ConnectedComponents.coe_eq_coe.1 h]
    exact mem_connectedComponent

/-- The cone point of a cusp in the collapsed manifold. -/
def cuspCone (c : Cusp x₀) : BoundaryCollapse M :=
  Quot.mk _ (c.surjective_coe.choose.1.proj)

/-- The cone point of the cusp of a point is the image of the point. -/
theorem cuspCone_mk
    (w : ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M)) :
    cuspCone (ConnectedComponents.mk w : Cusp x₀) = Quot.mk _ w.1.proj := by
  set v := (ConnectedComponents.mk w : Cusp x₀).surjective_coe.choose
  exact Quot.sound ⟨v.2, mem_connectedComponentIn_of_mk_eq
    (ConnectedComponents.mk w : Cusp x₀).surjective_coe.choose_spec⟩

/-- Translation keeps the cone point. -/
theorem cuspCone_smul (p : FundamentalGroup M x₀) (c : Cusp x₀) :
    cuspCone (p • c) = cuspCone c := by
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [smul_cusp_mk, cuspCone_mk, cuspCone_mk]
  rfl

variable [T2Space M] [CompactSpace M]

omit [ConnectedSpace M] in
/-- The boundary is locally path connected. -/
theorem locallyPathConnectedSpace_boundary :
    LocallyPathConnectedSpace ↥((𝓡∂ 3).boundary M) := by
  have hM : TopManifold.IsTopologicalManifold 3 M :=
    TopManifold.isTopologicalManifold_of_compactSpace fun x => ⟨_, mem_chart_source _ x⟩
  exact (TopManifold.boundary_eq_modelBoundary (n := 3) (X := M)) ▸
    hM.isTopologicalManifold_boundary.locallyPathConnectedSpace

omit [ConnectedSpace M] [T2Space M] [CompactSpace M] in
/-- The boundary is closed. -/
theorem isClosed_modelBoundary : IsClosed ((𝓡∂ 3).boundary M) :=
  (TopManifold.boundary_eq_modelBoundary (n := 3) (X := M)) ▸
    TopManifold.isClosed_boundary_of_forall_exists_chart fun x => ⟨_, mem_chart_source _ x⟩

/-- The cover over the boundary is locally path connected. -/
theorem locallyPathConnectedSpace_coverBoundary :
    LocallyPathConnectedSpace
      ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M) := by
  have := locallyPathConnectedSpace_boundary (M := M)
  exact ((isCoveringMap_coverProj x₀).isCoveringMapOn.mono (subset_univ
    ((𝓡∂ 3).boundary M))).isCoveringMap_restrictPreimage.isLocalHomeomorph.locallyPathConnectedSpace

end Cusps

section Collapse

variable (M) in
/-- The interior in the collapsed manifold. -/
def toCollapse : C(↥((𝓡∂ 3).boundary M)ᶜ, BoundaryCollapse M) :=
  ⟨fun x => Quot.mk _ x.1, continuous_quot_mk.comp continuous_subtype_val⟩

omit [ConnectedSpace M] in
/-- Off the boundary the collapse identifies nothing. -/
theorem eq_of_mk_eq {x y : M} (h : (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y)
    (hy : y ∉ (𝓡∂ 3).boundary M) : x = y := by
  have hx : x ∉ (𝓡∂ 3).boundary M := fun hx => hy (by
    rw [← BoundaryCollapse.preimage_conePoints]
    exact ⟨x, hx, h⟩)
  have := congrArg BoundaryCollapse.interiorLift h
  rw [BoundaryCollapse.interiorLift_mk hx, BoundaryCollapse.interiorLift_mk hy] at this
  exact Option.some_injective _ this

omit [ConnectedSpace M] in
/-- The interior is open in the collapsed manifold. -/
theorem isOpenEmbedding_toCollapse : IsOpenEmbedding (toCollapse M) := by
  refine .of_continuous_injective_isOpenMap (toCollapse M).continuous
    (fun x y h => Subtype.ext (eq_of_mk_eq h y.2)) fun O hO => ?_
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have he : Quot.mk _ ⁻¹' ((toCollapse M) '' O) = (Subtype.val '' O : Set M) := by
    ext x
    refine ⟨fun ⟨y, hy, h⟩ => ⟨y, hy, (eq_of_mk_eq h.symm y.2).symm⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  exact he ▸
    (isClosed_modelBoundary (M := M)).isOpen_compl.isOpenEmbedding_subtypeVal.isOpenMap O hO

/-- A cone point of a cusp is not in the interior. -/
theorem cuspCone_notMem_range (c : Cusp x₀) : cuspCone c ∉ range (toCollapse M) := by
  rintro ⟨y, hy⟩
  obtain ⟨w, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [cuspCone_mk] at hy
  exact y.2 (eq_of_mk_eq hy.symm y.2 ▸ w.2)

omit [ConnectedSpace M] in
/-- The collapsed manifold has closed points. -/
theorem t1Space_boundaryCollapse [T2Space M] : T1Space (BoundaryCollapse M) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨x, rfl⟩ := Quot.exists_rep q
  rw [← isQuotientMap_quot_mk.isClosed_preimage]
  by_cases hx : x ∈ (𝓡∂ 3).boundary M
  · have he : Quot.mk _ ⁻¹' {(Quot.mk _ x : BoundaryCollapse M)} =
        connectedComponentIn ((𝓡∂ 3).boundary M) x := by
      ext y
      refine ⟨fun hy => ?_, fun hy => (Quot.sound ⟨hx, hy⟩).symm⟩
      have hr : ∀ a b : M, Relation.EqvGen (fun x y : M => x ∈ (𝓡∂ 3).boundary M ∧
          y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x) a b →
          connectedComponentIn ((𝓡∂ 3).boundary M) a =
            connectedComponentIn ((𝓡∂ 3).boundary M) b := by
        intro a b h
        induction h with
        | rel a b h => exact connectedComponentIn_eq h.2
        | refl => rfl
        | symm a b _ ih => exact ih.symm
        | trans a b c _ _ ih ih' => exact ih.trans ih'
      have hyb : y ∈ (𝓡∂ 3).boundary M := by
        rw [← BoundaryCollapse.preimage_conePoints]
        exact ⟨x, hx, hy.symm⟩
      rw [← hr y x (Quot.eqvGen_exact hy)]
      exact mem_connectedComponentIn hyb
    rw [he, connectedComponentIn_eq_image hx]
    exact (isClosed_modelBoundary (M := M)).isClosedEmbedding_subtypeVal.isClosedMap _
      isClosed_connectedComponent
  · have he : Quot.mk _ ⁻¹' {(Quot.mk _ x : BoundaryCollapse M)} = {x} := by
      ext y
      exact ⟨fun hy => eq_of_mk_eq hy hx, fun hy => congrArg (Quot.mk _) hy⟩
    rw [he]
    exact isClosed_singleton

end Collapse

end Ptolemy

end
