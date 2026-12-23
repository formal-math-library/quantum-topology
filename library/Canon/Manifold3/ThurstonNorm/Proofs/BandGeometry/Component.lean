/-
The components of the preimage of an arc between two regular values of a map to the circle.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Lemmas.CircleFibration.Boundary
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.ThurstonNorm.Proofs.BandGeometry.Band
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# The components of a band

A component of the preimage of an arc between two regular values of a map to the circle of a
compact oriented 3-manifold is a compact connected orientable 3-manifold with boundary, an open
subspace of the band.  When the manifold is irreducible and each end of the component is connected
with non-trivial fundamental group injecting into that of the manifold, the component is
irreducible: a ball bounded by a sphere of the component cannot contain an end, so it avoids the
ends and stays in the component.

## Main results

* `Circle.isTopologicalManifoldWithBoundary_component`,
  `Circle.mem_manifoldBoundary_component_iff`
* `Circle.isOrientableManifold_component`
* `Circle.nontrivial_fundamentalGroup_upper_end`
* `Circle.isIrreducible_component`, `Circle.isIrreducible_component_of_not_subset_ball`
-/

open Set Topology Metric Real Function
open scoped unitInterval Manifold ContDiff

namespace Circle

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {F : C(N, Circle)}
  (hF : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (F y : ℂ)) {a b : ℝ} (hab : a < b) (hb : b < a + 1)
  (hreg : ∀ c, c = a ∨ c = b → ∀ x, F x = Circle.exp (2 * π * c) →
    ∃ X : EuclideanSpace ℝ (Fin 3),
      ((𝓡∂ 3).IsBoundaryPoint x → X 0 = 0) ∧ angularSpeed (𝓡∂ 3) F x X ≠ 0)
  {y : N} (hy : y ∈ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b))

omit [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] in
/-- The preimage of an arc is closed. -/
theorem isClosed_band : IsClosed (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
  ((isCompact_Icc.image (by fun_prop)).isClosed).preimage F.continuous

include hF hab hb hreg in
/-- A band is locally connected. -/
theorem locallyConnectedSpace_band :
    LocallyConnectedSpace ↥(F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) :=
  have := (isTopologicalManifoldWithBoundary_band hF hab hb hreg).locallyPathConnectedSpace
  inferInstance

include hF hab hb hreg hy in
/-- A component of a band is an open subspace of it. -/
theorem isOpenEmbedding_inclusion_component :
    IsOpenEmbedding (inclusion (connectedComponentIn_subset
    (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y)) :=
  have := locallyConnectedSpace_band hF hab hb hreg
  isOpenEmbedding_inclusion_connectedComponentIn hy

include hy in
omit [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] [T2Space N]
  [CompactSpace N] in
/-- A component of a band is closed. -/
theorem isClosed_component : IsClosed
    (connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  rw [connectedComponentIn_eq_image hy]
  exact isClosed_band.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

include hF hab hb hreg hy in
/-- The rest of a band next to one of its components is closed. -/
theorem isClosed_band_diff_component : IsClosed (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) ''
    Icc a b) \
      connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  have := (isOpenEmbedding_inclusion_component hF hab hb hreg hy).isOpen_range.isClosed_compl
  convert isClosed_band.isClosedEmbedding_subtypeVal.isClosedMap _ this using 1
  ext x
  refine ⟨fun ⟨hx, hx'⟩ => ⟨⟨x, hx⟩, fun ⟨z, hz⟩ => hx' ?_, rfl⟩, ?_⟩
  · obtain rfl : z.1 = x := congrArg Subtype.val hz
    exact z.2
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z.2, fun h => hz ⟨⟨z, h⟩, rfl⟩⟩

include hF hab hb hreg hy in
/-- A component of a band is a 3-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_component : Canon.IsTopologicalManifoldWithBoundary 3
    ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) :=
  (isTopologicalManifoldWithBoundary_band hF hab hb hreg).of_isOpenEmbedding
    (isOpenEmbedding_inclusion_component hF hab hb hreg hy)

include hF hab hb hreg hy in
/-- The boundary of a component of a band is made of its ends and of its part on the boundary of
the manifold. -/
theorem mem_manifoldBoundary_component_iff
    (x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y)) :
    x ∈ Canon.manifoldBoundary 3
      ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) ↔
      F x = Circle.exp (2 * π * a) ∨ F x = Circle.exp (2 * π * b) ∨
        (x : N) ∈ Canon.manifoldBoundary 3 N := by
  have : Nonempty ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := ⟨x⟩
  have hι := isOpenEmbedding_inclusion_component hF hab hb hreg hy
  rw [Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff (hι.toOpenPartialHomeomorph _)
    (x := x) (by simp), IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    mem_manifoldBoundary_band_iff hF hab hb hreg]

include hF hab hb hreg hy in
/-- The part of a component over the open arc is open in the manifold. -/
theorem isOpen_component_inter :
    IsOpen (connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
      F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b)) := by
  have h := ((isOpen_image_exp_two_pi (isOpen_Ioo (a := a) (b := b))).preimage F.continuous).sdiff
    (isClosed_band_diff_component hF hab hb hreg hy)
  convert h using 1
  ext x
  exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h3 => h3.2 h1⟩, fun ⟨h1, h2⟩ =>
    ⟨by_contra fun h3 => h2 ⟨image_mono Ioo_subset_Icc_self h1, h3⟩, h1⟩⟩

omit [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] in
/-- A point of a band off the ends lies over the open arc. -/
theorem mem_preimage_Ioo_of_ne {x : N}
    (hx : F x ∈ (fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)
    (ha' : F x ≠ Circle.exp (2 * π * a)) (hb' : F x ≠ Circle.exp (2 * π * b)) :
    F x ∈ (fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b := by
  obtain ⟨t, ht, hte⟩ := hx
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => ha' (h ▸ hte.symm),
    lt_of_le_of_ne ht.2 fun h => hb' (h ▸ hte.symm)⟩, hte⟩

include hF hab hb hreg hy in
/-- A component of a band of an oriented manifold is orientable. -/
theorem isOrientableManifold_component (o : Manifold.Orientation (𝓡∂ 3) N) :
    Canon.IsOrientableManifold 3
      ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have : IsManifold (𝓡∂ 3) 1 N := .of_le (n := ∞) (by simp)
  set W₀ := connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y
  let V : TopologicalSpace.Opens ↥W₀ :=
    ⟨_, (isOpen_component_inter hF hab hb hreg hy).preimage continuous_subtype_val⟩
  have hV : IsOpenEmbedding fun z : V => (z.1 : N) := by
    refine ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal, ?_⟩
    rw [show range (fun z : V => (z.1 : N)) =
        W₀ ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b) from
      Subset.antisymm (range_subset_iff.2 fun z => z.2) fun x hx => ⟨⟨⟨x, hx.1⟩, hx⟩, rfl⟩]
    exact isOpen_component_inter hF hab hb hreg hy
  have hint : Canon.manifoldInterior 3 ↥W₀ ⊆ V := fun x hx => ⟨x.2, by
    have hnb := mt (mem_manifoldBoundary_component_iff hF hab hb hreg hy x).2 (not_not.2 hx)
    push Not at hnb
    exact mem_preimage_Ioo_of_ne (show x.1 ∈ F ⁻¹' _ from connectedComponentIn_subset _ y x.2)
      hnb.1 hnb.2.1⟩
  rcases isEmpty_or_nonempty V with hV0 | hV0
  · exact ⟨isTopologicalManifoldWithBoundary_component hF hab hb hreg hy, ∅,
      fun x hx => (hV0.false ⟨x, hint hx⟩).elim, fun e he => he.elim⟩
  refine Canon.isOrientableManifold_of_partialHomeomorph
    (isTopologicalManifoldWithBoundary_component hF hab hb hreg hy)
    (Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩)
    ((V.openPartialHomeomorphSubtypeCoe hV0).symm.trans (hV.toOpenPartialHomeomorph _))
    fun x hx => ?_
  simpa using hint hx

include hF hab hb hreg hy in
/-- When each end carries the fundamental group of the component and the lower one has non-trivial
group, so has the upper one. -/
theorem nontrivial_fundamentalGroup_upper_end
    (hbij : ∀ c, c = a ∨ c = b → ∀ x : ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Bijective (FundamentalGroup.map (ContinuousMap.inclusion inter_subset_left :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
            F ⁻¹' {Circle.exp (2 * π * c)}),
          ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y))) x))
    (x₀ : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
      F ⁻¹' {Circle.exp (2 * π * a)}))
    (hx₀ : Nontrivial (FundamentalGroup _ x₀))
    (x : ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
      F ⁻¹' {Circle.exp (2 * π * b)})) :
    Nontrivial (FundamentalGroup _ x) := by
  have hW₀ := isTopologicalManifoldWithBoundary_component hF hab hb hreg hy
  have := hW₀.locallyPathConnectedSpace
  have : ConnectedSpace ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hy)
  have : PathConnectedSpace ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) :=
    pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact ((MulEquiv.ofBijective _ (hbij a (.inl rfl) x₀)).trans
    (MulEquiv.trans (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ _)
      (MulEquiv.ofBijective _ (hbij b (.inr rfl) x)).symm)).symm.toEquiv.nontrivial

omit [T2Space N] [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [IsManifold (𝓡∂ 3) ∞ N] in
/-- A subset of a simply connected set has trivial fundamental group if that injects into the group
of the whole space. -/
theorem subsingleton_fundamentalGroup_of_subset {E B : Set N} [SimplyConnectedSpace B]
    (h : E ⊆ B) (z : E)
    (hinj : Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥E, N)) z)) :
    Subsingleton (FundamentalGroup ↥E z) := by
  refine ⟨fun g g' => hinj ?_⟩
  have key : ∀ g : FundamentalGroup ↥E z,
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥E, N)) z g =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, N)) _
          (FundamentalGroup.map (ContinuousMap.inclusion h) z g) := fun g =>
    FundamentalGroup.map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, N))
      (ContinuousMap.inclusion h) _ g
  rw [key g, key g']
  exact congrArg _ (Subsingleton.elim (α := Path.Homotopic.Quotient
    (ContinuousMap.inclusion h z) (ContinuousMap.inclusion h z)) _ _)

include hF hab hb hreg hy in
/-- **A component of a band of an irreducible manifold is irreducible**, if each of its ends is
connected and lies in the open part of no ball of the manifold. -/
theorem isIrreducible_component_of_not_subset_ball (hN : Manifold3.IsIrreducible N)
    (hconn : ∀ c, c = a ∨ c = b → IsPreconnected (connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}))
    (hball : ∀ c, c = a ∨ c = b → ∀ f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → N,
      IsEmbedding f → ∀ z ∈ connectedComponentIn
        (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)},
      ¬ connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)} ⊆ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}) :
    Canon.IsIrreducible
      ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  have hW₀ := isTopologicalManifoldWithBoundary_component hF hab hb hreg hy
  set W₀ := connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y
  refine Manifold3.IsIrreducible.toOther (fun c hc => ?_) (.ofOther hW₀)
  have hO := isOpen_component_inter hF hab hb hreg hy
  -- the collared sphere is in the interior
  have hsub : ∀ p, (c p : N) ∈ W₀ ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b) ∧
      F (c p) ≠ Circle.exp (2 * π * a) ∧ F (c p) ≠ Circle.exp (2 * π * b) := fun p => by
    have hp : c p ∈ Canon.manifoldInterior 3 ↥W₀ := by
      have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
      have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ) := ⟨p⟩
      let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        ContinuousLinearEquiv.ofFinrankEq (by simp)
      exact ⟨(hc.toOpenPartialHomeomorph c).symm.trans
        (((chartAt (EuclideanSpace ℝ (Fin 2)) p.1).prod (OpenPartialHomeomorph.refl ℝ)).trans
          L.toHomeomorph.toOpenPartialHomeomorph), by simp [hc.toOpenPartialHomeomorph_left_inv]⟩
    have hnb := mt (mem_manifoldBoundary_component_iff hF hab hb hreg hy (c p)).2 (not_not.2 hp)
    push Not at hnb
    exact ⟨⟨(c p).2, mem_preimage_Ioo_of_ne
      (show (c p).1 ∈ F ⁻¹' _ from connectedComponentIn_subset _ y (c p).2) hnb.1
      hnb.2.1⟩, hnb.1, hnb.2.1⟩
  have hc' : IsOpenEmbedding fun p => (c p : N) := by
    refine ⟨IsEmbedding.subtypeVal.comp hc.isEmbedding, ?_⟩
    obtain ⟨O, hO', hOc⟩ := isOpen_induced_iff.1 hc.isOpen_range
    convert hO'.inter hO using 1
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(hOc.symm.le (mem_range_self p) :), (hsub p).1⟩
    · rintro ⟨hzO, hz, -⟩
      obtain ⟨p, hp⟩ := hOc.le (show (⟨z, hz⟩ : ↥W₀) ∈ Subtype.val ⁻¹' O from hzO)
      exact ⟨p, congrArg Subtype.val hp⟩
  obtain ⟨f, hf, hfo, hfS⟩ := hN _ hc'
  have hfS' : ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 → ∃ p, (c p : N) = f q := fun q hq =>
    let ⟨x, hx⟩ := hfS.le (mem_image_of_mem f hq)
    ⟨(x, 0), hx⟩
  have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  -- the ball avoids the ends
  have hend : ∀ d, (d = a ∨ d = b) →
      Disjoint (range f) (W₀ ∩ F ⁻¹' {Circle.exp (2 * π * d)}) := by
    intro d hd
    set E := W₀ ∩ F ⁻¹' {Circle.exp (2 * π * d)}
    have hsplit : E ⊆ f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} ∪ (range f)ᶜ := by
      intro z hz
      by_contra hne'
      simp only [mem_union, mem_compl_iff, not_or, not_not] at hne'
      obtain ⟨h1, q, rfl⟩ := hne'
      have hq : ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 := le_antisymm
        (mem_closedBall_zero_iff.1 q.2) (not_lt.1 fun h => h1 ⟨q, h, rfl⟩)
      obtain ⟨p, hp⟩ := hfS' q hq
      rcases hd with rfl | rfl
      · exact (hsub p).2.1 (hp ▸ hz.2)
      · exact (hsub p).2.2 (hp ▸ hz.2)
    exact disjoint_left.2 fun z hzK hzE => hball d hd f hf z hzE
      ((hconn d hd).subset_left_of_subset_union hfo hK.isOpen_compl
        (disjoint_left.2 fun w ⟨q, _, hq⟩ h => h ⟨q, hq⟩) hsplit
        ⟨z, hzE, (hsplit hzE).resolve_right fun h => h hzK⟩)
  -- so it stays in the component
  have hfW : range f ⊆ W₀ ∩ F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Ioo a b) := by
    refine (isPreconnected_range hf.continuous).subset_left_of_subset_union hO
      (isClosed_component hy).isOpen_compl (disjoint_left.2 fun w hw h => h hw.1) (fun z hz => ?_)
      ?_
    · by_cases hzW : z ∈ W₀
      · exact .inl ⟨hzW, mem_preimage_Ioo_of_ne
          (show z ∈ F ⁻¹' _ from connectedComponentIn_subset _ y hzW)
          (fun h => (hend a (.inl rfl)).ne_of_mem hz ⟨hzW, h⟩ rfl)
          (fun h => (hend b (.inr rfl)).ne_of_mem hz ⟨hzW, h⟩ rfl)⟩
      · exact .inr hzW
    · obtain ⟨p, hp⟩ := hfS' ⟨EuclideanSpace.single 0 1, by simp⟩ (by simp)
      exact ⟨_, mem_range_self _, hp ▸ (hsub p).1⟩
  refine ⟨fun q => ⟨f q, (hfW (mem_range_self q)).1⟩, hf.codRestrict W₀ _, ?_, ?_⟩
  · convert hfo.preimage (continuous_subtype_val : Continuous ((↑) : ↥W₀ → N)) using 1
    ext z
    exact ⟨fun ⟨q, hq, hqz⟩ => ⟨q, hq, congrArg Subtype.val hqz⟩,
      fun ⟨q, hq, hqz⟩ => ⟨q, hq, Subtype.ext hqz⟩⟩
  · ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨x, hx⟩ := hfS.le (mem_image_of_mem f hq)
      exact ⟨x, Subtype.ext hx⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨q, hq, hqx⟩ := hfS.ge ⟨x, rfl⟩
      exact ⟨q, hq, Subtype.ext hqx⟩

include hF hab hb hreg hy in
/-- **A component of a band of an irreducible manifold is irreducible**, if each of its ends is
connected and has non-trivial fundamental group injecting into that of the manifold. -/
theorem isIrreducible_component (hN : Manifold3.IsIrreducible N)
    (hconn : ∀ c, c = a ∨ c = b → IsPreconnected (connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}))
    (hinj : ∀ c, c = a ∨ c = b → ∀ x : ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}),
      Injective (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
          F ⁻¹' {Circle.exp (2 * π * c)}), N)) x))
    (hne : ∀ c, c = a ∨ c = b → ∀ x : ↥(connectedComponentIn
      (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y ∩
        F ⁻¹' {Circle.exp (2 * π * c)}), Nontrivial (FundamentalGroup _ x)) :
    Canon.IsIrreducible
      ↥(connectedComponentIn (F ⁻¹' ((fun t : ℝ => Circle.exp (2 * π * t)) '' Icc a b)) y) := by
  refine isIrreducible_component_of_not_subset_ball hF hab hb hreg hy hN hconn
    fun d hd f hf z hzE hin => ?_
  have hin' := hin.trans (image_subset_range _ _)
  have : SimplyConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    have := (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace
      ⟨0, mem_closedBall_self zero_le_one⟩
    inferInstance
  have : SimplyConnectedSpace (range f) :=
    hf.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨g, g', hg⟩ := hne d hd ⟨z, hzE⟩
  exact hg ((subsingleton_fundamentalGroup_of_subset hin' ⟨z, hzE⟩ (hinj d hd ⟨z, hzE⟩)).elim g g')

end Circle
