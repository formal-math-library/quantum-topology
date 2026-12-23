import Canon.Other.Proofs.Lemmas.GroupTheory.FreeGroupPairs
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Loops
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.WallGroup
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGroup
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.CircleDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.EdgeAdapted
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# Circles of a position that bound no discs

In a side let a π₁-injective surface, each component of which meets the edge, be given. Discs
retreat from the open side into the part of the surface in it, which has no compact component. The
circles off the edge in which it is crossed are π₁-injective unless one bounds a singular disc in
it off the edge: the group of the surface is free, so it has no torsion. In general circles in a
π₁-injective set with torsion-free groups are π₁-injective unless one bounds a singular disc.

## Main results

* `Canon.discsRetreat_surface_pos`
* `Canon.not_isCompact_component_pos`
* `Canon.IsPi1Injective.of_circles_of_no_disc`
* `Canon.isPi1Injective_meet_of_no_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {N : Type} [TopologicalSpace N] {h : N → ℝ}

/-- The interior points of a side are those off the edge. -/
private theorem pos_iff_mem_interior
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0}) (x : {x // 0 ≤ h x}) :
    x ∈ manifoldInterior 3 {x // 0 ≤ h x} ↔ 0 < h x.1 :=
  ⟨fun hx => x.2.lt_of_ne fun e => absurd hx (hbd.ge e.symm : x ∈ manifoldBoundary 3 _),
    fun hx => by_contra fun hx' => hx.ne' (hbd.le hx')⟩

/-- Discs retreat from the open side into the part in it of a π₁-injective surface of the side. -/
theorem discsRetreat_surface_pos (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    {S : Set {x // 0 ≤ h x}} (hS : IsProperlyEmbeddedSurface S) (hinj : IsPi1Injective S) :
    Chartwise.DiscsRetreat {x | 0 < h x} (Subtype.val '' (S \ {x | h x.1 = 0})) := by
  let G : Set {x | 0 < h x} := {z | (⟨z.1, le_of_lt z.2⟩ : {x // 0 ≤ h x}) ∈ S}
  have hY : Subtype.val '' (S \ {x | h x.1 = 0}) = Subtype.val '' G := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
      exact ⟨⟨x.1, x.2.lt_of_ne (Ne.symm hx0)⟩, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨hz, ne_of_gt (show 0 < h z from z.2)⟩, rfl⟩
  refine Chartwise.discsRetreat_of_isPi1Injective hY fun z => ?_
  let k : C(G, ↥(S ∩ manifoldInterior 3 {x // 0 ≤ h x})) :=
    ⟨fun w => ⟨⟨w.1.1, le_of_lt w.1.2⟩, w.2, (pos_iff_mem_interior hbd _).2 w.1.2⟩,
    by fun_prop⟩
  let k' : C(↥(S ∩ manifoldInterior 3 {x // 0 ≤ h x}), G) :=
    ⟨fun w => ⟨⟨w.1.1, (pos_iff_mem_interior hbd _).1 w.2.2⟩, w.2.1⟩, by fun_prop⟩
  have hk : Injective (FundamentalGroup.map k z) := by
    refine fundamentalGroup_map_injective_of_comp (g := k') ?_
    exact fundamentalGroup_map_id_injective z
  refine (fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
  refine (fundamentalGroup_map_injective_iff _ _).1 hk q
    ((fundamentalGroup_map_injective_iff _ _).1 (hS.interior_inclusion_injective (k z)) _
      ((fundamentalGroup_map_injective_iff _ _).1 (hinj _) _ ?_))
  rw [← Path.Homotopic.Quotient.map_comp, ← Path.Homotopic.Quotient.map_comp]
  let j : C({x | 0 < h x}, {x // 0 ≤ h x}) := ⟨fun w => ⟨w.1, le_of_lt w.2⟩, by fun_prop⟩
  have h2 := congrArg (fun p => p.map j) hq
  simp only [← Path.Homotopic.Quotient.map_comp] at h2
  exact h2

/-- The part in the open side of a surface, each component of which meets the edge, has no compact
component. -/
theorem not_isCompact_component_pos [T2Space N] (hh : Continuous h) {S : Set {x // 0 ≤ h x}}
    [LocallyConnectedSpace S]
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ {x | h x.1 = 0}).Nonempty) {y : N}
    (hy : y ∈ Subtype.val '' (S \ {x | h x.1 = 0})) :
    ¬ IsCompact (connectedComponentIn (Subtype.val '' (S \ {x | h x.1 = 0})) y) := by
  obtain ⟨x, ⟨hxS, hx0⟩, rfl⟩ := hy
  intro hK
  let j : S → N := fun s => s.1.1
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  let U : Set S := {s | h s.1.1 ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun (hh.comp hj.continuous) continuous_const
  have hjU : j '' U = Subtype.val '' (S \ {x | h x.1 = 0}) := by
    ext z
    exact ⟨fun ⟨s, hs, e⟩ => ⟨s.1, ⟨s.2, hs⟩, e⟩,
      fun ⟨w, ⟨hw, hw0⟩, e⟩ => ⟨⟨w, hw⟩, hw0, e⟩⟩
  set s₀ : S := ⟨x, hxS⟩
  have hs₀ : s₀ ∈ U := hx0
  rw [← hjU] at hK
  set K := connectedComponentIn (j '' U) (j s₀)
  have hpre : j ⁻¹' K = connectedComponentIn U s₀ := by
    refine Subset.antisymm ?_ fun s hs => ?_
    · refine IsPreconnected.subset_connectedComponentIn ?_
        (mem_connectedComponentIn (mem_image_of_mem j hs₀)) fun s hs => ?_
      · refine hj.isInducing.isPreconnected_image.1 ?_
        rw [image_preimage_eq_of_subset ((connectedComponentIn_subset _ _).trans
          (image_subset_range _ _))]
        exact isPreconnected_connectedComponentIn
      · obtain ⟨s', hs', e⟩ := connectedComponentIn_subset _ _ hs
        rwa [← hj.injective e]
    · exact (isPreconnected_connectedComponentIn.image j
        hj.continuous.continuousOn).subset_connectedComponentIn
        ⟨s₀, mem_connectedComponentIn hs₀, rfl⟩
        (image_mono (connectedComponentIn_subset _ _)) ⟨s, hs, rfl⟩
  have hclopen : IsClopen (connectedComponentIn U s₀) :=
    ⟨hpre ▸ hK.isClosed.preimage hj.continuous, hU.connectedComponentIn⟩
  obtain ⟨z, hz, hz0⟩ := hmeet x hxS
  rw [connectedComponentIn_eq_image hxS] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  exact connectedComponentIn_subset U s₀
    (hclopen.connectedComponent_subset (mem_connectedComponentIn hs₀) hw) hz0

/-- Circles that are clopen parts of their union, in a π₁-injective set with torsion-free groups,
form a π₁-injective set unless one of them bounds a singular disc in the set. -/
theorem IsPi1Injective.of_circles_of_no_disc {M : Type} [TopologicalSpace M] [T2Space M]
    {Y A : Set M} (hY : IsPi1Injective Y)
    (htf : ∀ y : Y, IsMulTorsionFree (FundamentalGroup Y y)) (hAY : A ⊆ Y)
    (hcirc : ∀ x ∈ A, ∃ γ : C(Circle, M), Injective γ ∧ x ∈ range γ ∧ range γ ⊆ A ∧
      IsClopen (Subtype.val ⁻¹' range γ : Set A))
    (hno : ¬ ∃ F : ℂ → M, ContinuousOn F (closedBall 0 1) ∧ MapsTo F (closedBall 0 1) Y ∧
      InjOn F (sphere 0 1) ∧ F '' sphere 0 1 ⊆ A) :
    IsPi1Injective A := by
  rintro ⟨x, hx⟩
  obtain ⟨γ₀, hγ₀, ⟨z₀, hz₀⟩, hr₀, hclop⟩ := hcirc x hx
  let γ : C(Circle, M) := ⟨fun z => γ₀ (z₀ * z), by fun_prop⟩
  have hγ : Injective γ := fun a b e => mul_left_cancel (hγ₀ e)
  have hγ1 : γ 1 = x := by simp [γ, hz₀]
  have hrγ : range γ = range γ₀ := (Group.mulLeft_bijective z₀).2.range_comp γ₀
  have hr : range γ ⊆ A := hrγ ▸ hr₀
  let a : C(Circle, A) := ⟨fun z => ⟨γ z, hr ⟨z, rfl⟩⟩, by fun_prop⟩
  have ha1 : a 1 = (⟨x, hx⟩ : A) := Subtype.ext hγ1
  have he : IsClosedEmbedding γ := γ.continuous.isClosedEmbedding hγ
  refine (fundamentalGroup_map_injective_iff _ _).2 fun q hq => ?_
  induction q using Path.Homotopic.Quotient.ind with | mk p => ?_
  -- the loop runs in the circle
  have hpγ : ∀ t, (p t : M) ∈ range γ := fun t => hrγ ▸
    (isPreconnected_range p.continuous).subset_isClopen hclop
      ⟨p 0, mem_range_self 0, show (p 0 : M) ∈ range γ₀ from hrγ ▸ ⟨1, by rw [p.source, hγ1]⟩⟩
      (mem_range_self t)
  let l : Path (1 : Circle) 1 :=
    { toFun := fun t => he.isEmbedding.toHomeomorph.symm ⟨p t, hpγ t⟩
      continuous_toFun := by fun_prop
      source' := he.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (by simp [hγ1]))
      target' := he.isEmbedding.toHomeomorph.symm_apply_eq.2 (Subtype.ext (by simp [hγ1])) }
  have hlp : ∀ t, a (l t) = p t := fun t => Subtype.ext (show γ (l t) = _ from
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨(p t : M), hpγ t⟩))
  -- the circle in the set
  let b : C(Circle, Y) := ⟨fun z => ⟨γ z, hAY (hr ⟨z, rfl⟩)⟩, by fun_prop⟩
  have hbl : Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk l) b =
      Path.Homotopic.Quotient.refl (b 1) := by
    refine (fundamentalGroup_map_injective_iff _ _).1 (hY _) _ ?_
    rw [← Path.Homotopic.Quotient.map_comp]
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1
      ((Path.Homotopic.Quotient.mk_map p _).trans hq)
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun w => H w
        continuous_toFun := H.continuous
        map_zero_left := fun t => (H.apply_zero t).trans (congrArg Subtype.val (hlp t)).symm
        map_one_left := fun t => (H.apply_one t).trans (congrArg Subtype.val ha1).symm
        prop' := fun t w hw =>
          (H.prop' t w hw).trans (congrArg Subtype.val (hlp w)).symm }⟩
  obtain ⟨n, hn⟩ :=
    exists_zpow_circlePath (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [zpow_zero] at hn
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hn
    exact Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := fun w => a (H w)
        continuous_toFun := a.continuous.comp H.continuous
        map_zero_left := fun t => (congrArg a (H.apply_zero t)).trans (hlp t)
        map_one_left := fun t => (congrArg a (H.apply_one t)).trans ha1
        prop' := fun t w hw => (congrArg a (H.prop' t w hw)).trans (hlp w) }⟩
  -- otherwise the circle is null-homotopic and bounds a disc
  exfalso
  have h1 : FundamentalGroup.map b 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePath)) ^ n = 1 := by
    rw [← map_zpow]
    exact (congrArg _ hn.symm).trans hbl
  have := htf (b 1)
  have h2 : FundamentalGroup.map b 1
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circlePath)) = 1 :=
    zpow_left_injective hn0 (h1.trans (one_zpow n).symm)
  have hb : b.Nullhomotopic := by
    refine ⟨b 1, ?_⟩
    have hturn := homotopic_circleCurve (Path.Homotopic.Quotient.eq.1 h2)
    convert hturn using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
      obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, circlePath]
  obtain ⟨F, hF, hFm, hFe⟩ := Chartwise.exists_disc_of_nullhomotopic b hb
  refine hno ⟨F, hF, hFm, fun u hu v hv e => ?_, ?_⟩
  · have h3 : γ ⟨u, hu⟩ = γ ⟨v, hv⟩ :=
      (hFe ⟨u, hu⟩).symm.trans (e.trans (hFe ⟨v, hv⟩))
    exact congrArg Subtype.val (hγ h3)
  · rintro _ ⟨u, hu, rfl⟩
    exact (congrArg (· ∈ A) (hFe ⟨u, hu⟩)).mpr (hr ⟨_, rfl⟩)

variable [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}]
  [IsManifold (𝓡∂ 3) ∞ {x // 0 ≤ h x}] [CompactSpace {x // 0 ≤ h x}]

/-- The circles off the edge in which a π₁-injective surface, each component of which meets the
edge, is crossed are π₁-injective when none bounds a singular disc in it off the edge. -/
theorem isPi1Injective_meet_of_no_disc
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x | h x.1 = 0})
    {S T : Set {x // 0 ≤ h x}} (hS : IsSmoothTwoSidedSurface S) (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 {x // 0 ≤ h x}).Nonempty)
    {O S' T' : Set N} (hsub : {x | 0 ≤ h x} ⊆ O) (hS' : Subtype.val ⁻¹' S' = S)
    (hT' : Subtype.val ⁻¹' T' = T) (hY : HasPlaneCharts ↥(S' ∩ O)) {C : Crossing S' T' O}
    (hC : C.IsEdgeAdapted h)
    (hcirc : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, N), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O)
    (hno : ¬ ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      MapsTo F (closedBall 0 1) (S' ∩ {x | 0 < h x}) ∧ InjOn F (sphere 0 1) ∧
      F '' sphere 0 1 ⊆ T') :
    IsPi1Injective ((S ∩ T) \ {x | h x.1 = 0}) := by
  have hSp := hS.isProperlyEmbeddedSurface
  refine IsPi1Injective.of_circles_of_no_disc (Y := S ∩ manifoldInterior 3 {x // 0 ≤ h x})
    (fun y => ?_) (fun y => ?_) (fun x hx => ⟨hx.1.1, (pos_iff_mem_interior hbd x).2
      (x.2.lt_of_ne (Ne.symm hx.2))⟩) (fun x hx => ?_) ?_
  · let i : C(↥(S ∩ manifoldInterior 3 {x // 0 ≤ h x}), S) :=
      ⟨inclusion inter_subset_left, continuous_inclusion _⟩
    let j : C(S, {x // 0 ≤ h x}) := ⟨Subtype.val, continuous_subtype_val⟩
    have h12 : Injective (FundamentalGroup.map (j.comp i) y) := fun a b e => by
      refine hSp.interior_inclusion_injective y (hinj (i y) ?_)
      induction a using Path.Homotopic.Quotient.ind
      induction b using Path.Homotopic.Quotient.ind
      exact e
    exact h12
  · have := hS.isFreeGroup_fundamentalGroup hmeet (⟨y.1, y.2.1⟩ : S)
    have := isMulTorsionFree_of_isFreeGroup (G := FundamentalGroup S ⟨y.1, y.2.1⟩)
    exact (hSp.interior_inclusion_injective y).isMulTorsionFree _
  · have hxP : (x.1 : N) ∈ S' ∩ T' ∩ O := ⟨⟨hS'.ge hx.1.1, hT'.ge hx.1.2⟩, hsub x.2⟩
    obtain ⟨γ, hγ, hpγ, hr⟩ := hcirc _ hxP
    let γP : C(Circle, ↥(S' ∩ T' ∩ O)) := ⟨fun z => ⟨γ z, hr ⟨z, rfl⟩⟩, by fun_prop⟩
    obtain ⟨z₀, hz₀⟩ := hpγ
    have hpos : ∀ z, 0 < h (γ z) := fun z => (hC.nonneg (γP z)).lt_of_ne fun e =>
      hx.2 ((isPreconnected_range γP.continuous).subset_isClopen hC.isClopen_edge
        ⟨γP z, mem_range_self z, e.symm⟩ ⟨z₀, Subtype.ext hz₀⟩
        (a := (⟨x.1, hxP⟩ : ↥(S' ∩ T' ∩ O))))
    let γA : C(Circle, {x // 0 ≤ h x}) := ⟨fun z => ⟨γ z, (hpos z).le⟩, by fun_prop⟩
    refine ⟨γA, fun a b e => hγ (congrArg Subtype.val e), ⟨z₀, Subtype.ext hz₀⟩,
      range_subset_iff.2 fun z => ⟨⟨hS'.le (hr ⟨z, rfl⟩).1.1, hT'.le (hr ⟨z, rfl⟩).1.2⟩,
        (hpos z).ne'⟩, ?_⟩
    have hclop := C.isClopen_of_mem_circlesIn hY (c := range γ) ⟨γ, hγ, rfl, hr⟩
    let k : ↥((S ∩ T) \ {x | h x.1 = 0}) → ↥(S' ∩ T' ∩ O) := fun w =>
      ⟨w.1.1, ⟨hS'.ge w.2.1.1, hT'.ge w.2.1.2⟩, hsub w.1.2⟩
    convert hclop.preimage (f := k) (by fun_prop) using 1
    ext w
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  rintro ⟨F, hF, hFm, hFi, hFA⟩
  refine hno ⟨fun z => (F z).1, continuous_subtype_val.comp_continuousOn hF,
    fun z hz => ⟨hS'.ge (hFm hz).1, (pos_iff_mem_interior hbd _).1 (hFm hz).2⟩,
    fun u hu v hv e => hFi hu hv (Subtype.ext e), ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact hT'.ge (hFA ⟨u, hu, rfl⟩).1.2

end Canon

end
