/-
Marked surfaces with the same datum are equivalent.
-/
import Canon.Lemmas.OpenClosedTFT.Smoothing.Classification
import Canon.Lemmas.OpenClosedTFT.Marked.ExistsDatum
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.GluedManifold

/-!
# The classification of marked surfaces by their data

Two marked surfaces with finitely many circles and intervals which have the same datum are
equivalent.  Corresponding components of the opened surfaces are classified by their boundary
circles, the successor of the segments and the Euler characteristic; the diffeomorphisms of the
components together are one of the opened surfaces, which is read back on the surfaces with
corners.

## Main results

* `OpenClosedTFT.MarkedSurface.exists_componentCollar`: the adapted collar of a component.
* `OpenClosedTFT.MarkedSurface.HasNamedDatum.exists_diffeomorph`,
  `OpenClosedTFT.MarkedSurface.HasDatum.equiv`: the classification.
-/

open Set Filter Function Topology Manifold
open scoped ContDiff Manifold

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α) [Finite α]

/-- The circle collar `c`, read in the opened surface over the circle. -/
def circleChart (c : γ) (q : EuclideanHalfSpace 1 × Circle) : M.openings.Opened :=
  M.openings.toOpened (M.circleCollar c (q.1, Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ q.2))

omit [Finite α] in
/-- A circle collar avoids the corners. -/
theorem circleCollar_mem_regular (c : γ)
    (p : EuclideanHalfSpace 1 × Manifold.OverHalfSpace 1 Circle) :
    M.circleCollar c p ∈ M.openings.regular := fun h => by
  obtain ⟨a, q, -, hq⟩ := mem_iUnion.1 h
  exact Set.disjoint_left.1 (M.disjoint_circle_interval c a) ⟨p, rfl⟩ ⟨q, hq⟩

/-- The identity of the circle, times the half line, is a local diffeomorphism. -/
theorem isLocalDiffeomorph_halfLine_prod_overHalfSpace :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) quarterPlane ∞
      (fun q : EuclideanHalfSpace 1 × Circle =>
        (q.1, Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ q.2)) :=
  IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).isLocalDiffeomorph

/-- The circle collars in the opened surface are local diffeomorphisms. -/
theorem isLocalDiffeomorph_circleChart (c : γ) :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (M.circleChart c) := fun q =>
  ((isLocalDiffeomorph_halfLine_prod_overHalfSpace q).comp (K := quarterPlane) (P := M.carrier)
    (M.isLocalDiffeomorph_circleCollar c _)).comp (K := 𝓡∂ 2) (P := M.openings.Opened)
    (M.openings.isLocalDiffeomorphAt_toOpened (M.circleCollar_mem_regular c _))

/-- The circle collars in the opened surface preserve orientation. -/
theorem preserves_circleChart {o : Manifold.Orientation (𝓡∂ 2) M.openings.Opened}
    (ho : ∀ z, z ∈ M.openings.regular → M.orientation.PreservesAt o M.openings.toOpened z)
    (c : γ) :
    (BordismB.halfLine.prod BordismB.circle.orientation).Preserves o (M.circleChart c) := by
  intro q
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : (BordismB.halfLine.prod BordismB.circle.orientation).PreservesAt
      (BordismB.halfLine.prod (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation))
      (Prod.map id (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞)) q :=
    Manifold.Orientation.Preserves.prodMap (Manifold.Orientation.Preserves.id BordismB.halfLine)
      (ModelChange.preserves_equiv _ _ Surface.circleOrientation) mdifferentiable_id
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).mdifferentiable hn) q
  have hd1 := (isLocalDiffeomorph_halfLine_prod_overHalfSpace q).mdifferentiableAt hn
  have hd2 := (M.isLocalDiffeomorph_circleCollar c
    (q.1, Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ q.2)).mdifferentiableAt hn
  exact Manifold.Orientation.PreservesAt.comp (g := M.openings.toOpened)
    (ho _ (M.circleCollar_mem_regular c _))
    ((M.preserves_circleCollar c _).comp h1 hd2 hd1)
    ((M.openings.isLocalDiffeomorphAt_toOpened (M.circleCollar_mem_regular c _)).mdifferentiableAt
      hn) (hd2.comp q hd1)

omit [Finite α] in
/-- The circle collars in the opened surface are injective. -/
theorem injective_circleChart (c : γ) : Injective (M.circleChart c) :=
  (M.injective_circleCollar c).comp
    (injective_id.prodMap (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).injective)

/-- A component of the opened surface. -/
def componentOpens (q : ConnectedComponents M.carrier) :
    TopologicalSpace.Opens M.openings.Opened :=
  haveI : LocallyConnectedSpace M.openings.Opened :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
  ⟨M.component q, by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe (α := M.openings.Opened) q
    show IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set M.openings.Opened)
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent⟩

/-- A component is connected. -/
theorem connectedSpace_componentOpens (q : ConnectedComponents M.carrier) :
    ConnectedSpace (M.componentOpens q) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  refine Subtype.connectedSpace ?_
  show IsConnected (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set M.carrier)
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

/-- A component is compact. -/
theorem compactSpace_componentOpens (q : ConnectedComponents M.carrier) :
    CompactSpace (M.componentOpens q) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  show IsClosed (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} : Set M.carrier)
  rw [connectedComponents_preimage_singleton]
  exact isClosed_connectedComponent

/-- The half plane chart of an interval lies in the component of the interval. -/
theorem opened_mem_componentOpens {q : ConnectedComponents M.carrier} {a : α}
    (ha : ∀ s, ConnectedComponents.mk (M.intervalEnd a s) = q) (y : EuclideanHalfSpace 2) :
    M.openings.opened a y ∈ M.componentOpens q := by
  have : PreconnectedSpace (EuclideanHalfSpace 2) :=
    Subtype.preconnectedSpace (EuclideanHalfSpace.convex.isPreconnected)
  refine (mk_eq_mk_of_preconnectedSpace (M.openings.isOpenEmbedding_opened a).continuous y
    (edgePoint (-Real.cos (Real.pi * (0 : Icc (0 : ℝ) 1))))).trans ?_
  rw [M.opened_edgePoint]
  exact ha 0

/-- A circle collar lies in the component of the circle. -/
theorem circleChart_mem_componentOpens {q : ConnectedComponents M.carrier} {c : γ}
    (hc : ∀ z, ConnectedComponents.mk (M.circleEnd c z) = q)
    (p : EuclideanHalfSpace 1 × Circle) : M.circleChart c p ∈ M.componentOpens q := by
  have : PreconnectedSpace (EuclideanHalfSpace 1) :=
    Subtype.preconnectedSpace (EuclideanHalfSpace.convex.isPreconnected)
  exact (mk_eq_mk_of_preconnectedSpace (M.isLocalDiffeomorph_circleChart c).contMDiff.continuous p
    (halfLineMk 0, 1)).trans (hc (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1))

/-- The half plane chart of an interval, read in its component. -/
def intervalIn {q : ConnectedComponents M.carrier} {a : α}
    (ha : ∀ s, ConnectedComponents.mk (M.intervalEnd a s) = q) (y : EuclideanHalfSpace 2) :
    M.componentOpens q :=
  ⟨M.openings.opened a y, M.opened_mem_componentOpens ha y⟩

/-- The circle collar, read in its component. -/
def circleIn {q : ConnectedComponents M.carrier} {c : γ}
    (hc : ∀ z, ConnectedComponents.mk (M.circleEnd c z) = q)
    (p : EuclideanHalfSpace 1 × Circle) : M.componentOpens q :=
  ⟨M.circleChart c p, M.circleChart_mem_componentOpens hc p⟩

/-- **The adapted collar of a component.**  Against the successor of the datum it runs through
the segments, and the number of boundary circles and the Euler characteristic of the component
are those of the datum. -/
theorem exists_componentCollar [Finite γ] {d : SurfaceDatum.{0, 0, 0} γ α}
    (e : d.Comp ≃ ConnectedComponents M.carrier) (A : BoundaryArcs M.free α)
    (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (hsucc : A.succ = d.succ)
    (hc : ∀ c z, ConnectedComponents.mk (M.circleEnd c z) = e (d.circ c))
    (hi : ∀ a s, ConnectedComponents.mk (M.intervalEnd a s) = e (d.intv a))
    (hw : ∀ p, d.windows p = Nat.card {w : A.Window //
        Continuous.connectedComponentsMap continuous_subtype_val w.1 = e p} ∧
      AlgebraicTopology.eulerCharacteristic (M.component (e p)) = d.eulerChar p)
    {o : Manifold.Orientation (𝓡∂ 2) M.openings.Opened}
    (ho : ∀ z, z ∈ M.openings.regular → M.orientation.PreservesAt o M.openings.toOpened z)
    (hoe : ∀ a, planeOrientation.Preserves o (M.openings.opened a)) (p : d.Comp) :
    ∃ C : AdaptedCollar (o.restrictOpens (M.componentOpens (e p)))
        (fun a : {a // d.intv a = p} => M.intervalIn (q := e p)
          fun s => (hi a.1 s).trans (congrArg e a.2))
        (fun c : {c // d.circ c = p} => M.circleIn (q := e p)
          fun z => (hc c.1 z).trans (congrArg e c.2)),
      (∀ i, d.succ (C.arcs.circleArcs.boundaryArcs.succ i).1 = i.1) ∧
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary (M.componentOpens (e p)))) =
        (d.circ ⁻¹' {p}).ncard + d.windows p + SurfaceDatum.cycleCount d.succ (d.intv ⁻¹' {p}) ∧
      AlgebraicTopology.eulerCharacteristic (M.componentOpens (e p)) = d.eulerChar p := by
  have : CompactSpace (M.componentOpens (e p)) := M.compactSpace_componentOpens _
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
    (M.componentOpens (e p))
  have hee : ∀ a : {a // d.intv a = p}, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞
      (M.intervalIn (q := e p) fun s => (hi a.1 s).trans (congrArg e a.2)) := fun a y =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
      (M.openings.isLocalDiffeomorph_opened a.1 y)
  have hdd : ∀ c : {c // d.circ c = p}, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞
      (M.circleIn (q := e p) fun z => (hc c.1 z).trans (congrArg e c.2)) := fun c y =>
    Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _)
      (M.isLocalDiffeomorph_circleChart c.1 y)
  obtain ⟨C⟩ := nonempty_adaptedCollar (o.restrictOpens (M.componentOpens (e p))) hee
    (fun a y z h => M.openings.injective_opened a.1 (congrArg Subtype.val h))
    (fun a y => Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o.restrictOpens_preserves _ _) (hoe a.1 y) ((hval _).mdifferentiableAt hn)
      ((hee a y).mdifferentiableAt hn))
    (fun a b hab => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
      Set.disjoint_left.1 (M.openings.disjoint_range_opened fun h => hab (Subtype.ext h))
        ⟨y, rfl⟩ ⟨z, congrArg Subtype.val (hz.trans hy.symm)⟩)
    hdd
    (fun c y z h => M.injective_circleChart c.1 (congrArg Subtype.val h))
    (fun c y => Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o.restrictOpens_preserves _ _) (M.preserves_circleChart ho c.1 y)
      ((hval _).mdifferentiableAt hn) ((hdd c y).mdifferentiableAt hn))
    (fun b c hbc => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
      Set.disjoint_left.1 (M.disjoint_circle fun h => hbc (Subtype.ext h))
        ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hz.trans hy.symm)⟩)
    (fun a c => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
      Set.disjoint_left.1 (M.disjoint_circle_interval c.1 a.1)
        ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hy.trans hz.symm)⟩)
  refine ⟨C, fun i => ?_, ?_, ?_⟩
  · -- the successor
    set F := C.arcs
    let f : F.free → M.carrier := fun x =>
      M.openings.ofOpened (C.collar (halfLineMk 0, x.1)).1
    have hfc : Continuous f := (continuous_subtype_val : Continuous
        (Subtype.val : M.componentOpens (e p) → M.openings.Opened)).comp
      (C.isLocalDiffeomorph_collar.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_subtype_val))
    have hedge : ∀ x, f x ∈ M.edge := fun x => by
      refine (M.toOpened_mem_boundary_iff (f x)).1
        (((hval (C.collar (halfLineMk 0, x.1))).isBoundaryPoint_iff hn).1 ?_)
      show C.collar (halfLineMk 0, x.1) ∈ (𝓡∂ 2).boundary (M.componentOpens (e p))
      rw [C.boundary_eq]
      exact ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩
    have hgap : ∀ x a (s : Icc (0 : ℝ) 1), (s : ℝ) ∈ Ioo (0 : ℝ) 1 →
        M.intervalEnd a s ≠ f x := by
      intro x a s hs' hx
      have ha : d.intv a = p := by
        refine e.injective ((hi a s).symm.trans ?_)
        rw [hx]
        exact (C.collar (halfLineMk 0, x.1)).2
      have hcos : Real.cos (Real.pi * s) ∈ Ioo (-1 : ℝ) 1 := by
        have hpi := Real.pi_pos
        refine ⟨?_, ?_⟩
        · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi
            (x := Real.pi * s) (y := Real.pi) (by nlinarith [hs'.1]) le_rfl (by nlinarith [hs'.2])
        · simpa using Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi * s) le_rfl
            (by nlinarith [hs'.2]) (by nlinarith [hs'.1])
      refine x.2 ⟨a, ha⟩ _ hcos (Prod.ext_iff.1 (C.injective_collar
        (a₁ := (halfLineMk 0, F.arc ⟨a, ha⟩ (Real.cos (Real.pi * s))))
        (a₂ := (halfLineMk 0, x.1)) ?_)).2
      rw [C.collar_arc]
      exact Subtype.ext ((M.opened_edgePoint a s).trans hx)
    have hmem : ∀ x ∈ connectedComponent (F.boundaryArcs.finish i),
        f x ∈ M.free := by
      intro x hx
      refine M.mem_free_iff.2 ⟨hedge x, fun c z hz => ?_, hgap x⟩
      have hclopen := (M.isClopen_circleEnd c).preimage (hfc.subtype_mk hedge)
      have hfin := hclopen.connectedComponent_subset
        (show x ∈ (fun y => (⟨f y, hedge y⟩ : M.edge)) ⁻¹' _ from ⟨z, hz⟩)
        (connectedComponent_eq hx ▸ mem_connectedComponent)
      obtain ⟨w, hw'⟩ := hfin
      refine Set.disjoint_left.1 (M.disjoint_circle_interval c i.1) ⟨_, hw'⟩
        ⟨(halfLineMk 0, 0), ?_⟩
      show M.intervalEnd i.1 0 = M.openings.ofOpened (C.collar _).1
      rw [F.boundaryArcs_finish, C.collar_arc]
      refine (M.opened_edgePoint i.1 0).symm.trans ?_
      simp [intervalIn, CornerOpenings.ofOpened]
    set j := F.circleArcs.boundaryArcs.succ i with hj
    have hj' := F.boundaryArcs.mk_finish_eq_mk_start_succ i
    rw [F.boundaryArcs_succ, ← hj, ConnectedComponents.coe_eq_coe'] at hj'
    rw [← hsucc, A.succ_eq_iff]
    have hK : PreconnectedSpace (connectedComponent (F.boundaryArcs.finish i)) :=
      Subtype.preconnectedSpace isPreconnected_connectedComponent
    have hgc : Continuous fun x : connectedComponent (F.boundaryArcs.finish i) =>
        (⟨f x.1, hmem x.1 x.2⟩ : M.free) := (hfc.comp continuous_subtype_val).subtype_mk _
    have hstart : F.boundaryArcs.start j ∈ connectedComponent (F.boundaryArcs.finish i) :=
      connectedComponent_eq hj' ▸ mem_connectedComponent
    convert mk_eq_mk_of_preconnectedSpace hgc ⟨_, hstart⟩ ⟨_, mem_connectedComponent⟩ using 2 <;>
      refine Subtype.ext ?_
    · show _ = M.openings.ofOpened (C.collar _).1
      rw [hf, F.boundaryArcs_start, C.collar_arc]
      refine (M.opened_edgePoint j.1 1).symm.trans ?_
      simp [intervalIn, CornerOpenings.ofOpened]
    · show _ = M.openings.ofOpened (C.collar _).1
      rw [hs, F.boundaryArcs_finish, C.collar_arc]
      refine (M.opened_edgePoint i.1 0).symm.trans ?_
      simp [intervalIn, CornerOpenings.ofOpened]
  · -- the boundary circles
    have : LocallyConnectedSpace M.openings.Opened :=
      ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) _
    refine (card_boundaryComponents_eq (S := M.openings.Opened)
      (show ConnectedComponents M.openings.Opened from e p) (M.componentOpens (e p)) rfl).trans ?_
    have hset : (𝓡∂ 2).boundary M.openings.Opened = M.openings.ofOpened ⁻¹' M.edge :=
      Set.ext fun z => M.toOpened_mem_boundary_iff z
    rw [hset]
    obtain ⟨B, hBs, hBf, -, circ, intv, hBc, hBi, -, hcount⟩ := M.exists_boundaryCount
    have hB : B = A := by
      obtain ⟨s₁, f₁, _, _⟩ := A
      obtain ⟨s₂, f₂, _, _⟩ := B
      obtain rfl : s₂ = s₁ := funext fun a => Subtype.ext ((hBs a).trans (hs a).symm)
      obtain rfl : f₂ = f₁ := funext fun a => Subtype.ext ((hBf a).trans (hf a).symm)
      rfl
    subst hB
    refine (hcount (e p)).trans ?_
    rw [hsucc, (hw p).1, show circ ⁻¹' {e p} = d.circ ⁻¹' {p} from Set.ext fun c => ?_,
      show intv ⁻¹' {e p} = d.intv ⁻¹' {p} from Set.ext fun a => ?_]
    · rfl
    · rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff,
        ← hBi a 0, hi a 0, e.apply_eq_iff_eq]
    · rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff,
        ← hBc c (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1), hc, e.apply_eq_iff_eq]
  · exact (hw p).2

/-- **Marked surfaces with the same datum are diffeomorphic**, by an orientation-preserving
diffeomorphism that respects the marks and carries each component to the component of its name. -/
theorem HasNamedDatum.exists_diffeomorph [Finite γ] {M M' : MarkedSurface γ α}
    {d : SurfaceDatum.{0, 0, 0} γ α} {e : d.Comp ≃ ConnectedComponents M.carrier}
    {e' : d.Comp ≃ ConnectedComponents M'.carrier} (hM : M.HasNamedDatum d e)
    (hM' : M'.HasNamedDatum d e') :
    ∃ ψ : M.carrier ≃ₘ^∞⟮quarterPlane, quarterPlane⟯ M'.carrier,
      M.orientation.Preserves M'.orientation ψ ∧ (∀ c z, ψ (M.circleEnd c z) = M'.circleEnd c z) ∧
        (∀ a s, ψ (M.intervalEnd a s) = M'.intervalEnd a s) ∧
          ∀ x, e'.symm (ConnectedComponents.mk (ψ x)) = e.symm (ConnectedComponents.mk x) := by
  classical
  obtain ⟨A, hs, hf, hsucc, hc, hi, hw⟩ := hM
  obtain ⟨A', hs', hf', hsucc', hc', hi', hw'⟩ := hM'
  obtain ⟨o, ho, hoe⟩ := M.exists_orientation_opened
  obtain ⟨o', ho', hoe'⟩ := M'.exists_orientation_opened
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcomp : ∀ p, ∃ F : M.componentOpens (e p) ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ M'.componentOpens (e' p),
      (o.restrictOpens _).Preserves (o'.restrictOpens _) F ∧
      (∀ a (ha : d.intv a = p), ∀ᶠ y in 𝓝ˢ planeSegment,
        F (M.intervalIn (fun s => (hi a s).trans (congrArg e ha)) y) =
          M'.intervalIn (fun s => (hi' a s).trans (congrArg e' ha)) y) ∧
      ∀ c (hcp : d.circ c = p) z, F (M.circleIn (fun z => (hc c z).trans (congrArg e hcp))
          (halfLineMk 0, z)) =
        M'.circleIn (fun z => (hc' c z).trans (congrArg e' hcp)) (halfLineMk 0, z) := by
    intro p
    have := M.compactSpace_componentOpens (e p)
    have := M'.compactSpace_componentOpens (e' p)
    have := M.connectedSpace_componentOpens (e p)
    have := M'.connectedSpace_componentOpens (e' p)
    obtain ⟨C, hCs, hCb, hCχ⟩ := M.exists_componentCollar e A hs hf hsucc hc hi hw ho hoe p
    obtain ⟨C', hCs', hCb', hCχ'⟩ :=
      M'.exists_componentCollar e' A' hs' hf' hsucc' hc' hi' hw' ho' hoe' p
    obtain ⟨F, hF, hFe, hFd⟩ := C.exists_diffeomorph C'
      (fun b c hbc => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
        Set.disjoint_left.1 (M.disjoint_circle fun h => hbc (Subtype.ext h))
          ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hz.trans hy.symm)⟩)
      (fun a c => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
        Set.disjoint_left.1 (M.disjoint_circle_interval c.1 a.1)
          ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hy.trans hz.symm)⟩)
      (fun b c hbc => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
        Set.disjoint_left.1 (M'.disjoint_circle fun h => hbc (Subtype.ext h))
          ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hz.trans hy.symm)⟩)
      (fun a c => Set.disjoint_left.2 fun x ⟨y, hy⟩ ⟨z, hz⟩ =>
        Set.disjoint_left.1 (M'.disjoint_circle_interval c.1 a.1)
          ⟨_, rfl⟩ ⟨_, congrArg Subtype.val (hy.trans hz.symm)⟩)
      (Equiv.ext fun i => Subtype.ext (d.succ.injective ((hCs i).trans (hCs' i).symm)))
      (hCb.trans hCb'.symm) (hCχ.trans hCχ'.symm)
    exact ⟨F, hF, fun a ha => hFe ⟨a, ha⟩, fun c hcp z => (hFd ⟨c, hcp⟩ z).self_of_nhds⟩
  choose F hF hFe hFd using hcomp
  -- the diffeomorphisms of the components together
  let π : M.openings.Opened → d.Comp := fun x => e.symm (ConnectedComponents.mk x)
  let Φ : M.openings.Opened → M'.openings.Opened := fun x =>
    (F (π x) ⟨x, (e.apply_symm_apply _).symm⟩).1
  have hΦ : ∀ p (x : M.componentOpens (e p)), Φ x.1 = (F p x).1 := by
    rintro p ⟨x, hx⟩
    obtain rfl : π x = p := e.symm_apply_eq.2 hx
    rfl
  have hval := fun p => Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
    (M.componentOpens (e p))
  have hval' := fun p => Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞)
    (M'.componentOpens (e' p))
  have hld : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ Φ := fun x =>
    Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
      (j' := Subtype.val ∘ F (π x)) (hval (π x) ⟨x, (e.apply_symm_apply _).symm⟩)
      (((F (π x)).isLocalDiffeomorph _).comp _ _ (hval' _ _))
      (Eventually.of_forall fun u => hΦ (π x) u)
  have hbij : Bijective Φ := by
    refine ⟨fun x y h => ?_, fun x' => ?_⟩
    · have hp : π x = π y := e'.injective <| by
        have hx := (F (π x) ⟨x, (e.apply_symm_apply _).symm⟩).2
        have hy := (F (π y) ⟨y, (e.apply_symm_apply _).symm⟩).2
        exact (Eq.symm hx).trans ((congrArg ConnectedComponents.mk h).trans hy)
      have hy : y ∈ M.componentOpens (e (π x)) := by
        rw [hp]
        exact (e.apply_symm_apply _).symm
      refine congrArg Subtype.val ((F (π x)).injective (a₁ := ⟨x, (e.apply_symm_apply _).symm⟩)
        (a₂ := ⟨y, hy⟩) (Subtype.ext ?_))
      exact ((hΦ _ ⟨x, (e.apply_symm_apply _).symm⟩).symm.trans h).trans (hΦ _ ⟨y, hy⟩)
    · let p := e'.symm (ConnectedComponents.mk x')
      refine ⟨((F p).symm ⟨x', (e'.apply_symm_apply _).symm⟩).1, ?_⟩
      rw [hΦ, Diffeomorph.apply_symm_apply]
  let Ψ := hld.diffeomorphOfBijective hbij
  have hΨ : o.Preserves o' Ψ := fun x => by
    let x₀ : M.componentOpens (e (π x)) := ⟨x, (e.apply_symm_apply _).symm⟩
    have h : (o.restrictOpens _).PreservesAt o' (Subtype.val ∘ F (π x)) x₀ :=
      Manifold.Orientation.PreservesAt.comp (o'.restrictOpens_preserves _ _) (hF _ x₀)
        ((hval' _ _).mdifferentiableAt hn) ((F _).isLocalDiffeomorph x₀ |>.mdifferentiableAt hn)
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Subtype.val)
      (o.restrictOpens_preserves _ x₀)
      (h.congr_of_eventuallyEq (Eventually.of_forall fun u => (hΦ (π x) u).symm))
      ((hld x).mdifferentiableAt hn) ((hval _ _).mdifferentiableAt hn)
  obtain ⟨ψ, hψ, hψo, hψi⟩ := CornerOpenings.exists_lift M.openings M'.openings ho ho' Ψ hΨ
    fun a => (hFe (d.intv a) a rfl).mono fun y hy =>
      (hΦ _ (M.intervalIn _ y)).trans (congrArg Subtype.val hy)
  refine ⟨ψ, hψo, fun c z => ?_, fun a s => (hψi a s).self_of_nhds, fun x => ?_⟩
  · obtain ⟨u, rfl⟩ := (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).surjective z
    rw [hψ]
    exact (hΦ _ (M.circleIn _ (halfLineMk 0, u))).trans
      (congrArg Subtype.val (hFd _ c rfl u))
  · rw [hψ]
    exact e'.symm_apply_eq.2 (F (π x) ⟨x, (e.apply_symm_apply _).symm⟩).2

/-- **Marked surfaces with the same datum are equivalent.** -/
theorem HasDatum.equiv [Finite γ] {M M' : MarkedSurface γ α} {d : SurfaceDatum.{0, 0, 0} γ α}
    (hM : M.HasDatum d) (hM' : M'.HasDatum d) : M.Equiv M' := by
  obtain ⟨e, hM⟩ := hM
  obtain ⟨e', hM'⟩ := hM'
  obtain ⟨ψ, hψ, hc, hi, -⟩ := hM.exists_diffeomorph hM'
  exact ⟨ψ, hψ, hc, hi⟩

end OpenClosedTFT.MarkedSurface
