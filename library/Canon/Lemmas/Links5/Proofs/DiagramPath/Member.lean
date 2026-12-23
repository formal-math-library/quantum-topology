import Canon.Lemmas.Links5.Proofs.DiagramPath.Upright

/-!
# Ribbon graphs in space with the stops of a diagram

Framed curves and squares in space that form a ribbon graph, end where the arcs of a diagram over
the plane do and are vertical near the faces are a diagram with the same ends. The diagrams of a
smooth family of such curves and squares are isotopic.

## Main definitions

* `Links5.DiagramPath.IsMember`: curves and squares form a ribbon graph with the stops of a diagram.
* `Links5.DiagramPath.IsMember.diagram`: the diagram that they are.

## Main statements

* `Links5.DiagramPath.isIsotopic_diagram`
* `Links5.DiagramPath.isMember_of_fits`, `Links5.DiagramPath.isIsotopic_of_fits`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Links5.DiagramPath

universe u v

open Canon Canon.Skein Canon.Skein.RibbonLevel

variable {V : Type u} {X Y : SkeinObject V (𝓡 2) Plane}

/-- A pair as a framed point of space. -/
def framed (x : Point × Point) : TangentBundle (𝓡 3) RibbonTangle.Space := ⟨x.1, x.2⟩

/-- Pairs are framed points in a smooth way. -/
theorem contMDiff_framed :
    ContMDiff 𝓘(ℝ, Point × Point) (𝓡 3).tangent ∞ framed :=
  contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ, RibbonTangle.Space)) (n := ∞)

/-- Smooth curves of framed points are smooth curves of pairs. -/
theorem contDiffOn_of_framed {e : ℝ → Point × Point} {s : Set ℝ}
    (h : ContMDiffOn 𝓘(ℝ) (𝓡 3).tangent ∞ (fun t => framed (e t)) s) : ContDiffOn ℝ ∞ e s :=
  contMDiffOn_iff_contDiffOn.1 ((contMDiff_tangentBundleModelSpaceHomeomorph
    (I := 𝓘(ℝ, RibbonTangle.Space)) (n := ∞)).comp_contMDiffOn h)

section Member

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] (T : SkeinDiagram X Y)

/-- Curves and squares in space with the colours and labels of a diagram. -/
def pieces (loop : Fin T.graph.numLoops → ℝ → Point × Point)
    (edge : Fin T.graph.numEdges → ℝ → Point × Point)
    (square : Fin T.graph.numCoupons → ℝ × ℝ → Point) :
    RibbonPieces V (CouponColour V) (𝓡 3) RibbonTangle.Space where
  numLoops := T.graph.numLoops
  numEdges := T.graph.numEdges
  numCoupons := T.graph.numCoupons
  loop i t := framed (loop i t)
  edge i t := framed (edge i t)
  coupon := square
  loopColour := T.graph.loopColour
  edgeColour := T.graph.edgeColour
  label := T.graph.label

/-- Curves and squares form a ribbon graph with the stops of a diagram, which is vertical at the
faces. -/
structure IsMember (loop : Fin T.graph.numLoops → ℝ → Point × Point)
    (edge : Fin T.graph.numEdges → ℝ → Point × Point)
    (square : Fin T.graph.numCoupons → ℝ × ℝ → Point) : Prop where
  valid : (pieces T loop edge square).IsValid
  loop_mem : ∀ i t, (loop i t).1 1 ∈ Ioo (-1 : ℝ) 1
  edge_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (edge i t).1 1 ∈ Ioo (-1 : ℝ) 1
  square_mem : ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, square c q 1 ∈ Ioo (-1 : ℝ) 1
  apply_end : ∀ i b p, diagramStop T (i, b) = .inl p →
    (edge i ((b : ℕ) : ℝ)).1 = square p.1 ((T.graph.label p.1).portPoint p.2)
  upright : ∀ i b y, diagramStop T (i, b) = .inr y →
    IsUprightAt (edge i) (derivWithin (fun u => (edge i u).1) (Icc 0 1)) b y

namespace IsMember

variable {T} {loop loop' : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge edge' : Fin T.graph.numEdges → ℝ → Point × Point}
  {square square' : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- The arcs of a member are smooth. -/
theorem contDiffOn (h : IsMember T loop edge square) (i) : ContDiffOn ℝ ∞ (edge i) (Icc 0 1) :=
  contDiffOn_of_framed (h.valid.smooth_edge i)

/-- The arcs of a member have velocities. -/
theorem hasDerivWithinAt (h : IsMember T loop edge square) (i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun u => (edge i u).1) (derivWithin (fun u => (edge i u).1) (Icc 0 1) t)
      (Icc 0 1) t :=
  ((h.contDiffOn i).fst.differentiableOn (by simp) t ht).hasDerivWithinAt

/-- The velocities of the arcs of a member are continuous. -/
theorem continuousOn_derivWithin (h : IsMember T loop edge square) (i) :
    ContinuousOn (derivWithin (fun u => (edge i u).1) (Icc 0 1)) (Icc 0 1) :=
  (h.contDiffOn i).fst.continuousOn_derivWithin (uniqueDiffOn_Icc one_pos) (by simp)

/-- The heights of an arc. -/
theorem height_mem (h : IsMember T loop edge square) (i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (edge i t).1 1 ∈ Ioo (-1 : ℝ) 1 ∨
      ∃ (b : Fin 2) (y : _), t = ((b : ℕ) : ℝ) ∧ diagramStop T (i, b) = .inr y := by
  have hb : ∀ b : Fin 2, t = ((b : ℕ) : ℝ) → (edge i t).1 1 ∈ Ioo (-1 : ℝ) 1 ∨
      ∃ (b : Fin 2) (y : _), t = ((b : ℕ) : ℝ) ∧ diagramStop T (i, b) = .inr y := fun b hb => by
    rcases hs : diagramStop T (i, b) with p | y
    · left
      rw [hb, h.apply_end i b p hs]
      exact h.square_mem _ _ ((T.graph.label p.1).portPoint_mem p.2)
    · exact .inr ⟨b, y, hb, hs⟩
  rcases ht.1.eq_or_lt with h0 | h0
  · exact hb 0 (by simp [← h0])
  rcases ht.2.eq_or_lt with h1 | h1
  · exact hb 1 (by simp [h1])
  · exact .inl (h.edge_mem i t ⟨h0, h1⟩)

/-- The arcs of a member lie between the faces. -/
theorem height_mem_Icc (h : IsMember T loop edge square) (i) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (edge i t).1 1 ∈ Icc (-1 : ℝ) 1 := by
  rcases h.height_mem i ht with h' | ⟨b, y, rfl, hy⟩
  · exact Ioo_subset_Icc_self h'
  · rw [(h.upright i b y hy).apply_end, objectData_eq]
    rcases y with j | j <;> simp

/-- Near the faces the arcs of two members run through the same framed points. -/
theorem eventually_exists_eq (h : IsMember T loop edge square)
    (h' : IsMember T loop' edge' square') : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      (edge i t).1 ∈ RibbonTangle.endStrips ε → ∃ t' ∈ Icc (0 : ℝ) 1, edge' i t' = edge i t ∧
        ∃ k : ℝ, 0 < k ∧ derivWithin (fun u => (edge i u).1) (Icc 0 1) t =
          k • derivWithin (fun u => (edge' i u).1) (Icc 0 1) t' := by
  refine eventually_all.2 fun i => ?_
  have := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun ε t => t ∈ Icc (0 : ℝ) 1 → (edge i t).1 ∈ RibbonTangle.endStrips ε →
      ∃ t' ∈ Icc (0 : ℝ) 1, edge' i t' = edge i t ∧ ∃ k : ℝ, 0 < k ∧
        derivWithin (fun u => (edge i u).1) (Icc 0 1) t =
          k • derivWithin (fun u => (edge' i u).1) (Icc 0 1) t') fun t ht => ?_
  · exact this.mono fun ε hε t ht => hε t ht ht
  rcases h.height_mem i ht with hh | ⟨b, y, rfl, hy⟩
  · have hc : ContinuousWithinAt (fun u => |(edge i u).1 1|) (Icc 0 1) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs.continuousAt.comp_continuousWithinAt
        (h.hasDerivWithinAt i ht).continuousWithinAt
    obtain ⟨m, hm, hm1⟩ := exists_between (abs_lt.2 hh)
    have h1 := eventually_nhdsWithin_iff.1 (hc.eventually (gt_mem_nhds hm))
    rw [nhds_prod_eq]
    filter_upwards [(gt_mem_nhds (sub_pos.2 hm1)).prod_mk h1] with z hz hzI hs
    have hs' : 1 - z.1 < |(edge i z.2).1 1| := hs
    linarith [hz.1, hz.2 hzI]
  · have h1 := eventually_nhdsWithin_iff.1 ((h.upright i b y hy).eventually_exists_eq
      (h'.upright i b y hy) (fun t => h.hasDerivWithinAt i) (fun t => h'.hasDerivWithinAt i)
      (h.continuousOn_derivWithin i) (h'.continuousOn_derivWithin i)
      (fun t => h.height_mem_Icc i) (h'.edge_mem i))
    rw [nhds_prod_eq]
    filter_upwards [h1.prod_inr (𝓝 (0 : ℝ))] with z hz hzI _ using hz hzI

/-- The velocities of the ribbon graph of a member are those of its arcs. -/
theorem velocity_toGraph (h : IsMember T loop edge square) (i : Fin T.graph.numEdges) (t : ℝ) :
    (h.valid.toGraph.velocity (.inr i) t : Point) =
      derivWithin (fun u => (edge i u).1) (Icc 0 1) t := by
  rw [← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin]
  rfl

/-- The circles and squares of a member are away from the faces. -/
theorem abs_height_lt (h : IsMember T loop edge square) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    (∀ i t, (loop i t).1 ∉ RibbonTangle.endStrips ε) ∧
      ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1, square c q ∉ RibbonTangle.endStrips ε := by
  have habs := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
  have hL := eventually_all.2 fun i => RibbonTangle.eventually_lt_one_sub
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (f := fun t => |(loop i t).1 1|)
    (habs.comp_continuousOn (contDiffOn_of_framed
      (h.valid.isFramedLinkBand.smooth i).contMDiffOn).fst.continuousOn)
    fun t _ => abs_lt.2 (h.loop_mem i t)
  have hC := eventually_all.2 fun c => RibbonTangle.eventually_lt_one_sub
    (isCompact_Icc (a := (0 : ℝ × ℝ)) (b := 1)) (f := fun q => |square c q 1|)
    (habs.comp (h.valid.smooth_coupon c).continuous).continuousOn
    fun q hq => abs_lt.2 (h.square_mem c q hq)
  filter_upwards [hL, hC] with ε h1 h2
  refine ⟨fun i t ht => ?_, fun c q hq ht => (h2 c q hq).not_gt ht⟩
  obtain ⟨u, hu, e⟩ := (h.valid.isFramedLinkBand.periodic i).exists_mem_Ico₀ one_pos t
  have e' : (loop i t).1 = (loop i u).1 := congrArg Bundle.TotalSpace.proj e
  rw [e'] at ht
  exact (h1 i u (Ico_subset_Icc_self hu)).not_gt ht

/-- Near the faces a member shows nothing that another one does not show. -/
theorem eventually_restrict_subset (h : IsMember T loop edge square)
    (h' : IsMember T loop' edge' square') : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ((RibbonPicture.ofGraph h.valid.toGraph).restrict (RibbonTangle.endStrips ε)).ribbons ⊆
        ((RibbonPicture.ofGraph h'.valid.toGraph).restrict (RibbonTangle.endStrips ε)).ribbons ∧
      ((RibbonPicture.ofGraph h.valid.toGraph).restrict
        (RibbonTangle.endStrips ε)).coupons = ∅ := by
  filter_upwards [h.abs_height_lt, nhdsWithin_le_nhds (h.eventually_exists_eq h')]
    with ε ⟨hl, hc⟩ he
  refine ⟨?_, eq_empty_iff_forall_notMem.2 ?_⟩
  · rintro d ⟨⟨e, t, ht, r, hr, rfl⟩, hd⟩
    refine ⟨?_, hd⟩
    rcases e with l | i
    · exact absurd hd (hl l t)
    · obtain ⟨t', ht', e1, k, hk, e2⟩ := he i t ht hd
      have e3 : r • (h.valid.toGraph.velocity (.inr i) t : Point) =
          (r * k) • (h'.valid.toGraph.velocity (.inr i) t' : Point) := by
        rw [mul_smul]
        exact congrArg (r • ·) ((h.velocity_toGraph i t).trans
          (e2.trans (congrArg (k • ·) (h'.velocity_toGraph i t').symm)))
      exact ⟨.inr i, t', ht', r * k, mul_pos hr hk, Prod.ext (congrArg framed e1.symm)
        (Prod.ext (congrArg₂ (fun x w => framed (x, w)) (congrArg Prod.fst e1.symm) e3) rfl)⟩
  · rintro _ ⟨⟨c, rfl⟩, p, hp⟩
    exact hc c p p.2 hp

/-- Members agree near the faces. -/
theorem exists_restrict_eq (h : IsMember T loop edge square)
    (h' : IsMember T loop' edge' square') : ∃ ε > (0 : ℝ),
    (RibbonPicture.ofGraph h.valid.toGraph).restrict (RibbonTangle.endStrips ε) =
      (RibbonPicture.ofGraph h'.valid.toGraph).restrict (RibbonTangle.endStrips ε) := by
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((h.eventually_restrict_subset h').and
    (h'.eventually_restrict_subset h)).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, Prod.ext (h1.1.antisymm h2.1) (h1.2.trans h2.2.symm)⟩

end IsMember

variable {T} {U : SkeinDiagram X Y} {loop : Fin T.graph.numLoops → ℝ → Point × Point}
  {edge : Fin T.graph.numEdges → ℝ → Point × Point}
  {square : Fin T.graph.numCoupons → ℝ × ℝ → Point}

/-- A diagram seen in space is a member. -/
theorem isMember_of_fits (h : Fits T U loop edge square) (hC : ∀ c, ContDiff ℝ ∞ (square c))
    (hs : ∀ i, ∀ b : Fin 2, (edge i ((b : ℕ) : ℝ)).1 = stopPoint T square (diagramStop T (i, b))) :
    IsMember T loop edge square := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
  have hv : (pieces T loop edge square).IsValid :=
    (cubeTangle U).isValid_pieces (P := pieces T loop edge square) eL eE eC h3
      (fun i t => congrArg framed (h4 i t)) (fun i t ht => congrArg framed (h5 i t ht)) h6
      (fun c => (hC c).contMDiff) h2
  refine ⟨hv, h.loop_height, fun i t => h.edge_height i, fun c q => h.square_height c,
    fun i b p hp => (hs i b).trans (by rw [hp]; rfl), fun i b y hy => ?_⟩
  exact isUprightAt_of_fits h ((hs i b).trans (by rw [hy])) fun t ht =>
    ((contDiffOn_of_framed (hv.smooth_edge i)).fst.differentiableOn (by simp) t ht).hasDerivWithinAt

variable (T) in
/-- The curves and squares of a diagram, seen in space, are a member. -/
theorem isMember_self : IsMember T (fun i t => spaceData ((cubeTangle T).loop i t))
    (fun i t => spaceData ((cubeTangle T).edge i t)) fun c p => (cubeTangle T).coupon c p :=
  isMember_of_fits fits_self
    (fun c => contMDiff_iff_contDiff.1 ((cubeTangle T).smooth_coupon c))
    fun i b => (diagramStop_spec T (i, b)).1

/-- A member agrees at the faces with the diagram. -/
theorem IsMember.agreesAtEnds (h : IsMember T loop edge square) :
    AgreesAtEnds (T.picture.map RibbonGraphCategory.cubePoint) h.valid.toGraph := by
  refine ⟨fun i (b : Fin 2) ⟨k, hk⟩ => ?_, ?_⟩
  · rcases hs : diagramStop T (i, b) with p | y
    · exact absurd ⟨p, h.apply_end i b p hs⟩ (h.valid.not_isAttached hk)
    · show |(edge i ((b : ℕ) : ℝ)).1 1| = 1
      rw [(h.upright i b y hs).apply_end, objectData_eq]
      rcases y with j | j <;> simp
  · rw [← ofGraph_cubeTangle]
    exact h.exists_restrict_eq (isMember_self T)

/-- The diagram of a member. -/
def IsMember.diagram (h : IsMember T loop edge square) : SkeinDiagram X Y :=
  toDiagram T h.valid.toGraph h.agreesAtEnds

end Member

section Isotopy

variable [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] {T U : SkeinDiagram X Y}

/-- The members of a smooth family give isotopic diagrams. -/
theorem isIsotopic_diagram {loop : Fin T.graph.numLoops → ℝ × ℝ → Point × Point}
    {edge : Fin T.graph.numEdges → ℝ × ℝ → Point × Point}
    {square : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → Point} (hL : ∀ i, ContDiff ℝ ∞ (loop i))
    (hE : ∀ i, ContDiffOn ℝ ∞ (edge i) (univ ×ˢ Icc 0 1)) (hC : ∀ c, ContDiff ℝ ∞ (square c))
    (h : ∀ s, IsMember T (fun i t => loop i (s, t)) (fun i t => edge i (s, t))
      fun c q => square c (s, q)) : (h 0).diagram.IsIsotopic (h 1).diagram := by
  have hT : ContMDiff (𝓡 3).tangent ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
      (tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint) :=
    SlabDiagram.contMDiff_slabPoint.contMDiff_tangentMap (m := ∞) (by simp)
  have hS : ∀ s, (h s).diagram.graph.HasPieces (h 0).diagram.graph
      (fun i t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint (framed (loop i (s, t))))
      (fun i t => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint (framed (edge i (s, t))))
      fun c q => SlabDiagram.slabPoint (square c (s, q)) := fun s =>
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  exact .rel _ _ ⟨fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint
      (framed (loop i p)), fun i p => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint
      (framed (edge i p)), fun c p => SlabDiagram.slabPoint (square c p),
    fun i => (hT.comp contMDiff_framed).comp (hL i).contMDiff,
    fun i => (hT.comp contMDiff_framed).comp_contMDiffOn (hE i).contMDiffOn,
    fun c => SlabDiagram.contMDiff_slabPoint.comp (hC c).contMDiff, fun s => ⟨_, hS s⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, hS 1⟩

/-- A diagram seen in space is isotopic to the diagram of the member that it is. -/
theorem isIsotopic_of_fits {loop : Fin T.graph.numLoops → ℝ → Point × Point}
    {edge : Fin T.graph.numEdges → ℝ → Point × Point}
    {square : Fin T.graph.numCoupons → ℝ × ℝ → Point} (h : Fits T U loop edge square)
    (hm : IsMember T loop edge square) : hm.diagram.IsIsotopic U := by
  obtain ⟨eL, eE, eC, h1, h2, h3, h4, h5, h6⟩ := id h
  have hb : ∀ b : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) (Plane × ℝ),
      tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint
        (tangentMap ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) RibbonGraphCategory.cubePoint b) = b := fun b => by
    rw [← comp_apply (f := tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) SlabDiagram.slabPoint),
      ← tangentMap_comp (SlabDiagram.contMDiff_slabPoint.mdifferentiable (by simp))
        (contMDiff_cubePoint.mdifferentiable (by simp)),
      show SlabDiagram.slabPoint ∘ RibbonGraphCategory.cubePoint = id from
        funext slabPoint_cubePoint, tangentMap_id]
    rfl
  refine SkeinDiagram.isIsotopic_of_hasPieces ⟨eL, eE, eC, h1, h2, h3, fun i t => ?_,
    fun i t ht => ?_, fun c p hp => ?_⟩
  · exact (hb _).symm.trans (congrArg (fun x => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ))
      SlabDiagram.slabPoint (framed x)) (h4 i t))
  · exact (hb _).symm.trans (congrArg (fun x => tangentMap (𝓡 3) ((𝓡 2).prod 𝓘(ℝ))
      SlabDiagram.slabPoint (framed x)) (h5 i t ht))
  · exact (slabPoint_cubePoint _).symm.trans (congrArg SlabDiagram.slabPoint (h6 c p hp))

end Isotopy

end Links5.DiagramPath
