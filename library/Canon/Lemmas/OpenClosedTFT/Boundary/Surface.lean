/-
The free arc system of a surface with marked half plane charts.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.Edge

/-!
# The free boundary of a surface with marked half plane charts

Let a compact oriented surface with boundary carry finitely many orientation-preserving half
plane charts with disjoint ranges; the segment `[-1, 1]` of the edge of a chart stands for a
black interval.  The free boundary is the boundary without the open segments.  It is an arc
system: from the point `-1` of one chart it runs to the point `1` of the next one.  Its windows
are the boundary circles without a segment, and the cycles of its successor the other circles.

## Main definitions and results

* `OpenClosedTFT.freeBoundary`: the free boundary.
* `OpenClosedTFT.exists_freeBoundary_homeomorph`: it is the free part of the arcs in the base
  of a collar.
* `OpenClosedTFT.exists_boundaryArcs`: it is an arc system; windows and cycles.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type*}

/-- The free boundary: the boundary points outside the open segments of the charts. -/
def freeBoundary (e : ι → EuclideanHalfSpace 2 → S) : Set S :=
  {x | x ∈ (𝓡∂ 2).boundary S ∧ ∀ i, ∀ u ∈ Ioo (-1 : ℝ) 1, e i (edgePoint u) ≠ x}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The free boundary in a collar.**  If the arcs of a family in the base of a collar are, at
the bottom of the collar, the edges of the charts run by decreasing edge coordinate, the free
part of the family is the free boundary. -/
theorem exists_freeBoundary_homeomorph [Finite ι] {N : BordismB.ClosedOrientedManifold 1}
    {c : EuclideanHalfSpace 1 × N.carrier → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    (hb : (𝓡∂ 2).boundary S = c '' {p | p.1.1 0 = 0}) {e : ι → EuclideanHalfSpace 2 → S}
    (F : ArcFamily N ι) (hF : ∀ i t, c (⟨0, le_rfl⟩, F.arc i t) = e i (edgePoint (-t))) :
    ∃ φ : F.free ≃ₜ freeBoundary e, ∀ x, (φ x : S) = c (⟨0, le_rfl⟩, x.1) := by
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩ with hz
  have hbinj : Injective fun x => c (z, x) := fun x y h => (Prod.ext_iff.1 (hci h)).2
  have hmem : ∀ x, c (z, x) ∈ freeBoundary e ↔ x ∈ F.free := fun x => by
    constructor
    · exact fun h i t ht e' => h.2 i (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
        ((hF i t).symm.trans (congrArg (fun x => c (z, x)) e'))
    · refine fun h => ⟨by rw [hb]; exact ⟨(z, x), rfl, rfl⟩, fun i u hu e' => ?_⟩
      refine h i (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ (hbinj ?_)
      show c (z, F.arc i (-u)) = c (z, x)
      rw [hF, neg_neg, e']
  have hsurj : ∀ x ∈ freeBoundary e, ∃ y, c (z, y) = x := fun x hx => by
    have h := hx.1
    rw [hb] at h
    obtain ⟨⟨p, y⟩, hp, rfl⟩ := h
    refine ⟨y, congrArg c (Prod.ext (Subtype.ext ?_) rfl)⟩
    ext k
    fin_cases k
    exact hp.symm
  have hcont : Continuous fun x : F.free => (⟨c (z, x.1), (hmem x.1).2 x.2⟩ : freeBoundary e) :=
    (hc.contMDiff.continuous.comp
      (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
  have hFc : CompactSpace F.free := by
    have hcl : IsClosed F.circleArcs.free := by
      have hopen : IsOpen (⋃ i, {F.circleArcs.comp i} ×ˢ
          (Circle.exp '' Ioo (F.circleArcs.lo i) (F.circleArcs.hi i))) :=
        isOpen_iUnion fun i => (isOpen_discrete _).prod
          (isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo)
      convert hopen.isClosed_compl using 1
      ext ⟨k, w⟩
      simp only [CircleArcs.free, mem_ofPred, mem_compl_iff, mem_iUnion, mem_prod,
        mem_singleton_iff, mem_image, Prod.mk.injEq, ne_eq]
      grind
    have : LocallyConnectedSpace N.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) N.carrier
    have := isCompact_iff_compactSpace.1 hcl.isCompact
    exact F.freeHomeomorph.compactSpace
  let φ : F.free ≃ₜ freeBoundary e := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨fun x y h => Subtype.ext (hbinj (congrArg Subtype.val h)),
      fun ⟨x, hx⟩ => by
        obtain ⟨y, rfl⟩ := hsurj x hx
        exact ⟨⟨y, (hmem y).1 hx⟩, rfl⟩⟩) hcont
  exact ⟨φ, fun _ => rfl⟩

/-- **The free boundary is an arc system.**  From the point `-1` of a chart it runs to the point
`1` of its successor.  Two intervals are on one cycle exactly if their segments lie on one
boundary circle, and the windows are the boundary circles without segments. -/
theorem exists_boundaryArcs [CompactSpace S] [Finite ι] (o : Manifold.Orientation (𝓡∂ 2) S)
    {N : BordismB.ClosedOrientedManifold 1} {c : EuclideanHalfSpace 1 × N.carrier → S}
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (hci : Injective c)
    (hco : (BordismB.halfLine.prod N.orientation).Reverses o c)
    (hb : (𝓡∂ 2).boundary S = c '' {p | p.1.1 0 = 0})
    {e : ι → EuclideanHalfSpace 2 → S}
    (he : ∀ i, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (e i)) (hei : ∀ i, Injective (e i))
    (heo : ∀ i, planeOrientation.Preserves o (e i))
    (hd : Pairwise fun i j => Disjoint (range (e i)) (range (e j))) :
    ∃ (A : BoundaryArcs (freeBoundary e) ι) (comp : ι → ConnectedComponents N.carrier),
      (∀ i, (A.start i : S) = e i (edgePoint 1)) ∧
      (∀ i, (A.finish i : S) = e i (edgePoint (-1))) ∧
      (∀ i, ∃ x, ConnectedComponents.mk x = comp i ∧ c (⟨0, le_rfl⟩, x) = e i (edgePoint 0)) ∧
      (∀ i j, A.succ.SameCycle i j ↔ comp i = comp j) ∧
      ∃ w : {k // ∀ i, comp i ≠ k} ≃ A.Window, ∀ k, ∃ x : freeBoundary e,
        ConnectedComponents.mk x = (w k).1 ∧
          ∃ y, ConnectedComponents.mk y = k.1 ∧ c (⟨0, le_rfl⟩, y) = x := by
  choose a ha using fun i u => exists_bottom_edge hb (he i) u
  set z : EuclideanHalfSpace 1 := ⟨0, le_rfl⟩ with hz
  have hbinj : Injective fun x => c (z, x) := fun x y h => (Prod.ext_iff.1 (hci h)).2
  let F : ArcFamily N ι :=
    { arc := fun i t => a i (-t)
      positive := fun i => isPositiveArc_edge hc hci hco (he i) (hei i) (heo i) (ha i)
      disjoint := fun i j s _ t _ h => by
        by_contra hne
        exact Set.disjoint_left.1 (hd hne) ⟨edgePoint (-s), (ha i (-s)).symm⟩
          ⟨edgePoint (-t), (ha j (-t)).symm.trans (congrArg (fun x => c (z, x)) h).symm⟩ }
  obtain ⟨φ, hφ⟩ := exists_freeBoundary_homeomorph hc hci hb F fun i t => ha i (-t)
  refine ⟨F.boundaryArcs.map φ (Equiv.refl ι), F.comp, fun i => ?_, fun i => ?_, fun i => ?_,
    fun i j => ?_, ?_⟩
  · show (φ (F.boundaryArcs.start i) : S) = _
    rw [hφ, F.boundaryArcs_start]
    show c (z, a i (- -1)) = _
    rw [neg_neg, ha]
  · show (φ (F.boundaryArcs.finish i) : S) = _
    rw [hφ, F.boundaryArcs_finish]
    exact ha i (-1)
  · refine ⟨a i (-0), ?_, by rw [neg_zero, ha]⟩
    change ConnectedComponents.mk (F.arc i 0) = _
    rw [F.arc_eq i (by norm_num)]
    exact N.mk_param _ _
  · rw [BoundaryArcs.map_succ, F.boundaryArcs_succ]
    exact F.circleArcs.sameCycle_succ_iff i j
  · refine ⟨F.windowEquiv.trans (F.boundaryArcs.windowCongr _ φ (Equiv.refl ι) fun _ => rfl),
      fun k => ⟨φ (F.freeHomeomorph ⟨(k.1, 1), F.circleArcs.mem_free_of_comp_ne k.2 1⟩), rfl,
        N.param k.1 1, N.mk_param _ _,
        (hφ (F.freeHomeomorph ⟨(k.1, 1), F.circleArcs.mem_free_of_comp_ne k.2 1⟩)).symm⟩⟩

end OpenClosedTFT
