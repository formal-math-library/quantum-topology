/-
The receivers of the groups collapsed after a cut.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.CollapsePlates
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.Kept
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PieceGrowth.PieceChildren
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.PurgeExists
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.EmbeddedRegions

/-!
# The receivers of collapsed groups

A cell from a prism that is no prism over a new lake has all curves in the old cell through both
ends, so that prism is not small when it is cut. Where an arc runs in a glued side of a prism
whose bounding curves cross both ends, the edges on either side of it lead to lakes. So when a
region of the chain of a group is glued along an arc to such a side, steady bridges put lakes
beyond both edges it shares with its neighbours in the chain, and then it has none: a plate that
receives from a prism has a single glued side.

## Main results

* `Pattern.IsNormal.kind_flip_next_along`: beside an arc in a prism the edges lead to lakes.
* `IsCollapseList.length_out_eq_one`: a region between two lakes is alone in its chain.
* `Pattern.IsNormal.twentyfour_le_weight_of_crossed`: a prism that is cut is not small.
* `Pattern.IsNormal.receivers_core_or_single`: the receivers, as the piece bound needs them.
* `Pattern.IsNormal.receivers_of_isLeafList`: the same for given groups with all leaves.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- A glued dart before a lake shares its edge with the partner only. -/
theorem HasSteadyBridges.eq_glue_of_circleSetoid (hs : C.HasSteadyBridges) {z z' : Fin C.size}
    (hz : C.kind z = .glued) (hf : C.kind (C.flip z) = .lake) (hz' : C.kind z' = .glued)
    (hne : z ≠ z') (h : circleSetoid C.flip C.glue z z') : z' = C.glue z := by
  have hfl : C.glue (C.flip z) = C.flip z := C.glue_eq_self (by simp [hf])
  have hgl : C.glue (C.flip (C.glue z)) = C.flip (C.glue z) :=
    C.glue_eq_self (by simp [hs z hz, hf])
  let S : Fin C.size → Prop := fun y =>
    y = z ∨ y = C.flip z ∨ y = C.glue z ∨ y = C.flip (C.glue z)
  have hcl : ∀ y, S y → S (C.flip y) ∧ S (C.glue y) := by
    rintro y (rfl | rfl | rfl | rfl) <;> constructor <;>
      simp [S, hfl, hgl, C.flip_flip, C.glue_glue]
  have hle : circleSetoid C.flip C.glue ≤ Setoid.ker S := circleSetoid_le
    (fun y => propext ⟨fun hy => (hcl y hy).1, fun hy => C.flip_flip y ▸ (hcl _ hy).1⟩)
    fun y => propext ⟨fun hy => (hcl y hy).2, fun hy => C.glue_glue y ▸ (hcl _ hy).2⟩
  rcases (iff_of_eq (hle h)).1 (Or.inl rfl) with e | rfl | e | rfl
  · exact absurd e.symm hne
  · rw [hf] at hz'
    cases hz'
  · exact e
  · rw [hs z hz, hf] at hz'
    cases hz'

/-- Backwards along a rim is forwards along the partner. -/
theorem glue_next_symm {d : Fin C.size} (hd : C.kind d = .glued) :
    C.glue (C.next.symm d) = C.next (C.glue d) := by
  have hp : C.kind (C.next.symm d) = .glued := by
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hd]
  have e : C.next (C.glue (C.next (C.next.symm d))) = C.glue (C.next.symm d) :=
    C.next_glue_next _ hp
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

/-- With steady bridges the neighbours of partners meet regions of the same kinds. -/
theorem HasSteadyBridges.kind_flip_neighbours (hs : C.HasSteadyBridges) {d : Fin C.size}
    (hd : C.kind d = .glued) :
    C.kind (C.flip (C.next (C.glue d))) = C.kind (C.flip (C.next.symm d)) ∧
      C.kind (C.flip (C.next.symm (C.glue d))) = C.kind (C.flip (C.next d)) := by
  have hp : C.kind (C.next.symm d) = .glued := by
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hd]
  have e₁ := glue_next_symm hd
  have hn : C.kind (C.next d) = .glued := by rw [next_apply, C.kind_next, hd]
  have e₂ : C.glue (C.next d) = C.next.symm (C.glue d) := by
    rw [eq_comm, Equiv.symm_apply_eq]
    exact (C.next_glue_next d hd).symm
  exact ⟨e₁ ▸ hs _ hp, e₂ ▸ hs _ hn⟩

/-- A node holds the dart before each of its darts. -/
theorem IsCollapsible.next_symm_mem {V : Finset (Fin C.size)} {r : C.CapRecord}
    (h : C.IsCollapsible V r) {d : Fin C.size} (hd : d ∈ r.node) : C.next.symm d ∈ r.node := by
  have hr : C.SameRegion d (C.next.symm d) := by
    have := (Perm.SameCycle.refl C.next (C.next.symm d)).apply_right
    rw [Equiv.apply_symm_apply] at this
    exact this.symm
  obtain ⟨n, hn⟩ := SameRegion.exists_iterate hr
  rw [← hn]
  clear hn hr
  induction n with
  | zero => exact hd
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.next_mem ih

/-- **A region between two lakes is alone in its chain**: its neighbour would be glued to it. -/
theorem IsCollapseList.length_out_eq_one {V : Finset (Fin C.size)} {rs : List C.CapRecord}
    (h : C.IsCollapseList V rs) (hs : C.HasSteadyBridges) {r : C.CapRecord} (hr : r ∈ rs)
    {o : Fin C.size} (ho : o ∈ r.out) (hn : C.kind (C.flip (C.next o)) = .lake)
    (hp : C.kind (C.flip (C.next.symm o)) = .lake) : r.out.length = 1 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
  have hc := h.collapsible r hr
  obtain ⟨-, hout⟩ := h.out_mem r hr r.out[k] ho
  have hkind : C.kind r.out[k] = .glued := by
    by_contra hne
    exact hout ((C.glue_eq_self hne).symm ▸ (h.out_mem r hr _ ho).1)
  have hn' : C.kind (C.next r.out[k]) = .glued := by rw [next_apply, C.kind_next, hkind]
  have hp' : C.kind (C.next.symm r.out[k]) = .glued := by
    rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hkind]
  by_contra hlen
  by_cases hlast : k + 1 < r.out.length
  · -- the next region would hold the partner of the edge before this one
    obtain ⟨hcs, hne, -⟩ := h.circleSetoid_chain hr hk hlast (Or.inl rfl)
    have hmem := hc.next_mem (h.out_mem r hr _ (List.getElem_mem hlast)).1
    have hl : C.kind (C.next r.out[k + 1]) = .glued := by
      rw [next_apply, C.kind_next]
      by_contra hne'
      exact (h.out_mem r hr _ (List.getElem_mem hlast)).2
        ((C.glue_eq_self hne').symm ▸ (h.out_mem r hr _ (List.getElem_mem hlast)).1)
    rw [hs.eq_glue_of_circleSetoid hp' hp hl hne hcs] at hmem
    have := hc.next_symm_mem (glue_next_symm hkind ▸ hmem)
    rw [Equiv.symm_apply_apply] at this
    exact hout this
  · -- the region before would hold the partner of the edge after this one
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    obtain ⟨hcs, hne, hj⟩ := h.circleSetoid_chain hr (show j < r.out.length by omega) hk
      (Or.inl rfl)
    have hl : C.kind (C.next.symm r.out[j]) = .glued := by
      rw [← C.kind_next, ← next_apply, Equiv.apply_symm_apply, hj]
    have hmem := hc.next_symm_mem (h.out_mem r hr r.out[j] (List.getElem_mem (by omega))).1
    rw [hs.eq_glue_of_circleSetoid hn' hn hl hne.symm (Setoid.symm' _ hcs)] at hmem
    have e : C.next (C.glue (C.next r.out[j + 1])) = C.glue r.out[j + 1] :=
      C.next_glue_next _ hkind
    exact hout (e ▸ hc.next_mem hmem)

namespace Pattern

variable {P : C.Pattern}

/-- A vertical of the bundle is followed by an arc. -/
theorem IsParallelGap.exists_next_eq_along {x : Place P.count} (h : P.IsParallelGap x) :
    ∃ p, (C.cut P).next (cutEquiv P (.seg x)) = cutEquiv P (.along p) := by
  obtain ⟨-, q, -, hq, -⟩ := h x (Setoid.refl' _ x)
  rcases Nat.lt_or_ge x.2.1 (P.count x.1) with hlt | hge
  · refine ⟨⟨x.1, ⟨x.2.1, hlt⟩⟩, ?_⟩
    rw [cut_next, P.cutNext_seg_eq_along (q := ⟨x.1, ⟨x.2.1, hlt⟩⟩) rfl rfl]
  · subst hq
    exact absurd hge (not_le.2 q.2.2)

/-- The named edge of each region of the chain of a leaf in the bundle is an arc. -/
theorem exists_along_of_isLeafGroup
    {hV : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {v : Fin (C.cut P).size} {r : (C.cut P).CapRecord} (h : r.IsLeafGroup hV v)
    {o : Fin (C.cut P).size} (ho : o ∈ r.out) : ∃ p, cutEquiv P (.along p) = o := by
  obtain ⟨a, ha, rfl⟩ := h.out_next o ho
  obtain ⟨x, hx, rfl⟩ := mem_bundleVerticals.1 ha
  obtain ⟨p, hp⟩ := (mem_parallelGaps.1 hx).exists_next_eq_along
  exact ⟨p, hp.symm⟩

namespace IsNormal

variable (hP : P.IsNormal) (hC : C.IsSpherical) (hV : C.IsVertexCapped) (hB : C.IsBridgeless)
include hP hC hV hB

/-- **A prism that is cut is not small**, when all its curves pass through both ends. -/
theorem twentyfour_le_weight_of_crossed {d : Fin C.size} {V : Finset (Fin C.size)}
    (hd : IsPrism d V)
    (hcr : ∀ q : Point P.count, q.1 ∈ cellDarts d → ∀ e, C.rot e ∈ V →
      C.Crosses (P.curveDarts q) e)
    {q : Point P.count} (hq : q.1 ∈ cellDarts d) : 24 ≤ weight (cellDarts d) := by
  have h₁ := hP.sum_weight_le hC hd hcr
  have h₂ := Nat.mul_le_mul_left 24 (hP.card_curves_succ_le hC (d := d))
  have h₃ := Finset.card_nsmul_le_sum (P.childCells d) (fun c => weight c) 24 fun c hc => by
    obtain ⟨u, hu, rfl⟩ := exists_eq_cellDarts hc
    exact hP.le_weight_child hC hV hB hd hcr hu ⟨q, hq⟩
  rw [smul_eq_mul] at h₃
  omega

/-- **Off the prisms over new lakes all curves of the old cell pass through both ends.** -/
theorem crosses_of_not_isBesidePrism {u : P.CutDart} {V : Finset (Fin C.size)}
    (h : IsPrism (P.origin u) V) (hu : ¬ P.IsBesidePrism u) (q : Point P.count)
    (hq : q.1 ∈ cellDarts (P.origin u)) (e : Fin C.size) (he : C.rot e ∈ V) :
    C.Crosses (P.curveDarts q) e :=
  by_contra fun hmiss =>
    hu (hP.isBesidePrism_of_not_crosses hC hV hB h hq ⟨e, he, hmiss⟩ (Setoid.refl' _ _))

/-- **Beside an arc in a glued side of a prism off new lakes the edges lead to lakes.** -/
theorem kind_flip_next_along {u : P.CutDart} {p : Point P.count}
    (hprism : IsPrismCell (P.origin u)) (hu : ¬ P.IsBesidePrism u)
    (hp : P.SameCutCell u (.along p)) (hk : C.kind p.1 = .glued) :
    (C.cut P).kind ((C.cut P).flip ((C.cut P).next (cutEquiv P (.along p)))) = .lake ∧
      (C.cut P).kind ((C.cut P).flip ((C.cut P).next.symm (cutEquiv P (.along p)))) = .lake := by
  obtain ⟨V, h⟩ := hprism
  have hlake : ∀ x ∈ P.curveDarts p, x ∈ cellDarts (P.origin u) → C.kind x = .glued →
      C.kind (C.flip x) = .lake := by
    intro x hx hxc hxk
    rcases h.cases_of_mem hxc with he | hv | he
    · rw [h.kind_end_dart he] at hxk
      cases hxk
    · exact absurd hx (h.notMem_of_crosses (hP.isNormalCrossing p)
        (hP.isCrossingPotential hC p)
        (hP.crosses_of_not_isBesidePrism hC hV hB h hu p (SameCutCell.mem_cellDarts hp)) hv)
    · exact h.kind_end_dart he
  have h₁ : C.kind (C.flip p.1) = .lake :=
    hlake p.1 (fst_mem_curveDarts (SameCurve.refl p)) (SameCutCell.mem_cellDarts hp) hk
  have h₂ : C.kind (C.flip (P.arc p).1) = .lake :=
    hlake _ (fst_mem_curveDarts (P.sameCurve_arc p))
      (SameCutCell.mem_cellDarts (SameCutCell.trans hp (sameCutCell_cutNext (CutDart.along p))))
      ((C.kind_eq_of_sameRegion (P.sameRegion_arc p)).trans hk)
  have hbefore : (C.cut P).next.symm (cutEquiv P (.along p)) =
      cutEquiv P (.seg (P.gapBefore p)) := by
    rw [Equiv.symm_apply_eq, cut_next, cutNext_seg_beforePlace]
  refine ⟨?_, ?_⟩
  · rw [cut_next, cut_flip, cut_kind]
    exact h₂
  · rw [hbefore, cut_flip, cut_kind]
    exact h₁

/-- **A receiver of a purge**: a cell outside the groups and the bundle that is glued to a region
of a chain along an arc comes from the core, or the plate has a single glued side and the old cell
is a prism that is not small. -/
theorem receiver_core_or_single (hs : C.HasSteadyBridges)
    {rs : List (C.cut P).CapRecord} {U : Finset (Fin (C.cut P).size)}
    (hrs : (C.cut P).IsCollapseList U rs)
    (hbeside : ∀ u, cutEquiv P u ∈ (C.cut P).keptDarts rs →
      cutEquiv P u ∉ (C.cut P).productDarts U → ¬ P.IsBesidePrism u)
    {r : (C.cut P).CapRecord} (hr : r ∈ rs) {o : Fin (C.cut P).size} (ho : o ∈ r.out)
    (hkept : (C.cut P).glue o ∈ (C.cut P).keptDarts rs)
    (hprod : (C.cut P).glue o ∉ (C.cut P).productDarts U)
    {q : Point P.count} (hq : cutEquiv P (.along q) = o ∨
      cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o)) :
    C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
      (r.out.length = 1 ∧
        24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o))))) := by
  obtain ⟨u, hu⟩ := (cutEquiv P).surjective ((C.cut P).glue o)
  rw [← hu] at hkept hprod ⊢
  rw [Equiv.symm_apply_apply]
  by_cases hcore : C.IsCore (P.origin u)
  · exact Or.inl hcore
  have hprism : IsPrismCell (P.origin u) := not_not.1 hcore
  have hnb : ¬ P.IsBesidePrism u := hbeside u hkept hprod
  have hsX : (C.cut P).HasSteadyBridges := hs.cut P
  have hkind : (C.cut P).kind o = .glued := by
    by_contra hne
    exact (hrs.out_mem r hr o ho).2
      (((C.cut P).glue_eq_self hne).symm ▸ (hrs.out_mem r hr o ho).1)
  -- an arc of the receiving side, glued to the given one
  obtain ⟨a, ha, hao, hregion⟩ : ∃ a, cutEquiv P (.along q) = a ∧ (C.cut P).kind a = .glued ∧
      (C.cut P).SameRegion ((C.cut P).glue o) ((C.cut P).glue a) := by
    rcases hq with e | e
    · exact ⟨o, e, hkind, Perm.SameCycle.refl _ _⟩
    · have h₁ : (C.cut P).kind ((C.cut P).next o) = .glued := by
        rw [next_apply, (C.cut P).kind_next, hkind]
      refine ⟨_, e, by rw [next_apply, (C.cut P).kind_next, h₁], ?_⟩
      have e₁ : (C.cut P).next ((C.cut P).glue ((C.cut P).next o)) = (C.cut P).glue o :=
        (C.cut P).next_glue_next o hkind
      have e₂ : (C.cut P).next ((C.cut P).glue ((C.cut P).next ((C.cut P).next o))) =
          (C.cut P).glue ((C.cut P).next o) := (C.cut P).next_glue_next _ h₁
      refine Perm.SameCycle.symm ?_
      rw [← e₁, ← e₂]
      exact (Perm.SameCycle.refl _ _).apply_right.apply_right
  subst ha
  have hqk : C.kind q.1 = .glued := by simpa [cut_kind, cutKind] using hao
  -- the partner arc runs in the cell of the receiver
  let p : Point P.count := P.gluePoint (P.arc q)
  have hgp : (C.cut P).glue (cutEquiv P (.along q)) = cutEquiv P (.along p) := by
    rw [cut_glue, cutGlue, if_pos hqk]
  have hp : P.SameCutCell u (.along p) := cellSetoid_of_sameRegion (hu ▸ hgp ▸ hregion)
  have hk : C.kind p.1 = .glued := by
    have := (C.cut P).kind_glue (cutEquiv P (.along q))
    rw [hgp, hao] at this
    simpa [cut_kind, cutKind] using this
  refine Or.inr ⟨?_, ?_⟩
  · -- beyond both edges next to the arc, and so next to the named one, are lakes
    obtain ⟨h₁, h₂⟩ := hP.kind_flip_next_along hC hV hB hprism hnb hp hk
    obtain ⟨k₁, k₂⟩ := hsX.kind_flip_neighbours hao
    rw [hgp, h₂] at k₂
    rw [hgp, h₁] at k₁
    rcases hq with rfl | e
    · exact hrs.length_out_eq_one hsX hr ho k₂.symm k₁.symm
    · have hrim := (hrs.collapsible r hr).nodup_chain.2 o ho
      refine hrs.length_out_eq_one hsX hr ho ?_ ?_
      · rw [e, Equiv.symm_apply_apply] at k₁
        exact k₁.symm
      · rw [e] at k₂
        rw [show (C.cut P).next.symm o = (C.cut P).next ((C.cut P).next ((C.cut P).next o)) from
          (Equiv.symm_apply_eq _).2 hrim.symm]
        exact k₂.symm
  · obtain ⟨V', hV'⟩ := hprism
    exact hP.twentyfour_le_weight_of_crossed hC hV hB hV'
      (hP.crosses_of_not_isBesidePrism hC hV hB hV' hnb) (SameCutCell.mem_cellDarts hp)

/-- **The receivers of a purge, record by record**: either all are in the bundle or each comes
from the core or is the single receiver of its plate, from a prism that is not small. -/
theorem receivers_core_or_single (hs : C.HasSteadyBridges)
    {rs : List (C.cut P).CapRecord}
    (hrs : (C.cut P).IsCollapseList (P.bundleVerticals P.parallelGaps) rs)
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (hglue : ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps))
    (harc : ∀ r ∈ rs, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o)) :
    ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))) :=
  fun r hr => (hglue r hr).imp_right fun h o ho => ⟨(h o ho).1, (h o ho).2,
    let ⟨_, hq⟩ := harc r hr o ho (h o ho).2
    hP.receiver_core_or_single hC hV hB hs hrs
      (fun u hu hu' => by
        simpa using not_isBesidePrism_of_mem_keptDarts hP hC hrs hend hu hu')
      hr ho (h o ho).1 (h o ho).2 hq⟩

/-- **The receivers of given groups and all leaves**, when the named edge of each region of a
given chain is an arc, or the one across from it. -/
theorem receivers_of_isLeafList (hs : C.HasSteadyBridges)
    {hset : (C.cut P).IsProductSet (P.bundleVerticals P.parallelGaps)}
    {es rs : List (C.cut P).CapRecord} (hl : P.IsLeafList hset es rs)
    (hend : ∀ e, P.IsEndLake e → cutEquiv P (.seg ⟨e, 0⟩) ∉ (C.cut P).keptDarts rs)
    (harc : ∀ r ∈ es, ∀ o ∈ r.out,
      (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) →
      ∃ q, cutEquiv P (.along q) = o ∨
        cutEquiv P (.along q) = (C.cut P).next ((C.cut P).next o)) :
    ∀ r ∈ rs, (∀ o ∈ r.out,
        (C.cut P).glue o ∈ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps)) ∨
      ∀ o ∈ r.out, (C.cut P).glue o ∈ (C.cut P).keptDarts rs ∧
        (C.cut P).glue o ∉ (C.cut P).productDarts (P.bundleVerticals P.parallelGaps) ∧
        (C.IsCore (P.origin ((cutEquiv P).symm ((C.cut P).glue o))) ∨
          (r.out.length = 1 ∧
            24 ≤ weight (cellDarts (P.origin ((cutEquiv P).symm ((C.cut P).glue o)))))) := by
  classical
  refine hP.receivers_core_or_single hC hV hB hs hl.collapse hend (fun r hr => ?_)
    fun r hr o ho hout => ?_
  · rcases hl.receivers r hr with h | ⟨-, -, h⟩
    · exact Or.inr fun o ho => ⟨hl.glue_out r hr o ho, h o ho⟩
    · exact Or.inl fun o ho => (h o ho).2
  · rcases hl.mem r hr with he | ⟨x, -, hleaf, -⟩
    · exact harc r he o ho hout
    · obtain ⟨q, hq⟩ := exists_along_of_isLeafGroup hleaf ho
      exact ⟨q, Or.inl hq⟩

end IsNormal

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
