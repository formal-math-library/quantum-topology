import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Strands
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Crossing.Transfer
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.KindCrossing
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Level.Kinds.Arcs

/-!
# The strands below the ends of trivial arcs

Over a window each end of an arc has below it a strand of the knot, which stays the same nearby.
Where a pair has the low kind near it an arc trivial on the dual level has a low disc whose ends
are on two different strands, and likewise for the high kind. If a low and a high one have the
same pair of strands the level of the low one meets the knot twice.

## Main definitions

* `Canon.GordonLuecke.LevelWindow.strand`

## Main results

* `Canon.GordonLuecke.LevelWindow.exists_low_ends`
* `Canon.GordonLuecke.LevelWindow.exists_high_ends`
* `Canon.GordonLuecke.LevelWindow.levelCount_eq_two_of_strand_eq`
-/

noncomputable section

open Set Filter Metric Topology Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon.GordonLuecke

open ThinPosition

variable {S : SurgeryPair}

/-- The map carries the frontier of the outside to that of the dual outside. -/
theorem SurgeryPair.map_mem_frontier_outside {e : SphereThree} (he : e ∈ frontier S.outside) :
    S.map e ∈ frontier S.symm.outside := by
  obtain ⟨z, w, hw, rfl⟩ := SurgeryPair.mem_frontier_outside_iff.1 he
  exact SurgeryPair.mem_frontier_outside_iff.2
    ⟨_, w, hw, (S.map_tube z w (norm_ne_zero_iff.1 (by rw [hw]; norm_num))).symm⟩

namespace LevelWindow

variable (W : LevelWindow S)

/-- The strand of the knot in the window that holds the point of the core below a point. -/
def strand (e : SphereThree) : Set SphereThree :=
  connectedComponentIn (S.knot.1.sphereImage ∩ {p | p.1 3 ∈ Ioo W.lo W.hi}) (S.coreOf e)

variable {e e' : SphereThree}

theorem coreOf_mem_strand_self (he : e ∈ frontier S.outside)
    (hh : (S.heights e).1 ∈ Ioo W.lo W.hi) : S.coreOf e ∈ W.strand e := by
  obtain ⟨hk, hc, -⟩ := W.coreOf_mem_strand he hh
  refine mem_connectedComponentIn ⟨hk, ?_⟩
  show (S.coreOf e).1 3 ∈ Ioo W.lo W.hi
  rwa [hc]

/-- Near a frontier point over the window the strand below stays the same. -/
theorem eventually_strand_eq (he : e ∈ frontier S.outside)
    (hh : (S.heights e).1 ∈ Ioo W.lo W.hi) : ∀ᶠ z in 𝓝 e, W.strand z = W.strand e := by
  obtain ⟨-, -, O, hO, hz⟩ := W.coreOf_mem_strand he hh
  filter_upwards [hO] with z hzO
  exact (connectedComponentIn_eq (hz z hzO)).symm

/-- Near a frontier point over the window the strand of the dual knot below the image stays the
same. -/
theorem eventually_dual_strand_eq (he : e ∈ frontier S.outside)
    (hh : (S.heights e).2 ∈ Ioo W.dualLo W.dualHi) :
    ∀ᶠ z in 𝓝 e, W.symm.strand (S.map z) = W.symm.strand (S.map e) := by
  have hc := S.notMem_core_of_mem_outside (S.isCompact_outside.isClosed.frontier_subset he)
  have hcont : ContinuousAt S.map e :=
    S.contMDiffOn_map.continuousOn.continuousAt (S.isReciprocalGluing.isOpen_compl.mem_nhds hc)
  exact hcont.eventually (W.symm.eventually_strand_eq (S.map_mem_frontier_outside he) hh)

variable {W} {q q' : ℝ × ℝ} {x x' : SphereThree}

/-- The ends of an arc trivial on the dual level are over its pair. -/
theorem IsKnotArcEnds.heights_eq (h : W.IsKnotArcEnds q x x') :
    S.heights x = q ∧ S.heights x' = q :=
  ⟨(connectedComponentIn_nonempty_iff.1 ⟨x', h.mem_component⟩).2,
    (connectedComponentIn_subset _ _ h.mem_component).2⟩

/-- The ends of an arc trivial on the level of the knot are over its pair. -/
theorem IsDualArcEnds.heights_eq (h : W.IsDualArcEnds q x x') :
    S.heights x = q ∧ S.heights x' = q :=
  ⟨(connectedComponentIn_nonempty_iff.1 ⟨x', h.mem_component⟩).2,
    (connectedComponentIn_subset _ _ h.mem_component).2⟩

/-- The ends of an arc trivial on the dual level of the inverse pair come from those of one
trivial on the level of the knot. -/
theorem IsKnotArcEnds.exists_isDualArcEnds (h : W.symm.IsKnotArcEnds q.swap x x') :
    ∃ z z', W.IsDualArcEnds q z z' ∧ S.map z = x ∧ S.map z' = x' := by
  have hx : x ∉ coreCircle S.dualTube := h.1
  have hx' : x' ∉ coreCircle S.dualTube := h.2.1
  refine ⟨S.invMap x, S.invMap x', isDualArcEnds_iff.2
    ⟨S.invMap_notMem hx, S.invMap_notMem hx', ?_⟩, S.map_invMap hx, S.map_invMap hx'⟩
  rw [S.map_invMap hx, S.map_invMap hx']
  exact h

/-- Ends of a disc on one strand are one point. -/
private theorem strand_ne_of_ends (h : W.IsKnotArcEnds q x x') (hq : q ∈ W.pairs)
    {D : LevelDisc S.knot q.1} (hD : D.ends = {S.coreOf x, S.coreOf x'}) :
    W.strand x ≠ W.strand x' := fun e => by
  obtain ⟨hx, hx', -, -⟩ := h.coreOf_eq
  obtain ⟨hhx, hhx'⟩ := h.heights_eq
  have hm := W.coreOf_mem_strand_self hx' (by rw [hhx']; exact hq.1)
  rw [← e] at hm
  have heq : S.coreOf x' = S.coreOf x := W.eq_of_mem_strand hm <| by
    rw [(W.coreOf_mem_strand hx (by rw [hhx]; exact hq.1)).2.1,
      (W.coreOf_mem_strand hx' (by rw [hhx']; exact hq.1)).2.1, hhx, hhx']
  rw [heq, pair_eq_singleton] at hD
  have h1 : D.thick (-1, 0) = S.coreOf x := hD.subset (mem_insert _ _)
  have h2 : D.thick (1, 0) = S.coreOf x := hD.subset (mem_insert_of_mem _ rfl)
  have := congrArg Prod.fst (D.isOpenEmbedding.injective (h1.trans h2.symm))
  norm_num at this

/-- Of a property holding near a pair there is another height of the dual sphere with it. -/
private theorem exists_ne_of_eventually {P : ℝ × ℝ → Prop} (h : ∀ᶠ r in 𝓝 q, P r) :
    ∃ b, b ≠ q.2 ∧ P (q.1, b) := by
  have : ∀ᶠ b in 𝓝[≠] q.2, P (q.1, b) :=
    (((Continuous.prodMk_right q.1).continuousAt (x := q.2)).eventually h).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨b, hb, hne⟩ := (this.and self_mem_nhdsWithin).exists
  exact ⟨b, hne, hb⟩

variable (hK : IsThin S.knot) (hunk : ¬IsUnknotInSphere S.knot.1.sphereImage) (hq : q ∈ W.pairs)
  (hR : S.IsRegularPair q) (harc : W.HasKnotArc q)
include hK hunk hq hR harc

/-- Next to pairs of the low kind an arc trivial on the dual level has a low disc over two
strands. -/
theorem exists_low_ends (hev : ∀ᶠ r in 𝓝 q, S.HasLowDisc r.1 r.2) :
    ∃ x x', W.IsKnotArcEnds q x x' ∧ W.strand x ≠ W.strand x' ∧
      ∃ D : LevelDisc S.knot q.1, D.IsLow ∧ D.ends = {S.coreOf x, S.coreOf x'} := by
  obtain ⟨x, x', hx, D, hkind, hsub, hends⟩ := harc.exists_disc_with_ends hq hR
  obtain ⟨b, hb, hlow⟩ := exists_ne_of_eventually hev
  exact ⟨x, x', hx, strand_ne_of_ends hx hq hends, D, hkind.resolve_right fun hhigh =>
    SurgeryPair.not_hasHighDisc hK hunk (W.notMem_critical (Ioo_subset_Icc_self hq.1)) hb hlow
      ⟨D, hhigh, hsub⟩, hends⟩

/-- Next to pairs of the high kind an arc trivial on the dual level has a high disc over two
strands. -/
theorem exists_high_ends (hev : ∀ᶠ r in 𝓝 q, S.HasHighDisc r.1 r.2) :
    ∃ x x', W.IsKnotArcEnds q x x' ∧ W.strand x ≠ W.strand x' ∧
      ∃ D : LevelDisc S.knot q.1, D.IsHigh ∧ D.ends = {S.coreOf x, S.coreOf x'} := by
  obtain ⟨x, x', hx, D, hkind, hsub, hends⟩ := harc.exists_disc_with_ends hq hR
  obtain ⟨b, hb, hhigh⟩ := exists_ne_of_eventually hev
  exact ⟨x, x', hx, strand_ne_of_ends hx hq hends, D, hkind.resolve_left fun hlow =>
    SurgeryPair.not_hasHighDisc hK hunk (W.notMem_critical (Ioo_subset_Icc_self hq.1)) hb.symm
      ⟨D, hlow, hsub⟩ hhigh, hends⟩

omit hK hunk hR harc in
/-- A low and a high disc over one pair of strands make the level of the low one meet the knot
twice. -/
theorem levelCount_eq_two_of_strand_eq (hq' : q' ∈ W.pairs) (hle : q.1 ≤ q'.1) {y y' : SphereThree}
    {D : LevelDisc S.knot q.1} (hD : D.IsLow)
    (hDe : D.ends = {S.coreOf x, S.coreOf x'}) (hy : W.IsKnotArcEnds q' y y')
    {E : LevelDisc S.knot q'.1} (hE : E.IsHigh) (hEe : E.ends = {S.coreOf y, S.coreOf y'})
    (he : s(W.strand x, W.strand x') = s(W.strand y, W.strand y')) :
    levelCount S.knot q.1 = 2 := by
  obtain ⟨hyf, hyf', -, -⟩ := hy.coreOf_eq
  obtain ⟨hhy, hhy'⟩ := hy.heights_eq
  have hm := W.coreOf_mem_strand_self hyf (by rw [hhy]; exact hq'.1)
  have hm' := W.coreOf_mem_strand_self hyf' (by rw [hhy']; exact hq'.1)
  have hreg : ∀ t, height S.knot t ∈ Ioo W.lo W.hi → deriv (height S.knot) t ≠ 0 := fun t ht =>
    W.deriv_height_ne_zero (Ioo_subset_Icc_self ht)
  rcases Sym2.eq_iff.1 he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact levelCount_eq_two_of_same_strands hreg hq.1.1 hle hq'.1.2 hD hE hDe hEe
      (h₁.symm ▸ hm :) (h₂.symm ▸ hm' :)
  · exact levelCount_eq_two_of_same_strands hreg hq.1.1 hle hq'.1.2 hD hE hDe
      (hEe.trans (pair_comm _ _)) (h₁.symm ▸ hm' :) (h₂.symm ▸ hm :)

end LevelWindow

end Canon.GordonLuecke

end
