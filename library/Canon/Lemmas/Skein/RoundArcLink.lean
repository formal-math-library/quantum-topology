/-
The round arc at a marked point of the plane, alone, as a link with a free contractible arc.
-/
import Canon.Lemmas.Skein.CrossedRoundArc
import Canon.Skein.MulticurveLinkRelations

/-!
# The round arc as a link

## Main results

* `Skein.CrossedRoundArc.hasFreeContractibleArc_roundLink`: the round arc alone is free.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Skein.CrossedRoundArc

open HomotopicMulticurves MulticurveLink PlaneMarkedCurve

attribute [local instance] Complex.finrank_real_complex_fact

open Classical in
/-- Two different strands of the round arc alone through one point leave a marked point along
different rays, and there is no other such pair. -/
theorem roundLink_meet {a b : ({round} : Multiset (MarkedCurve 𝓘(ℝ, ℂ) ℂ marked)) × ℝ} {p : ℂ}
    (ha : a ∈ multicurveStrands _ p) (hb : b ∈ multicurveStrands _ p) (hne : a ≠ b) :
    (p ∈ marked → ¬SameRay ℝ (a.1.1.outward a.2) (b.1.1.outward b.2)) ∧ p ∈ marked := by
  have hab : a.1.1 = b.1.1 := (Multiset.mem_singleton.1 (Multiset.coe_mem (x := a.1))).trans
    (Multiset.mem_singleton.1 (Multiset.coe_mem (x := b.1))).symm
  have h := meet (Or.inl (Multiset.mem_singleton.1 (Multiset.coe_mem (x := a.1))))
    (Or.inl (Multiset.mem_singleton.1 (Multiset.coe_mem (x := b.1)))) ha.1 hb.1
    (ha.2.trans hb.2.symm)
    (Or.inr fun e => hne ((pair_eq_iff_of_nodup (Multiset.nodup_singleton round) a b).2 ⟨hab, e⟩))
  rw [ha.2] at h
  exact ⟨h.1, by_contra fun hp => (h.2 hp).2 hab⟩

open Classical in
/-- The round arc alone, as a link; its two ends are simultaneous. -/
def roundLink : MulticurveLink 𝓘(ℝ, ℂ) marked where
  curves := {round}
  transverse p := by
    refine ⟨fun a ha b hb hne => ?_, fun hp => (encard_le_one_iff.2 fun a b ha hb =>
      by_contra fun hne => hp (roundLink_meet ha hb hne).2).trans one_le_two⟩
    have h := roundLink_meet ha hb hne
    exact ⟨h.1, fun hp => absurd h.2 hp⟩
  Over a b := ∃ p, a ∈ multicurveStrands _ p ∧ b ∈ multicurveStrands _ p
  mem_of_over _ _ h := h
  over_total p _ ha _ hb := Or.inl ⟨p, ha, hb⟩
  over_trans a b c := by
    rintro ⟨p, ha, hb⟩ ⟨q, hb', hc⟩
    exact ⟨p, ha, (hb.2.symm.trans hb'.2 : p = q) ▸ hc⟩
  over_antisymm p hp a ha b hb _ _ :=
    by_contra fun hne => hp (roundLink_meet ha hb hne).2

open Classical in
/-- The round arc alone is a free contractible arc. -/
theorem hasFreeContractibleArc_roundLink : HasFreeContractibleArc roundLink :=
  ⟨round, Multiset.mem_singleton_self _, isContractibleArc_round,
    fun _ hd hne => absurd (Multiset.mem_singleton.1 hd) hne⟩

end Skein.CrossedRoundArc

end
