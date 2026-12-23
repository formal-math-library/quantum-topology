/-
Functions on the unit interval that are injective near each point.
-/
import Mathlib.Topology.Order.Rolle
import Mathlib.Topology.UnitInterval

/-!
# Locally injective functions on the unit interval

A continuous function on an interval that is injective near each inner point has no extremum there,
so its values at the ends differ.

## Main results

* `unitInterval.not_isLocalExtr_of_injOn`: there is no extremum.
* `unitInterval.ne_of_injOn_nhds`: the values at the ends differ.
* `unitInterval.injective_of_injOn_nhds`: such a function is injective.
* `unitInterval.range_eq_uIcc`: the image of an injective continuous function.
-/

open Filter Set Topology

namespace unitInterval

variable {f : I → ℝ}

/-- A continuous function that is injective near an inner point has no extremum there. -/
theorem not_isLocalExtr_of_injOn {c : I} (h0 : 0 < c) (h1 : c < 1) {U : Set I} (hU : U ∈ 𝓝 c)
    (hf : ContinuousOn f U) (hi : InjOn f U) : ¬IsLocalExtr f c := by
  have key : ∀ {p : I → Prop}, (∀ᶠ y in 𝓝 c, p y) →
      ∃ a b, a < c ∧ c < b ∧ Icc a b ⊆ U ∧ p a ∧ p b := fun hp => by
    obtain ⟨⟨l, u⟩, ⟨hl, hu⟩, hs⟩ :=
      (nhds_basis_Ioo' ⟨0, h0⟩ ⟨1, h1⟩).mem_iff.1 (inter_mem hU hp)
    obtain ⟨a, hla, hac⟩ := exists_between hl
    obtain ⟨b, hcb, hbu⟩ := exists_between hu
    exact ⟨a, b, hac, hcb, fun y hy => (hs ⟨hla.trans_le hy.1, hy.2.trans_lt hbu⟩).1,
      (hs ⟨hla, hac.trans hu⟩).2, (hs ⟨hl.trans hcb, hbu⟩).2⟩
  rintro (h | h)
  all_goals
    obtain ⟨a, b, ha, hb, hab, hpa, hpb⟩ := key h
    have hm := ContinuousOn.strictMonoOn_of_injOn_Icc' (ha.trans hb).le (hf.mono hab) (hi.mono hab)
    have ha' : a ∈ Icc a b := left_mem_Icc.2 (ha.trans hb).le
    have hb' : b ∈ Icc a b := right_mem_Icc.2 (ha.trans hb).le
    have hc' : c ∈ Icc a b := ⟨ha.le, hb.le⟩
  · exact hm.elim (fun hm => (hm ha' hc' ha).not_ge hpa) fun hm => (hm hc' hb' hb).not_ge hpb
  · exact hm.elim (fun hm => (hm hc' hb' hb).not_ge hpb) fun hm => (hm ha' hc' ha).not_ge hpa

/-- A continuous function that is injective near each inner point of an interval has different
values at its ends. -/
theorem ne_of_injOn_nhds {a b : I} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (h : ∀ t ∈ Ioo a b, ∃ U ∈ 𝓝 t, InjOn f U) : f a ≠ f b := fun e => by
  obtain ⟨c, hc, hext⟩ := exists_isLocalExtr_Ioo hab hf e
  obtain ⟨U, hU, hi⟩ := h c hc
  exact not_isLocalExtr_of_injOn (a.2.1.trans_lt hc.1) (hc.2.trans_le b.2.2)
    (inter_mem hU (Icc_mem_nhds hc.1 hc.2)) (hf.mono inter_subset_right)
    (hi.mono inter_subset_left) hext

/-- A continuous function on the unit interval that is injective near each point is injective. -/
theorem injective_of_injOn_nhds (hf : Continuous f) (h : ∀ t, ∃ U ∈ 𝓝 t, InjOn f U) :
    Function.Injective f :=
  .of_lt_imp_ne fun _ _ hab => ne_of_injOn_nhds hab hf.continuousOn fun t _ => h t

/-- The image of an injective continuous function on the unit interval. -/
theorem range_eq_uIcc {f : I → ℝ} (hf : Continuous f) (hi : Function.Injective f) :
    range f = uIcc (f 0) (f 1) := by
  have hu : uIcc (0 : I) 1 = univ := by
    rw [uIcc_of_le zero_le_one]
    exact eq_univ_of_forall fun t => ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rw [← image_univ, ← hu]
  rcases hf.strictMono_of_inj hi with h | h
  · exact hf.continuousOn.image_uIcc_of_monotoneOn (h.monotone.monotoneOn _)
  · exact hf.continuousOn.image_uIcc_of_antitoneOn (h.antitone.antitoneOn _)

end unitInterval
