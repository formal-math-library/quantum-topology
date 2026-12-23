import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.ShiftLimits

/-!
# Windows stay windows

Under a small shift, and with the ends of the interval moved a little, a window stays a window
and the surface stays regular where it was so.

## Main statements

* `LinkCobordism.exists_stable_regular`, `LinkCobordism.IsWindow.exists_stable`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A point at a time near an interval is near the points at times in it. -/
theorem exists_time {a b a' b' ε : ℝ} (hab : a ≤ b) (ha : |a' - a| ≤ ε) (hb : |b' - b| ≤ ε)
    {q : SpaceTime} (hq : q.2 ∈ Icc a' b') :
    ∃ t ∈ Icc a b, ‖q - (q.1, t)‖ ≤ ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans ha
  rw [abs_le] at ha hb
  refine ⟨max a (min b q.2), ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero, Real.norm_eq_abs]
  refine max_le hε (abs_le.2 ?_)
  constructor <;> rcases le_total q.2 b with h | h <;> simp only [h, min_eq_left, min_eq_right] <;>
    rcases le_total a q.2 with h' | h' <;> simp only [h', hab, max_eq_left, max_eq_right] <;>
    linarith [hq.1, hq.2]

/-- Where no point over a disc is critical during an interval of time, none is after a small
shift. -/
theorem exists_stable_regular {centre : ℝ × ℝ} {radius a b : ℝ} (hab : a ≤ b)
    (h : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ roundDisc centre radius →
      ¬ T.IsCriticalPoint p) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', |a' - a| ≤ ε → |b' - b| ≤ ε →
        ∀ q ∈ S.carrier, q.2 ∈ Icc a' b' → shadowPoint q ∈ roundDisc centre radius →
          ¬ S.IsCriticalPoint q := by
  set A : Set SpaceTime := {p | shadowPoint p ∈ roundDisc centre radius ∧ p.2 ∈ Icc a b}
  have hA : IsClosed A := by
    refine IsClosed.inter ?_ (isClosed_Icc.preimage continuous_snd)
    exact isClosed_le (by fun_prop [shadowPoint]) continuous_const
  obtain ⟨ε, hε, hP⟩ := T.exists_size_forall hA (P := fun w x =>
    ∃ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x), v.2 ≠ 0)
    fun δ w x p hw hδ hx hxp hp => T.eventually_not_horizontal hw hδ hx hxp
      (h p (T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)) hp.2 hp.1)
  refine ⟨ε, hε, fun w hw S hS a' b' ha hb q hq hqt hqd hcrit => ?_⟩
  rw [hS] at hq
  obtain ⟨x, hx, rfl⟩ := hq
  obtain ⟨t, ht, hdist⟩ := exists_time hab ha hb hqt
  obtain ⟨v, hv, hv2⟩ := hP w hw x hx ⟨((x + w x).1, t), ⟨hqd, ht⟩, hdist⟩
  exact hv2 (hcrit.2 v (hS ▸ hv))

/-- A window stays one under small shifts and small changes of its times. -/
theorem IsWindow.exists_stable {centre : ℝ × ℝ} {radius a b : ℝ}
    (h : T.IsWindow centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → ∀ a' b', Icc a' b' ⊆ Icc 0 1 →
        |a' - a| ≤ ε → |b' - b| ≤ ε → S.IsWindow centre radius a' b' := by
  obtain ⟨ε₁, hε₁, hstart⟩ := exists_stable_regular (T := T) (centre := centre) (radius := radius)
    (le_refl a) fun p hp hpt => h.regular_start p hp (le_antisymm hpt.2 hpt.1)
  obtain ⟨ε₂, hε₂, hend⟩ := exists_stable_regular (T := T) (centre := centre) (radius := radius)
    (le_refl b) fun p hp hpt => h.regular_end p hp (le_antisymm hpt.2 hpt.1)
  set A : Set SpaceTime :=
    {p | (p.1 0 - centre.1) ^ 2 + (p.1 1 - centre.2) ^ 2 = radius ^ 2 ∧ p.2 ∈ Icc a b}
  have hA : IsClosed A :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_Icc.preimage continuous_snd)
  have himm : ∀ p ∈ T.carrier, p ∈ A →
      (∀ v ∈ tangentSpan T.carrier p, radialTime centre p v = 0 → v = 0) ∧
        ∀ v ∈ tangentSpan T.carrier p, shadowTime v = 0 → v = 0 := fun p hp hpA => by
    refine ⟨fun v hv h0 => ?_, fun v hv h0 => ?_⟩ <;>
      simp only [radialTime_apply, shadowTime_apply, Prod.mk_eq_zero] at h0
    · exact h.rim_transverse p hp hpA.2 hpA.1 v hv h0.2 h0.1
    · simp only [shadowPoint, Prod.mk_eq_zero] at h0
      exact h.rim_transverse p hp hpA.2 hpA.1 v hv h0.2 (by simp [h0.1.1, h0.1.2])
  obtain ⟨ε₃, hε₃, hP⟩ := T.exists_size_forall hA (P := fun w x =>
    (∀ v ∈ tangentSpan ((fun q => q + w q) '' T.carrier) (x + w x),
      radialTime centre (x + w x) v = 0 → v = 0) ∧
    ∀ y ∈ T.carrier, shadowTime (x + w x) = shadowTime (y + w y) → x = y)
    fun δ w x p hw hδ hx hxp hp => by
      have hpS := T.isCompact.isClosed.mem_of_tendsto hxp (Eventually.of_forall hx)
      refine (T.eventually_forall_eq_zero (continuous_radialTime centre) hw hδ hx hxp
        (himm p hpS hp).1).and (T.eventually_forall_eq shadowTime hw hδ hx hxp (himm p hpS hp).2
          fun q hq e => ?_)
      simp only [shadowTime_apply, Prod.mk.injEq] at e
      exact (h.rim_injective p hpS q hq hp.2 hp.1 e.2.symm e.1.symm).symm
  set ε := min (min ε₁ ε₂) (min ε₃ ((b - a) / 3))
  have hε : 0 < ε := lt_min (lt_min hε₁ hε₂) (lt_min hε₃ (by linarith [h.lt]))
  refine ⟨ε, hε, fun w hw S hS a' b' hsub ha hb => ?_⟩
  have hlt : a' < b' := by
    have : ε ≤ (b - a) / 3 := (min_le_right _ _).trans (min_le_right _ _)
    rw [abs_le] at ha hb
    linarith [h.lt]
  have hle₁ : ε ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : ε ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hle₃ : ε ≤ ε₃ := (min_le_right _ _).trans (min_le_left _ _)
  have hnear : ∀ x ∈ T.carrier, (x + w x).2 ∈ Icc a' b' →
      ((x + w x).1 0 - centre.1) ^ 2 + ((x + w x).1 1 - centre.2) ^ 2 = radius ^ 2 →
      ∃ p ∈ A, ‖x + w x - p‖ ≤ ε₃ := fun x _ hxt hxr => by
    obtain ⟨t, ht, hdist⟩ := exists_time h.lt.le ha hb hxt
    exact ⟨((x + w x).1, t), ⟨hxr, ht⟩, hdist.trans hle₃⟩
  refine ⟨h.radius_pos, hlt, hsub, fun q hq hqt => ?_, fun q hq hqt => ?_,
    fun q hq hqt hqr v hv hv2 hrad => ?_, fun q hq q' hq' hqt hqr ht hsh => ?_⟩
  · exact hstart w (hw.mono hle₁) S hS a' a' (ha.trans hle₁) (ha.trans hle₁) q hq
      ⟨hqt.ge, hqt.le⟩
  · exact hend w (hw.mono hle₂) S hS b' b' (hb.trans hle₂) (hb.trans hle₂) q hq
      ⟨hqt.ge, hqt.le⟩
  · rw [hS] at hq hv
    obtain ⟨x, hx, rfl⟩ := hq
    refine (hP w (hw.mono hle₃) x hx (hnear x hx hqt hqr)).1 v hv ?_
    rw [radialTime_apply, hv2, Prod.mk_eq_zero]
    exact ⟨hrad, rfl⟩
  · rw [hS] at hq hq'
    obtain ⟨x, hx, rfl⟩ := hq
    obtain ⟨y, hy, rfl⟩ := hq'
    rw [(hP w (hw.mono hle₃) x hx (hnear x hx hqt hqr)).2 y hy
      (by simp only [shadowTime_apply, hsh, ht])]

end Canon.LinkCobordism
