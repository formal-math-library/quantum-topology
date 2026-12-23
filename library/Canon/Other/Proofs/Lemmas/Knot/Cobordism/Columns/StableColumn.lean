import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.StableWindow
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.StableGeneric

/-!
# Columns stay columns

Under a small shift a column stays a column, over the same disc and the same interval of time.

## Main statements

* `LinkCobordism.IsColumn.isWindow`, `LinkCobordism.IsColumn.exists_stable`,
  `LinkCobordism.exists_stable_missed`.
-/

noncomputable section

open Set Metric

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {centre : ℝ × ℝ} {radius a b : ℝ}

/-- A column is a window. -/
theorem IsColumn.isWindow (h : T.IsColumn centre radius a b) : T.IsWindow centre radius a b where
  radius_pos := h.radius_pos
  lt := h.lt
  subset := h.subset
  regular_start p hp hpt _ := (h.generic_start.1 p ⟨hp, hpt, mem_univ _⟩).1
  regular_end p hp hpt _ := (h.generic_end.1 p ⟨hp, hpt, mem_univ _⟩).1
  rim_transverse := h.rim_transverse
  rim_injective := h.rim_injective

/-- A disc that the surface misses during an interval is missed after small shifts. -/
theorem exists_stable_missed
    (h : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier →
        ∀ p ∈ S.carrier, p.2 ∈ Icc a b → shadowPoint p ∉ roundDisc centre radius := by
  obtain ⟨ε, hε, hmiss⟩ := T.exists_size_forall
    (A := {p | shadowPoint p ∈ roundDisc centre radius ∧ p.2 ∈ Icc a b})
    (((isClosed_le (by fun_prop) continuous_const :
      IsClosed (roundDisc centre radius)).preimage (by unfold shadowPoint; fun_prop)).inter
        (isClosed_Icc.preimage continuous_snd))
    (P := fun _ _ => False) fun δ w x p _ _ hx hxp hp =>
      absurd hp.1 (h p (T.isCompact.isClosed.mem_of_tendsto hxp
        (Filter.Eventually.of_forall hx)) hp.2)
  refine ⟨ε, hε, fun w hw S hS p hp hpt hpd => ?_⟩
  rw [hS] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  exact hmiss w hw x hx ⟨x + w x, ⟨hpd, hpt⟩, by simpa using hε.le⟩

/-- A column stays one under small shifts. -/
theorem IsColumn.exists_stable (h : T.IsColumn centre radius a b) :
    ∃ ε > 0, ∀ w, IsSmallShift ε w → ∀ S : LinkCobordism L₀ L₁,
      S.carrier = (fun q => q + w q) '' T.carrier → S.IsColumn centre radius a b := by
  obtain ⟨ε₀, hε₀, hwin⟩ := h.isWindow.exists_stable
  obtain ⟨ε₁, hε₁, hstart⟩ := h.generic_start.exists_stable isClosed_univ
  obtain ⟨ε₂, hε₂, hend⟩ := h.generic_end.exists_stable isClosed_univ
  choose e he hmid using fun t : Icc a b =>
    (h.generic_outside t t.2).exists_stable (isOpen_openRoundDisc centre radius).isClosed_compl
  obtain ⟨I, hI⟩ := isCompact_Icc.elim_finite_subcover (fun t : Icc a b => ball (t : ℝ) (e t))
    (fun _ => isOpen_ball) fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_ball_self (he _)⟩
  obtain ⟨ε₃, hε₃, hle₃⟩ : ∃ ε₃ > 0, ∀ t ∈ I, ε₃ ≤ e t := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨t, ht, hmin⟩ := I.exists_min_image e hne
      exact ⟨e t, he t, hmin⟩
  set ε := min (min ε₀ ε₁) (min ε₂ ε₃)
  refine ⟨ε, lt_min (lt_min hε₀ hε₁) (lt_min hε₂ hε₃), fun w hw S hS => ?_⟩
  have hw₀ := hw.mono ((min_le_left _ _).trans (min_le_left ε₀ ε₁))
  have hW := hwin w hw₀ S hS a b h.subset (by simp [hε₀.le]) (by simp [hε₀.le])
  refine ⟨h.radius_pos, h.lt, h.subset,
    hstart w (hw.mono ((min_le_left _ _).trans (min_le_right ε₀ ε₁))) S hS a (by simp [hε₁.le]),
    hend w (hw.mono ((min_le_right _ _).trans (min_le_left ε₂ ε₃))) S hS b (by simp [hε₂.le]),
    fun τ hτ => ?_, hW.rim_transverse, hW.rim_injective⟩
  obtain ⟨t, htI, hτt⟩ := mem_iUnion₂.1 (hI hτ)
  exact hmid t w (hw.mono (((min_le_right _ _).trans (min_le_right ε₂ ε₃)).trans (hle₃ t htI)))
    S hS τ (by rw [mem_ball, Real.dist_eq] at hτt; exact hτt.le)

end Canon.LinkCobordism
