import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.Window
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.RimInjective

/-!
# Isotopy windows about places of regular points

A place over which no point is critical, at an end of the slab as well, has arbitrarily small
isotopy windows, provided stopping projected slices turn back there and two branches have contact
of finite order.
-/

noncomputable section

open Set Filter Topology

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁) {x : ℝ × ℝ} {t : ℝ}

/-- About every place of regular points there is an arbitrarily small disc over which every short
interval of time near the given one is an isotopy window. -/
theorem exists_isIsotopyWindow_near
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p)
    (hcusp : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ∀ c, T.IsLevelCurveAt p 2 c →
      shadowPoint (deriv c 0) = 0 → shadowPoint (iteratedDeriv 2 c 0) ≠ 0)
    (hcontact : ∀ p q c d, T.IsLevelCurveAt p 3 c → T.IsLevelCurveAt q 3 d → p ≠ q →
      p.2 = q.2 → shadowPoint p = shadowPoint q →
        ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
          shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r, r < δ ∧ ∃ θ > 0, ∀ a b, a < b → Icc a b ⊆ Icc (0 : ℝ) 1 →
      Icc a b ⊆ Icc (t - θ) (t + θ) → T.IsIsotopyWindow x r a b := by
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 δ := Ioo_mem_nhdsGT hδ
  obtain ⟨r, hinj, hr, hlist⟩ := ((T.frequently_rim_injective hcontact hreg hcusp).and_eventually
    (hsmall.and (T.eventually_descendingListing hreg hcusp))).exists
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hinj.and (eventually_nhdsWithin_iff.1 hlist))
  refine ⟨r, hr.2, η / 2, half_pos hη, fun a b hab hI hnear => ?_⟩
  have hin : ∀ τ ∈ Icc a b, τ ∈ Metric.ball t η ∧ τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    obtain ⟨h₁, h₂⟩ := hnear hτ
    rw [Real.ball_eq_Ioo]
    exact ⟨⟨by linarith, by linarith⟩, hI hτ⟩
  -- the listing serves every point over the disc
  have hpiece : ∀ p ∈ T.carrier, p.2 ∈ Icc a b → shadowPoint p ∈ roundDisc x r →
      ¬ T.IsCriticalPoint p ∧ ((p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
        ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
          (p.1 0 - x.1) * v.1 0 + (p.1 1 - x.2) * v.1 1 = 0 → v = 0) := by
    intro p hp hpt hdisc
    obtain ⟨m, γ, hγ, hall⟩ := (hball _ (hin _ hpt).1).2 (hin _ hpt).2
    have hmem : p.1 ∈ ⋃ k, γ k '' Icc 0 1 := hγ.cover.subset ⟨hp, hdisc⟩
    obtain ⟨k, s, hs, hsp⟩ := mem_iUnion.1 hmem
    obtain ⟨h₁, h₂, -⟩ := hall k s hs
    rw [hsp] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hsteady : ∀ τ ∈ Icc a b, T.IsSteadilyDescendingOver τ x r 0 := by
    intro τ hτ
    obtain ⟨m, γ, hγ, hall⟩ := (hball _ (hin τ hτ).1).2 (hin τ hτ).2
    exact ⟨m, ∅, γ, Finset.card_empty, hγ, fun i s hs => (hall i s hs).2.2.imp_right fun h =>
      ⟨fun hi => absurd hi (Finset.notMem_empty i), h.1, 1, one_pos,
        h.2.mono inter_subset_left⟩⟩
  have hrim : ∀ p : SpaceTime, (p.1 0 - x.1) ^ 2 + (p.1 1 - x.2) ^ 2 = r ^ 2 →
      shadowPoint p ∈ roundDisc x r := fun p h => h.le
  exact
    { radius_pos := hr.1
      lt := hab
      subset := fun τ hτ => (hin τ hτ).2
      regular_start := fun p hp hpa hd =>
        (hpiece p hp (by rw [hpa]; exact left_mem_Icc.2 hab.le) hd).1
      regular_end := fun p hp hpb hd =>
        (hpiece p hp (by rw [hpb]; exact right_mem_Icc.2 hab.le) hd).1
      rim_transverse := fun p hp hpt h => (hpiece p hp hpt (hrim p h)).2 h
      rim_injective := fun p hp q hq hpt h hpq hsh =>
        (hball _ (hin _ hpt).1).1 p hp q hq rfl h hpq hsh
      regular := fun p hp => (hpiece p hp.1 hp.2.2 hp.2.1).1
      descending_start := hsteady _ (left_mem_Icc.2 hab.le)
      descending_end := hsteady _ (right_mem_Icc.2 hab.le) }

/-- Every place of regular points has arbitrarily small isotopy windows. -/
theorem exists_isIsotopyWindow (ht : t ∈ Icc (0 : ℝ) 1)
    (hreg : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ¬ T.IsCriticalPoint p)
    (hcusp : ∀ p ∈ T.carrier, p.2 = t → shadowPoint p = x → ∀ c, T.IsLevelCurveAt p 2 c →
      shadowPoint (deriv c 0) = 0 → shadowPoint (iteratedDeriv 2 c 0) ≠ 0)
    (hcontact : ∀ p q c d, T.IsLevelCurveAt p 3 c → T.IsLevelCurveAt q 3 d → p ≠ q →
      p.2 = q.2 → shadowPoint p = shadowPoint q →
        ∃ j, 1 ≤ j ∧ j ≤ 3 ∧
          shadowPoint (iteratedDeriv j c 0) ≠ shadowPoint (iteratedDeriv j d 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r a b : ℝ, r < δ ∧ t - δ < a ∧ b < t + δ ∧ (a < t ∨ a = 0) ∧ (t < b ∨ b = 1) ∧ t ∈ Icc a b ∧
      T.IsIsotopyWindow x r a b := by
  obtain ⟨r, hr, η, hη, hwin⟩ := T.exists_isIsotopyWindow_near hreg hcusp hcontact hδ
  set θ := min η δ / 2
  have hθ : 0 < θ := half_pos (lt_min hη hδ)
  have hθη : θ < η := (half_lt_self (lt_min hη hδ)).trans_le (min_le_left _ _)
  have hθδ : θ < δ := (half_lt_self (lt_min hη hδ)).trans_le (min_le_right _ _)
  set a := max (t - θ) 0
  set b := min (t + θ) 1
  have hta : t ∈ Icc a b :=
    ⟨max_le (by linarith) ht.1, le_min (by linarith) ht.2⟩
  have hab : a < b := max_lt (lt_min (by linarith) (by linarith [ht.2]))
    (lt_min (by linarith [ht.1]) one_pos)
  refine ⟨r, a, b, hr, lt_of_lt_of_le (by linarith) (le_max_left _ _),
    lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_, ?_, hta,
    hwin a b hab (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _))
      (Icc_subset_Icc (le_trans (by linarith) (le_max_left _ _))
        ((min_le_left _ _).trans (by linarith)))⟩
  · rcases max_choice (t - θ) 0 with h | h
    · exact .inl (by rw [show a = _ from h]; linarith)
    · exact .inr h
  · rcases min_choice (t + θ) 1 with h | h
    · exact .inl (by rw [show b = _ from h]; linarith)
    · exact .inr h

end Canon.LinkCobordism
