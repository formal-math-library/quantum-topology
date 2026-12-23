import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.SlicePosition
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Nice.EventWindows
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CuspEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TangencyEvent
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.TripleEvent

/-!
# Surfaces in Morse position with simple events

A surface in Morse position whose moving slices, at every inner time without a critical point,
are generic or have a simple cusp, tangency or triple point is fine: these times are isolated.

## Main results

* `LinkCobordism.IsMorsePosition.isFine`.
-/

noncomputable section

open Set Filter Topology

namespace Canon

namespace CurveFamily

variable {F : CurveFamily} {s : ℝ}

/-- Beside the time of an event all times of a moving link are generic. -/
theorem eventually_isGeneric_of_event (hs : s ∈ Ioo (0 : ℝ) 1)
    (h : (∃ x, F.IsCuspAt s x) ∨ (∃ x y, F.IsTangencyAt s x y) ∨
      ∃ x y z, F.IsTripleAt s x y z) :
    ∀ᶠ τ in 𝓝[≠] s, ∀ hτ : τ ∈ Icc (0 : ℝ) 1, (F.link hτ).IsGeneric := by
  have hμ := F.isMarking_const ()
  obtain ⟨U, hU, hgen, -⟩ : F.IsJoinedAt (fun _ => ()) () s := by
    rcases h with ⟨x, hx⟩ | ⟨x, y, hx⟩ | ⟨x, y, z, hx⟩
    · exact hx.isJoinedAt hs hμ (Eventually.of_forall fun _ => rfl)
    · exact hx.isJoinedAt hs hμ (Eventually.of_forall fun _ => rfl)
        (Eventually.of_forall fun _ => rfl)
    · exact hx.isJoinedAt hs hμ rfl rfl
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_mem_set.2 hU),
    self_mem_nhdsWithin] with τ hτ hne hI
  exact hgen τ hτ hI hne

end CurveFamily

namespace LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- A time at which a moving link of slices is generic is a time of general position. -/
theorem IsSliceFamily.isGenericOver_of_isGeneric {a b : ℝ} {F : CurveFamily}
    (hF : T.IsSliceFamily a b F) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : (F.link hs).IsGeneric) :
    T.IsGenericOver (a + s * (b - a)) univ := by
  refine (hF.2 s hs).isGenericOver (fun i u _ => h.immersed i u) (fun p q hne he _ => ?_)
    fun p q r hq hr _ => h.sameParam_or hq hr
  have hm : F.IsMeeting s p q := ⟨(CurveFamily.link_shadow_eq_iff hs p q).1 he, hne⟩
  exact (CurveFamily.planeCross_link hs p q).trans_ne
    (CurveFamily.cross_ne_zero_of_isGeneric h p q hm)

/-- A surface in Morse position whose slices at the regular inner times are generic or have one
simple event is fine. -/
theorem IsMorsePosition.isFine (h : T.IsMorsePosition)
    (hreg : ∀ τ ∈ Ioo (0 : ℝ) 1, (∀ p ∈ T.carrier, p.2 = τ → ¬ T.IsCriticalPoint p) →
      T.IsGenericOver τ univ ∨ ∃ (a b : ℝ) (F : CurveFamily) (s : ℝ), T.IsSliceFamily a b F ∧
        s ∈ Ioo (0 : ℝ) 1 ∧ a + s * (b - a) = τ ∧ ((∃ x, F.IsCuspAt s x) ∨
          (∃ x y, F.IsTangencyAt s x y) ∨ ∃ x y z, F.IsTripleAt s x y z)) : T.IsFine := by
  have hmain : ∀ τ ∈ Icc (0 : ℝ) 1, (T.IsGenericOver τ univ ∨ T.IsEventTime τ) ∧
      ∀ᶠ σ in 𝓝[≠] τ, T.IsGenericOver σ univ := by
    intro τ hτ
    by_cases hg : T.IsGenericOver τ univ
    · exact ⟨Or.inl hg, h.eventually_isGenericOver (Or.inr hg)⟩
    by_cases hc : ∃ p, T.IsCriticalPoint p ∧ p.2 = τ
    · obtain ⟨p, hp, rfl⟩ := hc
      exact ⟨Or.inr (Or.inl ⟨p, rfl, h.nondegenerate p hp, h.noVertical p hp, h.alone p hp,
        h.generic_off p hp⟩), h.eventually_isGenericOver (Or.inl ⟨p, hp, rfl⟩)⟩
    have hne : τ ≠ 0 ∧ τ ≠ 1 :=
      ⟨fun e => hg (e ▸ h.generic_zero), fun e => hg (e ▸ h.generic_one)⟩
    obtain ⟨a, b, F, s, hF, hs, rfl, hev'⟩ :=
      (hreg τ ⟨hτ.1.lt_of_ne hne.1.symm, hτ.2.lt_of_ne hne.2⟩
        fun p _ hpτ hp => hc ⟨p, hp, hpτ⟩).resolve_left hg
    refine ⟨Or.inr (Or.inr ⟨a, b, F, s, hF, hs, rfl, hev'⟩), ?_⟩
    have hab : b - a ≠ 0 := (sub_pos.2 hF.1).ne'
    have hmap : Tendsto (fun σ => (σ - a) / (b - a)) (𝓝[≠] (a + s * (b - a))) (𝓝[≠] s) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.tendsto' (by fun_prop) _ s (by simp [hab])).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun σ hσ e => hσ (by
          rw [mem_singleton_iff, div_eq_iff hab] at e
          rw [mem_singleton_iff, ← e]
          ring))
    filter_upwards [hmap.eventually (CurveFamily.eventually_isGeneric_of_event hs hev'),
      hmap.eventually (eventually_nhdsWithin_of_eventually_nhds
        (eventually_mem_set.2 (Icc_mem_nhds hs.1 hs.2)))] with σ hσ hσI
    have := hF.isGenericOver_of_isGeneric hσI (hσ hσI)
    rwa [div_mul_cancel₀ _ hab, add_sub_cancel] at this
  refine ⟨h.generic_zero, h.generic_one, ?_,
    fun t ht hng => (hmain t ht).1.resolve_left hng⟩
  -- the singular times are isolated in a compact interval
  obtain ⟨J, -, hJ⟩ := isCompact_Icc.elim_nhds_subcover
    (fun τ : ℝ => {σ | σ = τ ∨ T.IsGenericOver σ univ}) fun τ hτ =>
      (eventually_nhdsWithin_iff.1 (hmain τ hτ).2).mono fun σ hσ => or_iff_not_imp_left.2 hσ
  refine J.finite_toSet.subset fun σ hσ => ?_
  obtain ⟨τ, hτJ, hτσ⟩ := mem_iUnion₂.1 (hJ hσ.1)
  rcases hτσ with rfl | hσg
  · exact hτJ
  · exact absurd hσg hσ.2

end LinkCobordism

end Canon
