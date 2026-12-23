import Canon.Other.Proofs.Lemmas.Knot.PlaneMove.ArcSlots
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Columns.EventColumn
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Values.Elementary

/-!
# Small columns over the time of a column

The events of a fine surface during the time of a column take place over its open disc, at
finitely many places. So a small enough column of that time lies inside this disc if it is about
an event, and otherwise it misses the picture.

## Main results

* `LinkCobordism.IsColumn.exists_small_inner`.
-/

noncomputable section

open Set Metric

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r a b : ℝ}

/-- Small columns over the time of a column are inside its disc or miss the picture. -/
theorem IsColumn.exists_small_inner (hT : T.IsFine) (h : T.IsColumn c r a b) :
    ∃ δ > 0, ∀ {R : ℝ} {c' : ℝ × ℝ} {r' s t : ℝ}, T.IsSmallColumn δ R c' r' s t → 0 < r' →
      a ≤ s → t ≤ b → roundDisc c' r' ⊆ openRoundDisc c r ∨
        ∀ p ∈ T.carrier, p.2 ∈ Icc s t → shadowPoint p ∉ roundDisc c' r' := by
  let S := {τ ∈ Icc (0 : ℝ) 1 | ¬ T.IsGenericOver τ univ} ∩ Icc a b
  have hplace : ∀ τ : S, ∃ x, T.IsGenericOver τ {x}ᶜ ∧ ¬ T.IsGenericOver τ {x} := fun τ =>
    let ⟨_, x, hx, hx', _⟩ := hT.exists_eventPlace τ.2.1.1 τ.2.1.2
    ⟨x, hx, hx'⟩
  choose x hx hx' using hplace
  have : Finite S := (hT.finite.inter_of_left _).to_subtype
  have hsub : range x ⊆ openRoundDisc c r := by
    rintro _ ⟨τ, rfl⟩
    exact not_not.1 fun hout =>
      hx' τ ((h.generic_outside τ τ.2.2).mono (singleton_subset_iff.2 hout))
  obtain ⟨δ, hδ, hthick⟩ :=
    (finite_range x).isCompact.exists_cthickening_subset_open (isOpen_openRoundDisc c r) hsub
  refine ⟨δ, hδ, fun {R c' r' s t} hsmall hr' has htb => ?_⟩
  obtain ⟨hlt, -, ⟨τ, hτ, hbad⟩ | ⟨-, hmiss⟩⟩ := hsmall
  · have hI : τ ∈ Icc a b := ⟨has.trans hτ.1.le, hτ.2.le.trans htb⟩
    let σ : S := ⟨τ, ⟨h.subset hI, fun hgen => hbad (hgen.mono (subset_univ _))⟩, hI⟩
    have hc' : c' = x σ := by
      by_contra hne
      exact hbad ((hx σ).mono (singleton_subset_iff.2 hne))
    refine .inl fun p hp => hthick ?_
    simp only [roundDisc, mem_ofPred_eq] at hp
    refine mem_cthickening_of_dist_le p c' δ _ ⟨σ, hc'.symm⟩ (le_trans ?_ hlt.le)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le
      (abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hp) hr'.le)
      (abs_le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) hp) hr'.le)
  · exact .inr hmiss

end Canon.LinkCobordism
