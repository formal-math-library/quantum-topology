import Canon.Lemmas.WFoam.ChordRel.OnSkeleton
import Canon.WFoam.ChordSpace

/-!
# The relations on one skeleton

The spaces of chord diagrams of all skeleta and degrees lie in one quotient.  Each of them is the
quotient of the combinations of chord diagrams on its skeleton, with its number of chords, by the
relations between these diagrams alone.

## Main results

* `WFoamB.ChordSpace.mk_eq_zero_iff`: such a combination vanishes exactly when it is a combination
  of relations between diagrams on the skeleton with this number of chords.
-/

namespace WFoamB

variable {K : Type*} [Field K]

namespace ChordRel

/-- The diagrams of a formal combination are among those that are listed. -/
theorem exists_of_mem_support_chordSum {ts : List (ℤ × Diagram Unit)} {e : Diag}
    (he : e ∈ (chordSum K ts).support) : ∃ t ∈ ts, t.2 = e.1 := by
  by_contra! h
  refine Finsupp.mem_support_iff.1 he ?_
  change ArrowRel.formalSum K ts e.1 = 0
  clear he
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht : ArrowRel.formalSum K (t :: ts) =
        Finsupp.single t.2 (t.1 : K) + ArrowRel.formalSum K ts := by simp [ArrowRel.formalSum]
    rw [ht, Finsupp.add_apply, Finsupp.single_apply, if_neg (h t List.mem_cons_self), zero_add]
    exact ih fun u hu => h u (List.mem_cons_of_mem _ hu)

/-- The diagrams of one relation have one skeleton and one number of chords. -/
theorem exists_of_mem_relators {r : Diag →₀ K} (hr : r ∈ relators K) :
    ∃ d : Diag, ∀ e ∈ r.support,
      (Quot.mk _ (e.1.skeleton : Diagram Unit) : SKTG.Skeleton) =
        Quot.mk _ (d.1.skeleton : Diagram Unit) ∧ e.1.chords.length = d.1.chords.length := by
  rcases hr with (⟨d, d', h, rfl⟩ | ⟨d, a, b, ha, hb, hab, rfl⟩) | ⟨d, v, m, hv, hm, rfl⟩
  · refine ⟨d, fun e he => ?_⟩
    have h' := Finsupp.support_sub he
    rcases Finset.mem_union.1 h' with h' | h'
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')]
      exact ⟨rfl, rfl⟩
    · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h')]
      exact ⟨quot_skeleton_eq_of_sameShape d.2 d'.2 h.sameShape, h.length_chords⟩
  · refine ⟨d, fun e he => ?_⟩
    obtain ⟨t, ht, h⟩ := exists_of_mem_support_chordSum he
    obtain ⟨h1, h2⟩ := of_mem_fourTTerms d.2 ha hb hab ht
    exact h ▸ ⟨quot_skeleton_eq_of_sameShape d.2 h1 h2, congrArg _ (chords_of_mem_fourTTerms ht)⟩
  · refine ⟨d, fun e he => ?_⟩
    obtain ⟨t, ht, h⟩ := exists_of_mem_support_chordSum he
    obtain ⟨h1, h2⟩ := of_mem_viTerms d.2 hv hm ht
    exact h ▸ ⟨quot_skeleton_eq_of_sameShape d.2 h1 h2, congrArg _ (chords_of_mem_viTerms ht)⟩

end ChordRel

open ChordRel in
/-- **The relations on one skeleton.**  A combination of chord diagrams with `m` chords on the
skeleton `s` vanishes in the space of chord diagrams exactly when it is a combination of relations
between chord diagrams with `m` chords on `s`. -/
theorem ChordSpace.mk_eq_zero_iff {s : sKTGSig.Kind} {m : ℕ} {x : Diag →₀ K}
    (hx : ∀ d ∈ x.support, IsOn s d.1 ∧ d.1.chords.length = m) :
    mk K x = 0 ↔
      x ∈ Submodule.span K
        {r ∈ relators K | ∀ d ∈ r.support, IsOn s d.1 ∧ d.1.chords.length = m} := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key (y : Diag →₀ K) (hy : y ∈ ChordRel K) :
        y.filter (fun d => IsOn s d.1 ∧ d.1.chords.length = m) ∈ Submodule.span K
          {r ∈ relators K | ∀ d ∈ r.support, IsOn s d.1 ∧ d.1.chords.length = m} := by
      induction hy using Submodule.span_induction with
      | mem r hr =>
        obtain ⟨d, hd⟩ := exists_of_mem_relators hr
        have hd' (e) (he : e ∈ r.support) : IsOn s e.1 ∧ e.1.chords.length = m ↔
            IsOn s d.1 ∧ d.1.chords.length = m := by
          rw [IsOn, IsOn, (hd e he).1, (hd e he).2]
          exact and_congr_left' (and_congr_left' (iff_of_true e.2 d.2))
        by_cases h0 : IsOn s d.1 ∧ d.1.chords.length = m
        · rw [(Finsupp.filter_eq_self_iff _ _).2 fun e he =>
            (hd' e (Finsupp.mem_support_iff.2 he)).2 h0]
          exact Submodule.subset_span ⟨hr, fun e he => (hd' e he).2 h0⟩
        · rw [(Finsupp.filter_eq_zero_iff _ _).2 fun e he => by
            by_contra hne
            exact h0 ((hd' e (Finsupp.mem_support_iff.2 hne)).1 he)]
          exact Submodule.zero_mem _
      | zero => rw [Finsupp.filter_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [Finsupp.filter_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [Finsupp.filter_smul]; exact Submodule.smul_mem _ c hy
    have hx' := key x ((Submodule.Quotient.mk_eq_zero _).1 h)
    rwa [(Finsupp.filter_eq_self_iff _ _).2 fun e he =>
      hx e (Finsupp.mem_support_iff.2 he)] at hx'
  · exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.span_mono (fun r hr => hr.1) h)

end WFoamB
