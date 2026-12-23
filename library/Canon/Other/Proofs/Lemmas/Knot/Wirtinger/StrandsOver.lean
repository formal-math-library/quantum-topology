import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.ArcFunction
import Canon.Other.Proofs.Lemmas.Knot.Wirtinger.SimpleBox

/-!
# The strands over a point of the complement

With a diagram placed on the link, a point of the complement has no strand over it, or a single
one, which is not a lower strand there, or both strands of exactly one crossing.
-/

noncomputable section

open Set

namespace Canon.LinkDiagram.Visits

variable {D : LinkDiagram} {L : Link} (V : D.Visits L) {c : Fin D.numCrossings}
  {q : EuclideanSpace ℝ (Fin 3)}

/-- Both strands of the crossing `c` lie over `q`. -/
def IsBelow (c : Fin D.numCrossings) (q : EuclideanSpace ℝ (Fin 3)) : Prop :=
  L.Overlies (V.comp (c, false)) (V.time (c, false)) q

lemma IsBelow.overlies (h : V.IsBelow c q) (b : Bool) :
    L.Overlies (V.comp (c, b)) (V.time (c, b)) q := by
  cases b
  · exact h
  · exact ⟨(V.meets c).trans h.1, h.2.trans (V.higher c).le⟩

/-- Visits with the same shadow belong to the same crossing. -/
lemma fst_eq_of_shadow_eq {x y : Fin D.numCrossings × Bool}
    (h : L.shadow (V.comp x) (V.time x) = L.shadow (V.comp y) (V.time y)) : x.1 = y.1 := by
  have hm : ∀ (d : Fin D.numCrossings) (b : Bool), L.shadow (V.comp (d, b)) (V.time (d, b)) =
      L.shadow (V.comp (d, !b)) (V.time (d, !b)) := fun d b => by
    cases b
    exacts [(V.meets d).symm, V.meets d]
  rcases V.generic.double (V.strand x) (V.strand (x.1, !x.2)) (V.strand y) (V.time_mem _)
    (V.time_mem _) (V.time_mem _) (hm x.1 x.2) h with e | e | e
  · simpa [Prod.ext_iff] using V.injective e
  · exact (congrArg Prod.fst (V.injective e) :)
  · exact (congrArg Prod.fst (V.injective e) :)

/-- The only points of the link over a point below a crossing are its two strands. -/
lemma IsBelow.exists_eq (h : V.IsBelow c q) {i : Fin L.numComponents} {t : ℝ}
    (ht : L.Overlies i t q) : ∃ (b : Bool) (k : ℤ), i = V.comp (c, b) ∧ t = V.time (c, b) + k := by
  have h' : L.shadow i (Int.fract t) = L.shadow (V.comp (c, false)) (V.time (c, false)) := by
    rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by push_cast; rw [Int.fract]; ring,
      L.shadow_add_int, ht.1, ← h.1]
  have hmem : Int.fract t ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  rcases V.generic.double (V.strand (c, false)) (V.strand (c, true)) (i, Int.fract t)
    (V.time_mem _) (V.time_mem _) hmem (V.meets c).symm h'.symm with e | e | e
  · simpa [Prod.ext_iff] using V.injective e
  · refine ⟨false, ⌊t⌋, (congrArg Prod.fst e).symm, ?_⟩
    rw [show V.time (c, false) = Int.fract t from congrArg Prod.snd e, Int.fract_add_floor]
  · refine ⟨true, ⌊t⌋, (congrArg Prod.fst e).symm, ?_⟩
    rw [show V.time (c, true) = Int.fract t from congrArg Prod.snd e, Int.fract_add_floor]

/-- A point over which a single strand lies is not below a crossing. -/
lemma not_isUnder_of_onlyUnder {i : Fin L.numComponents} {t : ℝ} (h : L.OnlyUnder i t q) :
    ¬ V.IsUnder i t := by
  rintro ⟨d, k, rfl, rfl⟩
  have hb : V.IsBelow d q := (L.overlies_add_int_iff _ _ k q).1 h.1
  obtain ⟨hi, m, hm⟩ := h.2 _ _ (hb.overlies (V := V) true)
  have := (V.eq_of_time_eq (x := (d, true)) (y := (d, false)) (k := 0) (k' := k + m) hi
    (by push_cast; linarith [hm])).1
  simp at this

/-- No strand lies over a point, or a single one, or both strands of a crossing. -/
lemma trichotomy (q : ↥L.complement) :
    q ∈ L.upperRegion ∨ (∃ i t, L.OnlyUnder i t q.1) ∨ ∃ c, V.IsBelow c q.1 := by
  by_cases hR : q ∈ L.upperRegion
  · exact .inl hR
  · obtain ⟨i, t, ht⟩ : ∃ i t, L.Overlies i t q.1 := by
      simpa [Link.upperRegion] using hR
    by_cases ho : L.OnlyUnder i t q.1
    · exact .inr (.inl ⟨i, t, ho⟩)
    · obtain ⟨j, u, hu, hne⟩ : ∃ j u, L.Overlies j u q.1 ∧ ¬(j = i ∧ ∃ k : ℤ, u = t + k) := by
        simpa [Link.OnlyUnder, ht] using ho
      -- two different strands over a point make a crossing
      have hdp : L.IsDoublePoint (i, Int.fract t) := by
        refine ⟨(j, Int.fract u), ⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ?_, ?_⟩
        · rintro ⟨rfl, k, hk⟩
          refine hne ⟨rfl, ⌊u⌋ - ⌊t⌋ - k, ?_⟩
          push_cast
          linarith [Int.fract_add_floor t, Int.fract_add_floor u, hk]
        · show L.shadow j (Int.fract u) = L.shadow i (Int.fract t)
          rw [Int.fract, Int.fract, sub_eq_add_neg, sub_eq_add_neg, ← Int.cast_neg, ← Int.cast_neg,
            L.shadow_add_int, L.shadow_add_int, hu.1, ht.1]
      obtain ⟨⟨d, b⟩, hd⟩ := (V.mem_range (i, Int.fract t)).2
        ⟨⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, hdp⟩
      refine .inr (.inr ⟨d, ?_⟩)
      have hover : L.Overlies (V.comp (d, b)) (V.time (d, b)) q.1 := by
        rw [← L.overlies_add_int_iff _ _ ⌊t⌋, show V.comp (d, b) = i from congrArg Prod.fst hd,
          show V.time (d, b) = Int.fract t from congrArg Prod.snd hd, Int.fract_add_floor]
        exact ht
      cases b with
      | false => exact hover
      | true =>
        -- the strand `j` must be the lower one
        obtain ⟨⟨d', b'⟩, hd'⟩ := (V.mem_range (j, Int.fract u)).2
          ⟨⟨Int.fract_nonneg u, Int.fract_lt_one u⟩, ⟨(i, Int.fract t),
            ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩, fun ⟨hij, k, hk⟩ => hne ⟨hij.symm,
              ⟨⌊u⌋ - ⌊t⌋ + k, by
                push_cast; linarith [Int.fract_add_floor t, Int.fract_add_floor u, hk]⟩⟩, by
            show L.shadow i (Int.fract t) = L.shadow j (Int.fract u)
            rw [Int.fract, Int.fract, sub_eq_add_neg, sub_eq_add_neg, ← Int.cast_neg,
              ← Int.cast_neg, L.shadow_add_int, L.shadow_add_int, hu.1, ht.1]⟩⟩
        have hover' : L.Overlies (V.comp (d', b')) (V.time (d', b')) q.1 := by
          rw [← L.overlies_add_int_iff _ _ ⌊u⌋, show V.comp (d', b') = j from congrArg Prod.fst hd',
            show V.time (d', b') = Int.fract u from congrArg Prod.snd hd', Int.fract_add_floor]
          exact hu
        obtain rfl : d' = d := V.fst_eq_of_shadow_eq (hover'.1.trans hover.1.symm)
        cases b' with
        | false => exact hover'
        | true =>
          exact absurd (hd'.symm.trans hd) fun e => hne ⟨congrArg Prod.fst e, ⌊u⌋ - ⌊t⌋, by
            have := congrArg Prod.snd e
            push_cast
            linarith [Int.fract_add_floor t, Int.fract_add_floor u, this]⟩

end Canon.LinkDiagram.Visits
