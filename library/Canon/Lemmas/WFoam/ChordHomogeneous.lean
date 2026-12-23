import Canon.Lemmas.WFoam.ChordRel.Basic

/-!
# The number of chords in the relations of chord diagrams

Every generating relation between chord diagrams on trivalent graph skeleta involves diagrams
with one number of chords only (`WFoamB.ChordRel.chords_of_mem_fourTTerms`,
`WFoamB.ChordRel.chords_of_mem_viTerms`). So a chord diagram without chords is no relation,
and neither is a chord diagram with one chord and no vertex
(`WFoamB.ChordRel.cls_ne_zero_of_no_chord`, `WFoamB.ChordRel.cls_ne_zero_of_one_chord`).
-/

namespace WFoamB.ChordRel

open Diagram SKTG

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- Two writings of one chord diagram have as many chords. -/
theorem Rewritten.length_chords {d d' : Diagram Unit} (h : Rewritten d d') :
    d'.chords.length = d.chords.length := by
  rcases h with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
  · rw [h.2.2.2.1]
  · rfl
  · rfl

/-- The diagrams of a 4T relation have the chords of its diagram. -/
theorem chords_of_mem_fourTTerms {d : Diagram Unit} {a b : ℕ} {t : ℤ × Diagram Unit}
    (ht : t ∈ ArrowRel.fourTTerms d a b) : t.2.chords = d.chords := by
  simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> rfl

/-- The diagrams of a VI relation have the chords of its diagram. -/
theorem chords_of_mem_viTerms {d : Diagram Unit} {v : ℕ} {m : Mark} {t : ℤ × Diagram Unit}
    (ht : t ∈ ArrowRel.viTerms d v m) : t.2.chords = d.chords := by
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
  rfl

/-- The value of a function on a list on whose diagrams it vanishes. -/
theorem evalTerms_eq_zero_of_forall {F : Diagram Unit → M} {ts : List (ℤ × Diagram Unit)}
    (h : ∀ t ∈ ts, F t.2 = 0) : evalTerms K F ts = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [evalTerms_cons, h t List.mem_cons_self, smul_zero, zero_add,
      ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

/-- The map that is `1` on the diagrams without chords and `0` on the others respects the
relations. -/
theorem respects_no_chord :
    Respects K fun e : Diagram Unit => if e.chords.length = 0 then (1 : K) else 0 :=
  ⟨fun e e' _ _ _ hr => by simp only [hr.length_chords],
    fun e a b _ _ ha _ _ => evalTerms_eq_zero_of_forall fun t ht => by
      rw [chords_of_mem_fourTTerms ht, if_neg (by omega)],
    fun e v m _ he _ hm => evalTerms_eq_zero_of_forall fun t ht => by
      have : 0 < e.chords.length := by
        rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
        · have := he.1.chord_lt hm (c := c) rfl; omega
        · have := he.1.chord_lt hm (c := c) rfl; omega
        · exact absurd hm he.2.2.1
      rw [chords_of_mem_viTerms ht, if_neg (by omega)]⟩

/-- A chord diagram without chords is no relation. -/
theorem cls_ne_zero_of_no_chord {d : Diagram Unit} (hd : IsChordDiagram d)
    (h : d.chords.length = 0) : cls K d ≠ 0 := by
  have hF := respects_no_chord (K := K)
  intro h0
  rw [cls_val ⟨d, hd⟩, Submodule.Quotient.mk_eq_zero] at h0
  have := hF.map_eq_zero (fun e : Diag => if e.1.chords.length = 0 then (1 : K) else 0)
    (fun _ => rfl) h0
  rw [Finsupp.linearCombination_single, if_pos h, smul_eq_mul, mul_one] at this
  exact one_ne_zero this

/-- A chord diagram with one chord and no vertex is no relation: there is no one-term
relation. -/
theorem cls_ne_zero_of_one_chord {d : Diagram Unit} (hd : IsChordDiagram d)
    (hv : d.vertices = []) (h : d.chords.length = 1) : cls K d ≠ 0 := by
  have hF : Respects K fun e : Diagram Unit =>
      if e.vertices = [] ∧ e.chords.length = 1 then (1 : K) else 0 :=
    ⟨fun e e' _ _ _ hr => by simp only [hr.length_chords, hr.sameShape.2.1],
      fun e a b _ _ ha hb hab => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
        rw [chords_of_mem_fourTTerms ht] at h'
        omega,
      fun e v m _ _ hve _ => evalTerms_eq_zero_of_forall fun t ht => if_neg fun h' => by
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        have e0 : e.vertices = [] := h'.1
        simp [e0] at hve⟩
  intro h0
  rw [cls_val ⟨d, hd⟩, Submodule.Quotient.mk_eq_zero] at h0
  have := hF.map_eq_zero
    (fun e : Diag => if e.1.vertices = [] ∧ e.1.chords.length = 1 then (1 : K) else 0)
    (fun _ => rfl) h0
  rw [Finsupp.linearCombination_single, if_pos ⟨hv, h⟩, smul_eq_mul, mul_one] at this
  exact one_ne_zero this

end WFoamB.ChordRel
