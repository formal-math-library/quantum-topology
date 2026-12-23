/-
Chords in the algebra of chord diagrams on strands: finiteness, cabling and commutation.
-/
import Canon.Lemmas.StrandChord.Completed

/-!
# Chords in the algebra of chord diagrams on strands

The diagram `Diagram.chord i j` with one chord between two different strands has its two end
points at height `0`.  From this we compute the products of two such diagrams and get, in the
algebra of chord diagrams `ChordAlgebra R ι`:

* `ChordAlgebra.finite_degreePart`: on finitely many strands each part of fixed degree is a
  finitely generated module;
* `Diagram.chord_comm`: the chord between `i` and `j` is the chord between `j` and `i`;
* `ChordAlgebra.pull_of_chord`: a cabling map sends a chord to the sum of the chords between
  the copies of its two strands;
* `ChordAlgebra.of_chord_mul_comm`: chords on disjoint pairs of strands commute;
* `ChordAlgebra.of_chord_mul_add`: the four-term relation in the form
  `t_ij (t_ik + t_jk) = (t_ik + t_jk) t_ij`.
-/

namespace StrandChord

namespace Diagram

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The diagram of a valid raw chord set is not changed when all heights on each strand are
raised by a constant. -/
theorem ofRaw_image_add {T : Finset (Sym2 (ι × ℕ))} (hT : Raw.IsValid T) (c : ι → ℕ) :
    ofRaw (T.image (Sym2.map (fun z : ι × ℕ => (z.1, z.2 + c z.1)))) = ofRaw T :=
  ofRaw_image hT (fun _ _ => rfl) (fun x _ y _ h1 h2 => by
    show x.2 + c x.1 < y.2 + c y.1
    rw [h1]
    exact Nat.add_lt_add_right h2 _)

/-- The diagram with one chord between two different strands, with both end points at height
`0`. -/
theorem chord_eq_ofRaw {i j : ι} (h : i ≠ j) : chord i j = ofRaw {s((i, 0), (j, 0))} := by
  have hv : Raw.IsValid ({s((i, 0), (j, 0))} : Finset (Sym2 (ι × ℕ))) :=
    Raw.isValid_singleton (fun e => h (Prod.mk.inj e).1)
  rw [← ofRaw_image_add hv (fun a => if a = j then 1 else 0)]
  unfold chord
  rw [Finset.image_singleton, Sym2.map_mk]
  simp only [if_neg h, if_true, Nat.zero_add]

/-- The chord of the diagram with one chord between two different strands. -/
theorem chords_chord {i j : ι} (h : i ≠ j) : (chord i j).chords = {s((i, 0), (j, 0))} := by
  rw [chord_eq_ofRaw h]
  refine chords_ofRaw (Raw.isValid_singleton (fun e => h (Prod.mk.inj e).1)) ?_
  intro x hx k hk
  rw [Raw.points_singleton, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> exact absurd hk (Nat.not_lt_zero _)

/-- (CH2) The diagram with one chord between two different strands does not depend on the order
of the strands. -/
theorem chord_comm {i j : ι} (h : i ≠ j) : chord i j = chord j i := by
  apply ext_chords
  rw [chords_chord h, chords_chord h.symm, Sym2.eq_swap]

/-- The number of end points on each strand of the diagram with one chord between two different
strands. -/
theorem count_chord {i j : ι} (h : i ≠ j) (a : ι) :
    (chord i j).count a = if a = i ∨ a = j then 1 else 0 := by
  unfold count
  rw [chords_chord h, Raw.points_singleton]
  by_cases hai : a = i
  · subst hai
    rw [if_pos (Or.inl rfl), Finset.filter_insert, if_pos rfl, Finset.filter_singleton,
      if_neg (fun e : j = a => h e.symm)]
    rfl
  · by_cases haj : a = j
    · subst haj
      rw [if_pos (Or.inr rfl), Finset.filter_insert, if_neg (fun e : i = a => hai e.symm),
        Finset.filter_singleton, if_pos rfl]
      rfl
    · rw [if_neg (by tauto), Finset.filter_insert, if_neg (fun e : i = a => hai e.symm),
        Finset.filter_singleton, if_neg (fun e : j = a => haj e.symm)]
      rfl

/-- The chords of a product of two one-chord diagrams on disjoint pairs of strands. -/
theorem chords_chord_mul_chord_of_disjoint {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (chord i j * chord k l).chords = {s((k, 0), (l, 0)), s((i, 0), (j, 0))} := by
  rw [chords_mul, chords_chord hij, chords_chord hkl, Finset.image_singleton, Sym2.map_mk,
    count_chord hkl, count_chord hkl, if_neg (by tauto), if_neg (by tauto)]
  rfl

/-- Two one-chord diagrams on disjoint pairs of strands commute. -/
theorem chord_mul_chord_comm {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    chord i j * chord k l = chord k l * chord i j := by
  apply ext_chords
  rw [chords_chord_mul_chord_of_disjoint hij hkl hik hil hjk hjl,
    chords_chord_mul_chord_of_disjoint hkl hij hik.symm hjk.symm hil.symm hjl.symm,
    Finset.pair_comm]

/-- The chords of a product of two one-chord diagrams with one common strand: the chord of the
first factor ends above the chord of the second factor on the common strand. -/
theorem chords_chord_mul_chord {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (chord i j * chord i k).chords = {s((i, 0), (k, 0)), s((i, 1), (j, 0))} := by
  rw [chords_mul, chords_chord hij, chords_chord hik, Finset.image_singleton, Sym2.map_mk,
    count_chord hik, count_chord hik, if_pos (Or.inl rfl), if_neg (by tauto)]
  rfl

/-- Adding to the chord between the strands `i` and `j` a chord from a third strand `k` that
ends on the strand `i` just below the first chord gives the first chord stacked on the chord
between `i` and `k`. -/
theorem ofRaw_insert_below {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ofRaw (insert s((k, 0), (i, 1)) {s((i, 2), (j, 2))}) = chord i j * chord i k := by
  rw [← ofRaw_chords (chord i j * chord i k),
    ← ofRaw_image_add (isValid_chords _) (fun a => if a = i then 1 else if a = j then 2 else 0),
    chords_chord_mul_chord hij hik hjk, Finset.image_insert, Finset.image_singleton, Sym2.map_mk,
    Sym2.map_mk]
  simp only [↓reduceIte, if_neg hij.symm, if_neg hik.symm, if_neg hjk.symm, Nat.zero_add,
    Nat.reduceAdd]
  rw [(Sym2.eq_swap : s((k, 0), (i, 1)) = s((i, 1), (k, 0)))]

/-- Adding to the chord between the strands `i` and `j` a chord from a third strand `k` that
ends on the strand `i` just above the first chord gives the chord between `i` and `k` stacked
on the first chord. -/
theorem ofRaw_insert_above {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ofRaw (insert s((k, 0), (i, 3)) {s((i, 2), (j, 2))}) = chord i k * chord i j := by
  rw [← ofRaw_chords (chord i k * chord i j),
    ← ofRaw_image_add (isValid_chords _) (fun a => if a = k then 0 else 2),
    chords_chord_mul_chord hik hij hjk.symm, Finset.image_insert, Finset.image_singleton,
    Sym2.map_mk, Sym2.map_mk]
  simp only [↓reduceIte, if_neg hik, if_neg hjk, Nat.zero_add, Nat.reduceAdd]
  rw [Finset.pair_comm, (Sym2.eq_swap : s((k, 0), (i, 3)) = s((i, 3), (k, 0)))]

/-- The four diagrams of the four-term relation of the one-chord diagram between the strands
`i` and `j` with a moving chord from a third strand `k`. -/
theorem fourTerm_chord {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (chord i j).fourTerm (i, 0) (j, 0) (k, 0) =
      ![chord i j * chord i k, chord i k * chord i j, chord i j * chord j k,
        chord j k * chord i j] := by
  have himg : (chord i j).chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) =
      {s((i, 2), (j, 2))} := by
    rw [chords_chord hij, Finset.image_singleton, Sym2.map_mk]
    rfl
  have himg' : (chord i j).chords.image (Sym2.map (fun z : ι × ℕ => (z.1, 4 * z.2 + 2))) =
      {s((j, 2), (i, 2))} := by
    rw [himg, Sym2.eq_swap]
  have h0 : (chord i j).addChord (k, 0) (i, 1) = chord i j * chord i k := by
    unfold addChord
    rw [himg, ofRaw_insert_below hij hik hjk]
  have h1 : (chord i j).addChord (k, 0) (i, 3) = chord i k * chord i j := by
    unfold addChord
    rw [himg, ofRaw_insert_above hij hik hjk]
  have h2 : (chord i j).addChord (k, 0) (j, 1) = chord i j * chord j k := by
    unfold addChord
    rw [himg', ofRaw_insert_below hij.symm hjk hik, chord_comm hij]
  have h3 : (chord i j).addChord (k, 0) (j, 3) = chord j k * chord i j := by
    unfold addChord
    rw [himg', ofRaw_insert_above hij.symm hjk hik, chord_comm hij]
  rw [← h0, ← h1, ← h2, ← h3]
  rfl

/-- The end points of a diagram with `d` chords have heights below `2 * d`. -/
theorem snd_lt_two_mul_degree (D : Diagram ι) {x : ι × ℕ} (hx : x ∈ Raw.points D.chords) :
    x.2 < 2 * D.degree := by
  have h1 : x.2 < D.count x.1 := (D.mem_points_iff x.1 x.2).mp hx
  have h2 : D.count x.1 ≤ (Raw.points D.chords).card := Finset.card_filter_le _ _
  have h3 : (Raw.points D.chords).card ≤ 2 * D.degree := by
    unfold Raw.points degree
    refine Finset.card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
    rw [Sym2.card_toFinset]
    split_ifs <;> omega
  omega

/-- On finitely many strands there are finitely many diagrams with a given number of chords. -/
theorem finite_setOf_degree_eq (ι : Type*) [DecidableEq ι] [Finite ι] (d : ℕ) :
    {D : Diagram ι | D.degree = d}.Finite := by
  cases nonempty_fintype ι
  refine Set.Finite.of_finite_image (f := Diagram.chords) ?_ (fun D _ E _ h => ext_chords h)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ Finset.range (2 * d) : Finset (ι × ℕ)).sym2.powerset)).subset ?_
  rintro _ ⟨D, hD, rfl⟩
  rw [Finset.mem_coe, Finset.mem_powerset]
  intro c hc
  rw [Finset.mem_sym2_iff]
  intro x hx
  rw [Finset.mem_product]
  refine ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
  have := D.snd_lt_two_mul_degree (Raw.mem_points.mpr ⟨c, hc, hx⟩)
  rwa [show D.degree = d from hD] at this

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- (CH1) On finitely many strands, the part of a given degree of the algebra of chord diagrams
is a finitely generated module: it is spanned by the finitely many diagrams of that degree. -/
theorem finite_degreePart (ι : Type*) [DecidableEq ι] [Finite ι] (d : ℕ) :
    Module.Finite R (degreePart R ι d) :=
  Module.Finite.span_of_finite R ((finite_setOf_degree_eq ι d).image _)

/-- (CH3) The cabling map sends the chord between two different strands to the sum of the
chords between a copy of the first strand and a copy of the second one. -/
theorem pull_of_chord [Fintype κ] (f : κ → Option ι) {i j : ι} (h : i ≠ j) :
    pull R f (of R ι (chord i j)) =
      ∑ a ∈ Finset.univ.filter (fun a => f a = some i),
        ∑ b ∈ Finset.univ.filter (fun b => f b = some j), of R κ (chord a b) := by
  rw [pull_of, sum_map_lifts, chords_chord h,
    sum_rawLifts_singleton f (u := (i, 0)) (v := (j, 0)) (fun e => h (Prod.mk.inj e).1)]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.mem_filter] at ha hb
  have hab : a ≠ b := by
    rintro rfl
    exact h (Option.some_injective _ (ha.2.symm.trans hb.2))
  rw [chord_eq_ofRaw hab]

variable {R}

/-- (CH4) The classes of two chords on disjoint pairs of strands commute. -/
theorem of_chord_mul_comm {i j k l : ι} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) (hjl : j ≠ l) :
    of R ι (chord i j) * of R ι (chord k l) = of R ι (chord k l) * of R ι (chord i j) := by
  rw [← map_mul, ← map_mul, chord_mul_chord_comm hij hkl hik hil hjk hjl]

/-- (CH5) The four-term relation for chords on three different strands: the chord between `i`
and `j` commutes with the sum of the chords from `i` and from `j` to a third strand `k`. -/
theorem of_chord_mul_add {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    of R ι (chord i j) * (of R ι (chord i k) + of R ι (chord j k)) =
      (of R ι (chord i k) + of R ι (chord j k)) * of R ι (chord i j) := by
  have hmem : s((i, 0), (j, 0)) ∈ (chord i j).chords := by
    rw [chords_chord hij]
    exact Finset.mem_singleton_self _
  have key := of_fourTerm R hmem (k, 0)
  rw [fourTerm_chord hij hik hjk] at key
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact key

end ChordAlgebra

namespace CompletedChordAlgebra

open Diagram

variable (R : Type*) [CommRing R] [Algebra ℚ R] {ι : Type*} [DecidableEq ι]

/-- In the completed algebra, half the chord between `i` and `j` commutes with the sum of the
halves of the chords from `i` and from `j` to a third strand `k`. -/
theorem commute_halfChord_add {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (halfChord R i j) (halfChord R i k + halfChord R j k) := by
  have h := ChordAlgebra.of_chord_mul_add (R := R) hij hik hjk
  rw [mul_add, add_mul, ← map_mul, ← map_mul, ← map_mul, ← map_mul] at h
  have hd : ∀ a b c e : ι, (chord a b * chord c e).degree = 2 := fun a b c e => by
    rw [degree_mul, degree_chord, degree_chord]
  have h' : ofDiagram R (chord i j * chord i k) + ofDiagram R (chord i j * chord j k) =
      ofDiagram R (chord i k * chord i j) + ofDiagram R (chord j k * chord i j) := by
    apply GradedCompletion.ext
    intro d
    rw [map_add, map_add, component_ofDiagram, component_ofDiagram, component_ofDiagram,
      component_ofDiagram, hd, hd, hd, hd]
    by_cases h2 : d = 2
    · simp only [if_pos h2]
      exact h
    · simp only [if_neg h2, add_zero]
  have hh : ∀ a b : ι, halfChord R a b = algebraMap ℚ R 2⁻¹ • ofDiagram R (chord a b) :=
    fun _ _ => rfl
  rw [Commute, SemiconjBy, hh, hh, hh, ← smul_add, smul_mul_smul_comm, smul_mul_smul_comm,
    mul_add, add_mul, ← ofDiagram_mul, ← ofDiagram_mul, ← ofDiagram_mul, ← ofDiagram_mul, h']

end CompletedChordAlgebra

end StrandChord
