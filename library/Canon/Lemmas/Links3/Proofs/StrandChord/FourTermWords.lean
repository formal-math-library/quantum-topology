import Canon.Lemmas.Links3.Proofs.StrandChord.StrandDiagrams
import Canon.Lemmas.StrandChord.FourTerm
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.FourTermTravel

/-!
# The four-term relations of the two kinds of chord diagrams on strands

In a four-term relation one end of a chord travels around the ends of another chord.

## Main results

* `Published3.Links.StrandWord.ofRaw_chords_insert`: putting two ends with a new name into a family
  of words adds a chord to its diagram.
-/

namespace Published3.Links.StrandWord

open Finset StrandChord StrandChord.Diagram Canon.FiniteType

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] {m n k : ℕ}

omit [Fintype ι] in
/-- Two ways to place the ends of chords on strands, with the same strands and the same order along
each strand, give the same diagram. -/
theorem ofRaw_image_eq {E : Type*} [DecidableEq E] {C : Finset (Sym2 E)} {p q : E → ι × ℕ}
    {S : Set E} (hC : Raw.IsValid (C.image (Sym2.map p))) (hS : ∀ c ∈ C, ∀ x ∈ c, x ∈ S)
    (hp : Set.InjOn p S) (h1 : ∀ x ∈ S, (q x).1 = (p x).1)
    (h2 : ∀ x ∈ S, ∀ y ∈ S, (p x).1 = (p y).1 → (p x).2 < (p y).2 → (q x).2 < (q y).2) :
    ofRaw (C.image (Sym2.map q)) = ofRaw (C.image (Sym2.map p)) := by
  classical
  let φ : ι × ℕ → ι × ℕ := fun z => if h : ∃ x ∈ S, p x = z then q h.choose else z
  have hφ {x : E} (hx : x ∈ S) : φ (p x) = q x := by
    have h : ∃ y ∈ S, p y = p x := ⟨x, hx, rfl⟩
    rw [show φ (p x) = q h.choose from dif_pos h, hp h.choose_spec.1 hx h.choose_spec.2]
  have hpts {z : ι × ℕ} (hz : z ∈ Raw.points (C.image (Sym2.map p))) : ∃ x ∈ S, p x = z := by
    obtain ⟨_, hd, hz⟩ := Raw.mem_points.1 hz
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hd
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hz
    exact ⟨x, hS c hc x hx, rfl⟩
  have h : C.image (Sym2.map q) = (C.image (Sym2.map p)).image (Sym2.map φ) := by
    rw [image_image]
    refine image_congr fun c hc => ?_
    rw [Function.comp_apply, Sym2.map_map]
    exact Sym2.map_congr fun x hx => (hφ (hS c hc x hx)).symm
  rw [h]
  refine ofRaw_image hC (fun z hz => ?_) fun z hz z' hz' h h' => ?_
  · obtain ⟨x, hx, rfl⟩ := hpts hz
    rw [hφ hx, h1 x hx]
  · obtain ⟨x, hx, rfl⟩ := hpts hz
    obtain ⟨y, hy, rfl⟩ := hpts hz'
    rw [hφ hx, hφ hy]
    exact h2 x hx y hy h h'

/-- The family of words with the name `a` put in at the place `z`. -/
def insertAt (w : ι → List α) (z : ι × ℕ) (a : α) : ι → List α :=
  Function.update w z.1 ((w z.1).insertIdx z.2 a)

/-- The place of an end after a new end has been put in at `z`. -/
def shift (z x : ι × ℕ) : ι × ℕ := (x.1, if x.1 = z.1 ∧ z.2 ≤ x.2 then x.2 + 1 else x.2)

omit [Fintype ι] [DecidableEq α] in
/-- The names after one name has been put in. -/
theorem letter_insertAt {w : ι → List α} {z : ι × ℕ} (hz : z.2 ≤ (w z.1).length) (a : α)
    {x : ι × ℕ} {b : α} : letter (insertAt w z a) x = some b ↔
      x = z ∧ b = a ∨ ∃ y, letter w y = some b ∧ shift z y = x := by
  obtain ⟨i, l⟩ := z
  obtain ⟨j, k⟩ := x
  simp only [letter, insertAt, shift, Prod.exists, Prod.mk.injEq] at hz ⊢
  by_cases hij : j = i
  · subst hij
    simp only [Function.update_self, List.getElem?_insertIdx, true_and]
    constructor
    · intro h
      split_ifs at h with h1 h2
      · exact .inr ⟨j, k, h, rfl, by simp [h1]⟩
      · exact .inl ⟨h2, (Option.some.inj h).symm⟩
      · exact .inr ⟨j, k - 1, h, rfl, by rw [if_pos ⟨rfl, by omega⟩]; omega⟩
    · rintro (⟨rfl, rfl⟩ | ⟨j, k, h, rfl, rfl⟩)
      · simp [hz]
      · by_cases hk : l ≤ k
        · simp [hk, h, show ¬ k + 1 < l by omega, show k + 1 ≠ l by omega]
        · simp [hk, h, show k < l by omega]
  · rw [Function.update_of_ne hij]
    constructor
    · exact fun h => .inr ⟨j, k, h, rfl, if_neg fun h => hij h.1⟩
    · rintro (⟨⟨rfl, -⟩, -⟩ | ⟨j, k, h, rfl, rfl⟩)
      · exact absurd rfl hij
      · rwa [if_neg fun h => hij h.1]

/-- The chords of a family of words, from a list of its ends by other names. -/
theorem chords_eq_image {E : Type*} [DecidableEq E] {w : ι → List α} {C : Finset (Sym2 E)}
    {q : E → ι × ℕ} {l : E → Option α} (hq : Set.InjOn q {e | l e ≠ none})
    (hw : ∀ z b, letter w z = some b ↔ ∃ e, l e = some b ∧ q e = z)
    (hC : ∀ e e', s(e, e') ∈ C ↔ e ≠ e' ∧ ∃ b, l e = some b ∧ l e' = some b) :
    chords w = C.image (Sym2.map q) := by
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_chords, mem_image]
    constructor
    · rintro ⟨hne, b, hx, hy⟩
      obtain ⟨e, he, rfl⟩ := (hw x b).1 hx
      obtain ⟨e', he', rfl⟩ := (hw y b).1 hy
      exact ⟨s(e, e'), (hC e e').2 ⟨fun h => hne (h ▸ rfl), b, he, he'⟩, rfl⟩
    · rintro ⟨d, hd, h⟩
      induction d using Sym2.ind with
      | _ e e' =>
        obtain ⟨hne, b, he, he'⟩ := (hC e e').1 hd
        have hne : q e ≠ q e' := fun h => hne (hq (by simp [he]) (by simp [he']) h)
        have he := (hw (q e) b).2 ⟨e, he, rfl⟩
        have he' := (hw (q e') b).2 ⟨e', he', rfl⟩
        rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [⟨hne, b, he, he'⟩, ⟨hne.symm, b, he', he⟩]

omit [DecidableEq α] [Fintype ι] in
theorem shift_injective (z : ι × ℕ) : Function.Injective (shift z) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ h
  simp only [shift, Prod.mk.injEq] at h
  grind

omit [DecidableEq α] [Fintype ι] in
theorem shift_ne (z x : ι × ℕ) : shift z x ≠ z := by
  obtain ⟨i, k⟩ := z
  obtain ⟨j, l⟩ := x
  simp only [shift, ne_eq, Prod.mk.injEq]
  grind

omit [DecidableEq α] in
/-- The places next to an end are places of the family of words. -/
theorem shift_add_le_length {u : ι → List α} {z x : ι × ℕ} (hz : z.2 ≤ (u z.1).length)
    (hx : x ∈ ends u) {t : ℕ} (ht : t ≤ 1) (a : α) :
    (shift z x).2 + t ≤ (insertAt u z a (shift z x).1).length := by
  obtain ⟨b, hb⟩ := mem_ends.1 hx
  obtain ⟨h, -⟩ := List.getElem?_eq_some_iff.1 ((letter_insertAt hz a).2 (.inr ⟨x, hb, rfl⟩))
  exact (Nat.add_le_add_left ht _).trans h

/-- **Putting two ends with a new name into a family of words adds a chord to its diagram**: one end
at the place `z`, the other just before an end `x`, if `t` is zero, or just after it, if `t` is
one. -/
theorem ofRaw_chords_insert {u : ι → List α}
    (hu : ∀ z a, letter u z = some a → ∑ i, (u i).count a = 2) {a : α}
    (ha : ∀ z, letter u z ≠ some a) {z x : ι × ℕ} (hz : z.2 ≤ (u z.1).length) (hx : x ∈ ends u)
    {t : ℕ} (ht : t ≤ 1) :
    ofRaw (chords (insertAt (insertAt u z a) ((shift z x).1, (shift z x).2 + t) a)) =
      (ofRaw (chords u)).addChord (z.1, 4 * z.2) (x.1, 4 * x.2 + (1 + 2 * t)) := by
  set y : ι × ℕ := ((shift z x).1, (shift z x).2 + t)
  let C : Finset (Sym2 (Option (Option (ι × ℕ)))) :=
    insert s(some none, none) ((chords u).image (Sym2.map (some ∘ some)))
  let p : Option (Option (ι × ℕ)) → ι × ℕ
    | none => (x.1, 4 * x.2 + (1 + 2 * t))
    | some none => (z.1, 4 * z.2)
    | some (some v) => (v.1, 4 * v.2 + 2)
  let q : Option (Option (ι × ℕ)) → ι × ℕ
    | none => y
    | some none => shift y z
    | some (some v) => shift y (shift z v)
  let l : Option (Option (ι × ℕ)) → Option α
    | none => a
    | some none => a
    | some (some v) => letter u v
  have hq : Function.Injective q := by
    rintro (_ | _ | v) (_ | _ | v') h
    exacts [rfl, (shift_ne _ _ h.symm).elim, (shift_ne _ _ h.symm).elim, (shift_ne _ _ h).elim, rfl,
      (shift_ne _ _ (shift_injective y h).symm).elim, (shift_ne _ _ h).elim,
      (shift_ne _ _ (shift_injective y h)).elim,
      congrArg _ (congrArg _ (shift_injective z (shift_injective y h)))]
  have hy : y.2 ≤ (insertAt u z a y.1).length := shift_add_le_length hz hx ht a
  have h1 : chords (insertAt (insertAt u z a) y a) = C.image (Sym2.map q) := by
    refine chords_eq_image (l := l) hq.injOn (fun v c => ?_) fun e e' => ?_
    · rw [letter_insertAt hy]
      simp only [letter_insertAt hz]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨_, ⟨rfl, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩)
        exacts [⟨none, rfl, rfl⟩, ⟨some none, rfl, rfl⟩, ⟨some (some v), hv, rfl⟩]
      · rintro ⟨_ | _ | v, hv, rfl⟩
        exacts [.inl ⟨rfl, (Option.some.inj hv).symm⟩,
          .inr ⟨z, .inl ⟨rfl, (Option.some.inj hv).symm⟩, rfl⟩, .inr ⟨_, .inr ⟨v, hv, rfl⟩, rfl⟩]
    · rw [mem_insert, mem_image]
      constructor
      · rintro (h | ⟨d, hd, h⟩)
        · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨by simp, a, rfl, rfl⟩
        · induction d using Sym2.ind with
          | _ v v' =>
            obtain ⟨hne, b, hv, hv'⟩ := mk_mem_chords.1 hd
            rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [⟨by simpa using hne, b, hv, hv'⟩, ⟨by simpa using hne.symm, b, hv', hv⟩]
      · rintro ⟨hne, b, he, he'⟩
        rcases e with _ | _ | v <;> rcases e' with _ | _ | v'
        · exact absurd rfl hne
        · exact .inl Sym2.eq_swap
        · exact (ha v' (he'.trans he.symm)).elim
        · exact .inl rfl
        · exact absurd rfl hne
        · exact (ha v' (he'.trans he.symm)).elim
        · exact (ha v (he.trans he'.symm)).elim
        · exact (ha v (he.trans he'.symm)).elim
        · exact .inr ⟨s(v, v'), mk_mem_chords.2 ⟨fun h => hne (h ▸ rfl), b, he, he'⟩, rfl⟩
  have h2 : C.image (Sym2.map p) = insert s((z.1, 4 * z.2), (x.1, 4 * x.2 + (1 + 2 * t)))
      ((ofRaw (chords u)).chords.image (Sym2.map fun z => (z.1, 4 * z.2 + 2))) := by
    rw [chords_ofRaw hu, image_insert, image_image, Sym2.map_mk, ← Sym2.map_comp]
    rfl
  rw [h1, addChord, ← h2]
  refine ofRaw_image_eq (S := {e | l e ≠ none}) ?_ ?_ ?_ ?_ ?_
  · rw [h2]
    exact addChord_raw_isValid _ (by simp; omega) (by simp) (by simp; omega)
  · intro c hc e he
    rcases mem_insert.1 hc with rfl | hc
    · rcases Sym2.mem_iff.1 he with rfl | rfl <;> exact Option.some_ne_none a
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 hc
      obtain ⟨v, ⟨v', rfl⟩, rfl⟩ := Sym2.mem_map.1 he
      obtain ⟨-, b, hv, -⟩ := mk_mem_chords.1 hd
      exact fun h => Option.some_ne_none b (hv.symm.trans h)
  · rintro (_ | _ | ⟨i, k⟩) - (_ | _ | ⟨j, l⟩) - h <;> simp only [p, Prod.mk.injEq] at h ⊢ <;> grind
  · rintro (_ | _ | v) -
    exacts [rfl, rfl, rfl]
  · rintro (_ | _ | ⟨i, k⟩) - (_ | _ | ⟨j, l⟩) - h h' <;> simp only [p, q, shift, y] at h h' ⊢ <;>
      grind

omit [Fintype ι] [DecidableEq α] in
/-- Every name can be taken out of a family of words and put in again. -/
theorem exists_insertAt_eq {w : ι → List α} {z : ι × ℕ} {a : α} (h : letter w z = some a) :
    ∃ u, z.2 ≤ (u z.1).length ∧ insertAt u z a = w := by
  obtain ⟨hz, rfl⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨Function.update w z.1 ((w z.1).eraseIdx z.2), ?_, ?_⟩
  · rw [Function.update_self, List.length_eraseIdx_of_lt hz]
    omega
  · rw [insertAt, Function.update_self, List.insertIdx_eraseIdx_getElem, Function.update_idem,
      Function.update_eq_self]

/-- The number of times a name occurs after a name has been put in. -/
theorem sum_count_insertAt {u : ι → List α} {z : ι × ℕ} (hz : z.2 ≤ (u z.1).length) (a b : α) :
    ∑ i, (insertAt u z a i).count b = ∑ i, (u i).count b + if a = b then 1 else 0 := by
  have key (i : ι) : (insertAt u z a i).count b =
      (u i).count b + if i = z.1 then (if a = b then 1 else 0) else 0 := by
    by_cases hi : i = z.1
    · subst hi
      simp [insertAt, (List.perm_insertIdx a _ hz).count_eq, List.count_cons]
    · simp [insertAt, hi]
  simp [key, sum_add_distrib]

/-- A travelling end goes past the two ends of the fixed chord. -/
theorem sum_travel_insertAt {M : Type*} [AddCommGroup M] {u : ι → List α} {z x y : ι × ℕ} {a b : α}
    (hz : z.2 ≤ (u z.1).length) (hab : b ≠ a) (hxy : x ≠ y)
    (hb : ∀ v, letter u v = some b ↔ v = x ∨ v = y) (G : (ι → List α) → M) :
    ∑ i, travel b a (insertAt u z a i) (fun l => G (Function.update (insertAt u z a) i l)) =
      (G (insertAt (insertAt u z a) ((shift z x).1, (shift z x).2 + 1) a) -
          G (insertAt (insertAt u z a) ((shift z x).1, (shift z x).2 + 0) a)) +
        (G (insertAt (insertAt u z a) ((shift z y).1, (shift z y).2 + 1) a) -
          G (insertAt (insertAt u z a) ((shift z y).1, (shift z y).2 + 0) a)) := by
  have h : (ends (insertAt u z a)).filter (fun v => letter (insertAt u z a) v = some b) =
      {shift z x, shift z y} := by
    ext v
    rw [mem_filter, mem_ends, and_iff_right_of_imp fun h => ⟨b, h⟩, letter_insertAt hz]
    simp [hab, hb, eq_comm]
  rw [← sum_pair (f := fun v : ι × ℕ => G (insertAt (insertAt u z a) (v.1, v.2 + 1) a) -
    G (insertAt (insertAt u z a) (v.1, v.2 + 0) a)) ((shift_injective z).ne hxy), ← h, sum_filter,
    ends, sum_map, sum_sigma]
  refine sum_congr rfl fun i _ => ?_
  rw [travel_eq_sum, sum_range]
  refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  change _ ↔ (insertAt u z a i)[(k : ℕ)]? = some b
  rw [List.getElem?_eq_getElem k.2, Option.some.injEq, List.get_eq_getElem]

/-- **The official classes of diagrams satisfy the four-term relations.** -/
theorem satisfiesFourTerm_of (R : Type*) [CommRing R] : SatisfiesFourTerm
    fun D : ChordDiagram (Skeleton.strands m) n => ChordAlgebra.of R (Fin m) (toDiagram D) := by
  intro T
  have hw (b : Fin n) : ∑ i, (T.word (.inr i)).count b = if b = T.movingChord then 1 else 2 := by
    rw [← T.count_eq b, Fintype.sum_sum_type]
    exact (zero_add _).symm
  obtain ⟨z, hz⟩ := exists_single (w := fun i : Fin m => T.word (.inr i))
    ((hw _).trans (if_pos rfl))
  obtain ⟨u, hzu, hu⟩ := exists_insertAt_eq ((hz z).2 rfl)
  have hcount (b : Fin n) : ∑ i, (u i).count b = if b = T.movingChord then 0 else 2 := by
    have h := sum_count_insertAt hzu T.movingChord b
    simp only [hu, hw] at h
    split_ifs at h ⊢ <;> grind
  have ha (x : Fin m × ℕ) : letter u x ≠ some T.movingChord := fun h => by
    have h' := card_filter_letter u T.movingChord
    rw [hcount, if_pos rfl, card_eq_zero, filter_eq_empty_iff] at h'
    exact h' (mem_ends.2 ⟨_, h⟩) h
  have hu' (x : Fin m × ℕ) (b : Fin n) (h : letter u x = some b) : ∑ i, (u i).count b = 2 :=
    (hcount b).trans (if_neg (by rintro rfl; exact ha x h))
  obtain ⟨x, y, hxy, hb⟩ := exists_pair
    ((hcount T.fixedChord).trans (if_neg T.fixedChord_ne_movingChord))
  have hx := mem_ends.2 ⟨_, (hb x).2 (.inl rfl)⟩
  have hy := mem_ends.2 ⟨_, (hb y).2 (.inr rfl)⟩
  rw [T.sum_fixedEnds (fun D => ChordAlgebra.of R (Fin m) (toDiagram D))
    (fun v => ChordAlgebra.of R (Fin m) (ofRaw (chords fun i => v (.inr i)))) fun w => by
      rw [toDiagram_mk, wordDiagram], Fintype.sum_sum_type,
    Fintype.sum_eq_zero _ fun i => i.elim0, zero_add]
  have h := sum_travel_insertAt hzu T.fixedChord_ne_movingChord hxy hb
    fun v => ChordAlgebra.of R (Fin m) (ofRaw (chords v))
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (h.trans ?_)
  · rw [hu]
    exact congrArg _ (funext fun l => congrArg
      (fun v => ChordAlgebra.of R (Fin m) (ofRaw (chords v)))
      (Function.update_comp_eq_of_injective T.word Sum.inr_injective i l))
  · rw [ofRaw_chords_insert hu' ha hzu hx le_rfl, ofRaw_chords_insert hu' ha hzu hy le_rfl,
      ofRaw_chords_insert hu' ha hzu hx zero_le_one, ofRaw_chords_insert hu' ha hzu hy zero_le_one,
      sub_add_sub_comm, sub_eq_zero]
    have hmem : s(x, y) ∈ (ofRaw (chords u)).chords := by
      rw [chords_ofRaw hu', mk_mem_chords]
      exact ⟨hxy, _, (hb x).2 (.inl rfl), (hb y).2 (.inr rfl)⟩
    have h4 := ChordAlgebra.of_fourTerm R hmem z
    simp only [Diagram.fourTerm, Matrix.cons_val] at h4
    exact h4.symm

end Published3.Links.StrandWord
