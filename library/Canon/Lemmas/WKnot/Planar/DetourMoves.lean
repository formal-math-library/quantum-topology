/-
Planar isotopies and virtual moves do not change what is read along the arc.
-/
import Canon.Lemmas.WKnot.Planar.Rows

/-!
# Planar isotopies and virtual moves

A part of a planar diagram and its image under a planar isotopy or a virtual move are read as the
same passages.
-/

namespace WKnot.PlanarSlice

variable {ι : Type*} {g : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))} {l l' u v : List PlanarSlice}
  {A B R R' S : List (ℕ × Bool)} {cs : List (ι × ℤˣ)} {p b c : ℕ} {x y z : ℕ × Bool}

/-- If a part of a list begins `d` places after the end of a first part, there are `d` entries
between them. -/
theorem exists_middle {α : Type*} {X Y A Z : List α} {d : ℕ} (h : X ++ Y = A ++ Z)
    (hl : A.length = X.length + d) : ∃ M, M.length = d ∧ A = X ++ M ∧ Y = M ++ Z := by
  obtain ⟨M, rfl, rfl⟩ | ⟨M, rfl, rfl⟩ := List.append_eq_append_iff.1 h
  · exact ⟨M, by simpa using hl, rfl, rfl⟩
  · have : M = [] := List.length_eq_zero_iff.1 (by simp at hl; omega)
    subst this
    exact ⟨[], by simp at hl; simp [hl], by simp, by simp⟩

/-- Two slices side by side are read in either order. -/
theorem exists_reads_exchange {s h : PlanarSlice} {d : ℕ}
    (hr : Reads g [s, h.setPos (s.pos + s.out + d)] R R' cs) :
    ∃ cs', cs'.Perm cs ∧ Reads g [h.setPos (s.pos + s.inp + d), s] R R' cs' := by
  rw [← List.singleton_append, reads_append] at hr
  obtain ⟨S, c, c', rfl, h1, h2⟩ := hr
  obtain ⟨A, I, O, B, hA, hI, hO, rfl, rfl, k1⟩ := exists_of_reads_singleton h1
  obtain ⟨A', I', O', B', hA', hI', hO', h3, rfl, k2⟩ := exists_of_reads_singleton h2
  rw [pos_setPos, ← hA, ← hO] at hA'
  rw [← List.append_assoc] at h3
  obtain ⟨M, hM, rfl, rfl⟩ := exists_middle h3 (by simpa using hA')
  refine ⟨c' ++ c, List.perm_append_comm, ?_⟩
  rw [← List.singleton_append, reads_append]
  refine ⟨A ++ (I ++ (M ++ (O' ++ B'))), c', c, rfl, ?_, ?_⟩
  · simpa [hA, hI, hM, add_assoc] using k2 (A ++ I ++ M) B'
  · simpa [hA] using k1 A (M ++ (O' ++ B'))

/-- Two slices side by side are read in either order. -/
theorem exists_reads_exchange' {s h : PlanarSlice} {d : ℕ}
    (hr : Reads g [h.setPos (s.pos + s.inp + d), s] R R' cs) :
    ∃ cs', cs'.Perm cs ∧ Reads g [s, h.setPos (s.pos + s.out + d)] R R' cs' := by
  rw [← List.singleton_append, reads_append] at hr
  obtain ⟨S, c, c', rfl, h1, h2⟩ := hr
  obtain ⟨A, I, O, B, hA, hI, hO, h3, rfl, k1⟩ := exists_of_reads_singleton h2
  obtain ⟨A', I', O', B', hA', hI', hO', rfl, rfl, k2⟩ := exists_of_reads_singleton h1
  rw [pos_setPos, ← hA, ← hI] at hA'
  rw [← List.append_assoc A] at h3
  obtain ⟨M, hM, rfl, rfl⟩ := exists_middle h3.symm (by simpa using hA')
  refine ⟨c' ++ c, List.perm_append_comm, ?_⟩
  rw [← List.singleton_append, reads_append]
  refine ⟨A ++ (O ++ (M ++ (I' ++ B'))), c', c, rfl, ?_, ?_⟩
  · simpa [hA] using k1 A (M ++ (I' ++ B'))
  · simpa [hA, hO, hM, add_assoc] using k2 (A ++ O ++ M) B'

/-- A minimum and a maximum with a common strand are straightened. -/
theorem reads_straighten_left (h : A.length = p) :
    Reads g [min p, max (p + 1)] (A ++ z :: B) S cs ↔ Reads g [] (A ++ z :: B) S cs := by
  simp only [reads_min h, reads_max_succ h, reads_nil]
  constructor
  · rintro ⟨x, rfl, h⟩
    simpa using h
  · exact fun h => ⟨z, by simp, h⟩

/-- A minimum and a maximum with a common strand are straightened. -/
theorem reads_straighten_right (h : A.length = p) :
    Reads g [min (p + 1), max p] (A ++ z :: B) S cs ↔ Reads g [] (A ++ z :: B) S cs := by
  simp only [reads_min_succ h, reads_max h, reads_nil]
  constructor
  · rintro ⟨x, rfl, h⟩
    simpa using h
  · exact fun h => ⟨(z.1, !z.2), by simp, by simpa using h⟩

/-- A crossing is turned as it passes a maximum. -/
theorem reads_turn_max (h : A.length = p) (o : Option Bool) :
    Reads g [cross p o, max (p + 1)] (A ++ x :: y :: z :: B) S cs ↔
      Reads g [cross (p + 1) (o.map not), max p] (A ++ x :: y :: z :: B) S cs := by
  cases o with
  | none =>
    simp only [Option.map_none, reads_max h, reads_max_succ h, reads_virtual h,
      reads_virtual_succ h, reads_nil]
  | some b =>
    simp only [Option.map_some, reads_max h, reads_max_succ h, reads_real h, reads_real_succ h,
      reads_nil]
    constructor
    · rintro ⟨s, t, a, _, hx, hy, rfl, hs, ht, ha, hz, hS, rfl⟩
      refine ⟨t, s, a, [], hy, ?_, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      all_goals
        obtain ⟨n, u⟩ := x
        obtain ⟨m, v⟩ := y
        cases b <;> cases u <;> cases v <;> simp_all [below, above]
    · rintro ⟨t, s, a, _, hy, hz, rfl, ht, hs, ha, hx, hS, rfl⟩
      refine ⟨s, t, a, [], ?_, hy, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      all_goals
        obtain ⟨n, u⟩ := x
        obtain ⟨m, v⟩ := y
        obtain ⟨k, w⟩ := z
        cases b <;> cases u <;> cases v <;> cases w <;> simp_all [below, above]

/-- A crossing is turned as it passes a minimum. -/
theorem reads_turn_min (h : A.length = p) (o : Option Bool) :
    Reads g [min p, cross (p + 1) o] (A ++ z :: B) S cs ↔
      Reads g [min (p + 1), cross p (o.map not)] (A ++ z :: B) S cs := by
  cases o with
  | none =>
    simp only [Option.map_none, reads_min h, reads_min_succ h, reads_virtual h,
      reads_virtual_succ h, reads_nil]
  | some b =>
    simp only [Option.map_some, reads_min h, reads_min_succ h, reads_real h, reads_real_succ h,
      reads_nil]
    constructor
    · rintro ⟨⟨n, u⟩, s, t, a, _, hx, hz, rfl, hs, ht, ha, rfl, rfl⟩
      refine ⟨below s u, t, s, a, [], hz, rfl, rfl, ?_, ?_, ?_, ?_, rfl⟩
      all_goals
        obtain ⟨k, w⟩ := z
        cases b <;> cases u <;> cases w <;> simp_all [below, above]
    · rintro ⟨⟨n, u⟩, t, s, a, _, hz, hx, rfl, ht, hs, ha, rfl, rfl⟩
      refine ⟨above s u, s, t, a, [], ?_, hz, rfl, ?_, ?_, ?_, ?_, rfl⟩
      all_goals
        obtain ⟨k, w⟩ := z
        cases b <;> cases u <;> cases w <;> simp_all [below, above]

/-- A virtual curl is removed at a maximum. -/
theorem reads_curl_max (h : A.length = p) :
    Reads g [cross p none, max p] (A ++ x :: y :: B) S cs ↔
      Reads g [max p] (A ++ x :: y :: B) S cs := by
  simp only [reads_max h, reads_virtual h, reads_nil]
  refine and_congr_left' ?_
  obtain ⟨n, u⟩ := x
  obtain ⟨m, v⟩ := y
  cases u <;> cases v <;> simp [eq_comm]

/-- A virtual curl is removed at a minimum. -/
theorem reads_curl_min (h : A.length = p) :
    Reads g [min p, cross p none] (A ++ B) S cs ↔ Reads g [min p] (A ++ B) S cs := by
  simp only [reads_min h, reads_virtual h, reads_nil]
  exact ⟨fun ⟨x, h⟩ => ⟨(x.1, !x.2), by simpa using h⟩,
    fun ⟨x, h⟩ => ⟨(x.1, !x.2), by simpa using h⟩⟩

/-- Two strands that cross virtually twice are separated. -/
theorem reads_cancel (h : A.length = p) :
    Reads g [cross p none, cross p none] (A ++ x :: y :: B) S cs ↔
      Reads g [] (A ++ x :: y :: B) S cs := by
  simp only [reads_virtual h, reads_nil]

/-- A strand with virtual crossings passes a crossing. -/
theorem reads_pass (h : A.length = p) (o : Option Bool) :
    Reads g [cross p o, cross (p + 1) none, cross p none] (A ++ x :: y :: z :: B) S cs ↔
      Reads g [cross (p + 1) none, cross p none, cross (p + 1) o] (A ++ x :: y :: z :: B) S cs := by
  cases o with
  | none => simp only [reads_virtual h, reads_virtual_succ h, reads_nil]
  | some b =>
    simp only [reads_virtual h, reads_virtual_succ h, reads_real h, reads_real_succ h, reads_nil]

/-- The two sides of a planar isotopy or a virtual move are read as the same passages. -/
theorem exists_reads_of_move (h : (IsotopyMove l l' ∨ VirtualMove l l') ∨
      IsotopyMove l' l ∨ VirtualMove l' l)
    (hf : Fits R.length l b) (hf' : Fits R.length l' c) (hr : Reads g l R S cs) :
    ∃ cs', cs'.Perm cs ∧ Reads g l' R S cs' := by
  have iso : ∀ {l l' b}, (IsotopyMove l l' ∨ VirtualMove l l') → Fits R.length l b →
      (∀ cs, Reads g l R S cs ↔ Reads g l' R S cs) ∨ ∃ s h d,
        l = [s, setPos (s.pos + s.out + d) h] ∧ l' = [setPos (s.pos + s.inp + d) h, s] := by
    clear h hf hf' hr
    intro l l' b h hf
    rcases h with h | h
    · cases h with
      | exchange s h d => exact .inr ⟨s, h, d, rfl, rfl⟩
      | straighten_left p =>
        obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_straighten_left hA
      | straighten_right p =>
        obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_straighten_right hA
      | turn_max p o =>
        obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_turn_max hA o
      | turn_min p o =>
        obtain ⟨A, x, B, hA, rfl⟩ := exists_row_one (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_turn_min hA o
    · cases h with
      | curl_max p =>
        obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_curl_max hA
      | curl_min p =>
        obtain ⟨A, B, hA, rfl⟩ := exists_row (n := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_curl_min hA
      | cancel p =>
        obtain ⟨A, x, y, B, hA, rfl⟩ := exists_row_two (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_cancel hA
      | pass p o =>
        obtain ⟨A, x, y, z, B, hA, rfl⟩ := exists_row_three (p := p) (R := R)
          (by simp only [Fits, pos, inp, out] at hf; omega)
        exact .inl fun cs => reads_pass hA o
  rcases h with h | h
  · obtain h | ⟨s, h, d, rfl, rfl⟩ := iso h hf
    · exact ⟨cs, .refl _, (h cs).1 hr⟩
    · exact exists_reads_exchange hr
  · obtain h | ⟨s, h, d, rfl, rfl⟩ := iso h hf'
    · exact ⟨cs, .refl _, (h cs).2 hr⟩
    · exact exists_reads_exchange' hr

/-- **Planar isotopies and virtual moves.**  They do not change what is read along the arc. -/
theorem exists_reads_congr (h : (IsotopyMove l l' ∨ VirtualMove l l') ∨
      IsotopyMove l' l ∨ VirtualMove l' l)
    (hf : Fits R.length (u ++ l' ++ v) b) (hr : Reads g (u ++ l ++ v) R S cs) :
    ∃ cs', cs'.Perm cs ∧ Reads g (u ++ l' ++ v) R S cs' := by
  simp only [reads_append] at hr ⊢
  obtain ⟨S₂, _, c₃, rfl, ⟨S₁, c₁, c₂, rfl, h1, h2⟩, h3⟩ := hr
  obtain ⟨n, hf, -⟩ := hf.of_append
  obtain ⟨m, hm, hf⟩ := hf.of_append
  obtain rfl := hm.eq h1.fits
  obtain ⟨c, hc, h4⟩ := exists_reads_of_move h h2.fits hf h2
  exact ⟨_, ((hc.append_left c₁).append_right c₃), S₂, _, c₃, rfl, ⟨S₁, c₁, c, rfl, h1, h4⟩, h3⟩

end WKnot.PlanarSlice
