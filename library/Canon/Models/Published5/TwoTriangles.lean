/-
A numbering of the points of two parallel triangles, with its pairings and orbits.
-/
import Canon.Models.Published5.PointNumbering

/-!
# Two parallel triangles in a free tetrahedron

The smallest example in which the order of the points matters: two parallel triangles at one corner
of a tetrahedron meet the three edges there in two points each.  Their six points are numbered, the
pairings are computed, and the orbits turn out to be the two triangles.

## Main definitions and results

* `Published5.twoTriangles`, `Published5.twoNumbering`: the coordinates and the numbering.
* `Published5.mem_pairings_twoNumbering`, `Published5.sameOrbit_twoNumbering`: pairings and orbits.
-/

namespace Published5

open NormalSurfaces

/-- Tetrahedra with no faces glued. -/
def free (n : ℕ) : PartialGluing n := by
  apply @PartialGluing.mk n (by intros; exact none) <;> simp

/-- Two parallel triangles at the corner `0` of a tetrahedron. -/
def twoTriangles : Fin 1 × Fin 7 → ℕ := fun p => if p.2 = 0 then 2 else 0

/-- The three edges at the corner `0` have two points each. -/
theorem edgePoints_twoTriangles (t : Fin 1) (i j : Fin 4) :
    edgePoints twoTriangles t i j = if (i = 0 ↔ j = 0) then 0 else 2 := by
  revert t i j; decide

/-- The numbers of the points of two parallel triangles. -/
def twoNumber (i j : Fin 4) (m : ℕ) : ℕ :=
  if (i = 0 ↔ j = 0) ∨ 2 ≤ m then 0 else if i = 0 then 2 * j.val - 1 + m else 2 * i.val - m

/-- The numbers along an edge from the corner `0`. -/
theorem twoNumber_left {j : Fin 4} (hj : j ≠ 0) {m : ℕ} (hm : m < 2) :
    twoNumber 0 j m = 2 * j.val - 1 + m := by
  rw [twoNumber, if_neg (by simp [hj, hm]), if_pos rfl]

/-- The numbers along an edge to the corner `0`. -/
theorem twoNumber_right {i : Fin 4} (hi : i ≠ 0) {m : ℕ} (hm : m < 2) :
    twoNumber i 0 m = 2 * i.val - m := by
  rw [twoNumber, if_neg (by simp [hi, hm]), if_neg hi]

/-- Two cases for a point of the triangles. -/
theorem cases_twoNumber {i j : Fin 4} {m : ℕ} (h : twoNumber i j m ≠ 0) :
    m < 2 ∧ (i = 0 ∧ j ≠ 0 ∨ i ≠ 0 ∧ j = 0) := by
  have h1 : ¬ ((i = 0 ↔ j = 0) ∨ 2 ≤ m) := fun e => h (if_pos e)
  rw [not_or, not_le] at h1
  exact ⟨h1.2, by tauto⟩

/-- A nonzero corner has a positive label. -/
theorem val_pos {i : Fin 4} (hi : i ≠ 0) : 0 < i.val := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)

/-- Every point of the triangles lies on an edge from the corner `0`. -/
theorem exists_normal_form (t : Fin 1) {i j : Fin 4} {m : ℕ} (h : twoNumber i j m ≠ 0) :
    ∃ k : Fin 4, k ≠ 0 ∧ ∃ m' < 2, SamePoint (free 1) twoTriangles (t, i, j, m) (0, 0, k, m') ∧
      twoNumber i j m = 2 * k.val - 1 + m' := by
  obtain rfl := Subsingleton.elim t 0
  obtain ⟨hm, ⟨rfl, hj⟩ | ⟨hi, rfl⟩⟩ := cases_twoNumber h
  · exact ⟨j, hj, m, hm, .refl _, twoNumber_left hj hm⟩
  · refine ⟨i, hi, 1 - m, by omega, .rel _ _ (Or.inl ⟨1 - m, ?_, rfl⟩), ?_⟩
    · rw [edgePoints_twoTriangles, if_neg (by simp [hi])]
      omega
    · have := val_pos hi
      rw [twoNumber_right hi hm]
      omega

/-- The numbering. -/
def twoNumbering : PointNumbering (free 1) twoTriangles where
  N := 6
  num _ := twoNumber
  num_eq_zero_iff t i j m := by
    rw [edgePoints_twoTriangles]
    constructor
    · intro h
      by_contra hlt
      split_ifs at hlt with hij
      · omega
      · have hm : m < 2 := by omega
        by_cases hi : i = 0
        · subst hi
          have hj : j ≠ 0 := by tauto
          have := val_pos hj
          rw [twoNumber_left hj hm] at h
          omega
        · have hj : j = 0 := by tauto
          subst hj
          have := val_pos hi
          rw [twoNumber_right hi hm] at h
          omega
    · intro h
      refine if_pos ?_
      split_ifs at h with hij
      · exact Or.inl hij
      · exact Or.inr h
  num_eq_num_iff t i j m u k l m' h0 := by
    constructor
    · intro h
      obtain ⟨a, ha, b, hb, hs, he⟩ := exists_normal_form t h0
      obtain ⟨a', ha', b', hb', hs', he'⟩ := exists_normal_form u (h ▸ h0)
      rw [he, he'] at h
      have h2 := val_pos ha
      have h2' := val_pos ha'
      have h3 : a = a' := Fin.ext (by omega)
      have h4 : b = b' := by subst h3; omega
      subst h3 h4
      exact .trans _ _ _ hs (.symm _ _ hs')
    · intro h
      have key : ∀ p q, SamePoint (free 1) twoTriangles p q →
          twoNumber p.2.1 p.2.2.1 p.2.2.2 = twoNumber q.2.1 q.2.2.1 q.2.2.2 := by
        intro p q h
        induction h with
        | refl p => rfl
        | symm p q _ ih => exact ih.symm
        | trans p q r _ _ ih ih' => exact ih.trans ih'
        | rel p q h =>
          obtain ⟨t, i, j, m⟩ := p
          rcases h with ⟨m', hm, rfl⟩ | ⟨a, u, σ, h, -⟩
          · rw [edgePoints_twoTriangles] at hm
            split_ifs at hm with h
            by_cases hi : i = 0
            · subst hi
              have hj : j ≠ 0 := by tauto
              have := val_pos hj
              simp only
              rw [twoNumber_left hj (by omega), twoNumber_right hj (by omega)]
              omega
            · have hj : j = 0 := by tauto
              subst hj
              have := val_pos hi
              simp only
              rw [twoNumber_left hi (by omega), twoNumber_right hi (by omega)]
              omega
          · simp [free] at h
      exact key _ _ h
  num_succ t i j := by
    rw [edgePoints_twoTriangles]
    by_cases hi : i = 0
    · left
      intro m hm
      split_ifs at hm with h
      · omega
      · subst hi
        have hj : j ≠ 0 := by tauto
        rw [twoNumber_left hj (by omega), twoNumber_left hj (by omega)]
        omega
    · right
      intro m hm
      split_ifs at hm with h
      · omega
      · have hj : j = 0 := by tauto
        subst hj
        have := val_pos hi
        rw [twoNumber_right hi (by omega), twoNumber_right hi (by omega)]
        omega
  exists_num_eq_iff p hp := by
    constructor
    · rintro ⟨t, i, j, m, rfl⟩
      obtain ⟨a, ha, b, hb, hs, he⟩ := exists_normal_form t hp
      rw [he]
      omega
    · intro h
      have h0 : (⟨(p + 1) / 2, by omega⟩ : Fin 4) ≠ 0 := fun e => by
        have := congrArg Fin.val e
        simp at this
        omega
      refine ⟨0, 0, ⟨(p + 1) / 2, by omega⟩, (p + 1) % 2, ?_⟩
      rw [twoNumber_left h0 (by omega)]
      simp only
      omega

/-- The arcs of the two triangles cut off the corner `0`. -/
theorem arcsAt_twoTriangles (t : Fin 1) {a b : Fin 4} (h : a ≠ b) :
    arcsAt twoTriangles t a b = if b = 0 then 2 else 0 := by
  revert t a b; decide

/-- Pairings with the same values are equal. -/
theorem eq_of_sends {g g' : IntervalPairing} (h : ∀ x y, g.Sends x y ↔ g'.Sends x y) : g = g' := by
  have hends : ∀ g : IntervalPairing, g.Sends g.a g.c ∧ g.Sends g.b g.d := by
    rintro ⟨a, b, c, d, h, h'⟩
    constructor <;> simp only [IntervalPairing.Sends] <;> split_ifs <;> omega
  have h1 := (h g.a g.c).1 (hends g).1
  have h2 := (h g.b g.d).1 (hends g).2
  have h3 := (h g'.a g'.c).2 (hends g').1
  have h4 := (h g'.b g'.d).2 (hends g').2
  obtain ⟨a, b, c, d, h5, h6⟩ := g
  obtain ⟨a', b', c', d', h5', h6'⟩ := g'
  simp only [IntervalPairing.Sends] at h1 h2 h3 h4
  ext <;> simp only <;> split_ifs at h1 h2 h3 h4 <;> omega

/-- The pairings of two parallel triangles: between any two of the three edges at the corner, the
nearer point goes to the nearer and the farther to the farther. -/
theorem mem_pairings_twoNumbering (g : IntervalPairing) : g ∈ twoNumbering.pairings ↔
    ∃ c d : Fin 4, c ≠ 0 ∧ d ≠ 0 ∧ c ≠ d ∧
      g.a = 2 * c.val - 1 ∧ g.b = 2 * c.val ∧ g.c = 2 * d.val - 1 ∧ g.d = 2 * d.val := by
  have key : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → ∀ g : IntervalPairing,
      ((∀ p q, g.Sends p q ↔ ∃ m < 2, twoNumber 0 c m = p ∧ twoNumber 0 d m = q) ↔
        g.a = 2 * c.val - 1 ∧ g.b = 2 * c.val ∧ g.c = 2 * d.val - 1 ∧ g.d = 2 * d.val) := by
    intro c d hc hd g
    have hc' := val_pos hc
    have hd' := val_pos hd
    let g' : IntervalPairing := ⟨2 * c.val - 1, 2 * c.val, 2 * d.val - 1, 2 * d.val, by omega,
      Or.inl (by omega)⟩
    have hg' : ∀ p q, g'.Sends p q ↔ ∃ m < 2, twoNumber 0 c m = p ∧ twoNumber 0 d m = q := by
      intro p q
      simp only [IntervalPairing.Sends, g']
      rw [if_pos (by omega)]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨p + 1 - 2 * c.val, by omega, ?_, ?_⟩
        · rw [twoNumber_left hc (by omega)]; omega
        · rw [twoNumber_left hd (by omega)]; omega
      · rintro ⟨m, hm, rfl, rfl⟩
        rw [twoNumber_left hc hm, twoNumber_left hd hm]
        omega
    constructor
    · intro h
      have : g = g' := eq_of_sends fun p q => (h p q).trans (hg' p q).symm
      subst this
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rintro ⟨h1, h2, h3, h4⟩
      have : g = g' := IntervalPairing.ext h1 h2 h3 h4
      subst this
      exact hg'
  constructor
  · rintro ⟨t, a, b, c, d, hn, hw, h⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at hn
    rw [arcsAt_twoTriangles t (by tauto)] at hw h
    split_ifs at hw h with hb
    · subst hb
      exact ⟨c, d, by tauto, by tauto, by tauto, (key c d (by tauto) (by tauto) g).1 h⟩
    · omega
  · rintro ⟨c, d, hc, hd, hcd, h⟩
    have h4 : ∀ c d : Fin 4, c ≠ 0 → d ≠ 0 → c ≠ d → ∃ a, [a, 0, c, d].Nodup := by decide
    obtain ⟨a, ha⟩ := h4 c d hc hd hcd
    have ha0 : a ≠ 0 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil] at ha
      tauto
    refine ⟨0, a, 0, c, d, ha, ?_, ?_⟩
    · rw [arcsAt_twoTriangles 0 ha0]; simp
    · rw [arcsAt_twoTriangles 0 ha0]
      exact (key c d hc hd g).2 h

/-- The odd numbers are in one orbit and the even ones in another: the nearer triangle and the
farther one. -/
theorem sameOrbit_twoNumbering {p q : ℕ} (hp : p ∈ Set.Icc 1 6) (hq : q ∈ Set.Icc 1 6) :
    SameOrbit twoNumbering.pairings p q ↔ p ≡ q [MOD 2] := by
  rw [Set.mem_Icc] at hp hq
  constructor
  · intro h
    clear hp hq
    induction h with
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
    | rel p q h =>
      obtain ⟨g, hg, h1, h2, h3⟩ := h
      obtain ⟨c, d, hc, hd, hcd, h4, h5, h6, h7⟩ := (mem_pairings_twoNumbering g).1 hg
      have := val_pos hc
      have := val_pos hd
      rw [if_pos (by omega)] at h3
      unfold Nat.ModEq
      omega
  · intro h
    by_cases hpq : p = q
    · rw [hpq]; exact .refl _
    unfold Nat.ModEq at h
    have hc : (⟨(p + 1) / 2, by omega⟩ : Fin 4) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have hd : (⟨(q + 1) / 2, by omega⟩ : Fin 4) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have hcd : (⟨(p + 1) / 2, by omega⟩ : Fin 4) ≠ ⟨(q + 1) / 2, by omega⟩ := fun e => by
      have := congrArg Fin.val e
      simp only at this
      omega
    refine .rel _ _ ⟨⟨2 * ((p + 1) / 2) - 1, 2 * ((p + 1) / 2), 2 * ((q + 1) / 2) - 1,
      2 * ((q + 1) / 2), by omega, Or.inl (by omega)⟩, (mem_pairings_twoNumbering _).2
        ⟨_, _, hc, hd, hcd, rfl, rfl, rfl, rfl⟩, ?_⟩
    simp only [IntervalPairing.Sends]
    rw [if_pos (by omega)]
    omega

end Published5
