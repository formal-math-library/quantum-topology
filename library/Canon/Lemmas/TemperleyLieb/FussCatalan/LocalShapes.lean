/-
Local shapes of two-coloured Fuss–Catalan diagrams along an edge, and diagrams on one block less.
-/
import Canon.Lemmas.TemperleyLieb.FussCatalan.BoundaryWord
import Canon.TemperleyLieb.FussCatalan.Trace
import Canon.Lemmas.TemperleyLieb.Rank

/-!
# The top edge of a two-coloured Fuss–Catalan diagram

A diagram with a top arc between places that are not neighbours has on its top edge two nested
arcs at a boundary of two blocks, or single arcs at two neighbouring boundaries. If neither
happens on either edge, the last place of the top is joined to the last place of the bottom and
the place before it is either joined below as well or capped on both edges.

## Main results

* `TemperleyLiebB.FussCatalan.exists_nest_or_adjacent_or_simple`: the alternatives on an edge.
* `TemperleyLiebB.FussCatalan.last_block_of_simple`: the last block when both edges are simple.
* `TemperleyLiebB.FussCatalan.exists_restrict`: the diagram on a set of points closed under the
  pairing.
-/

namespace TemperleyLiebB.FussCatalan

open Sum NoncrossingMatching

variable {n : ℕ}

/-- The top places `p` and `q` of a diagram are joined. -/
def HasTopArc {l m : ℕ} (D : Diagram l m) (p q : ℕ) : Prop :=
  ∃ (hp : p < m) (hq : q < m), D.1 (inr ⟨p, hp⟩) = inr ⟨q, hq⟩

/-- The `r` nested arcs at the boundary of the blocks `j - 1`, `j` of the top edge. -/
def HasTopArcs {l m : ℕ} (D : Diagram l m) (j r : ℕ) : Prop :=
  ∀ s < r, HasTopArc D (j * 2 - 1 - s) (j * 2 + s)

/-- An edge is simple: its arcs join neighbours and no two of them are at neighbouring
boundaries of blocks. -/
def IsSimpleTop {l m : ℕ} (D : Diagram l m) : Prop :=
  (∀ p q, HasTopArc D p q → p < q → q = p + 1) ∧
    ∀ p, HasTopArc D p (p + 1) → ¬ HasTopArc D (p + 2) (p + 3)

/-- An arc read from its other end. -/
theorem HasTopArc.symm {l m : ℕ} {D : Diagram l m} {p q : ℕ} (h : HasTopArc D p q) :
    HasTopArc D q p := by
  obtain ⟨hp, hq, h⟩ := h
  exact ⟨hq, hp, by rw [← h, D.2.1]⟩

/-- Neighbouring places of one colour are the two sides of a boundary of blocks. -/
theorem odd_of_colour_two_eq {t : ℕ} (h : colour 2 t = colour 2 (t + 1)) : t % 2 = 1 := by
  rw [colour_two_eq_iff] at h
  simp only [abbaColour, decide_eq_decide] at h
  omega

/-- A top arc joins places of one colour. -/
theorem HasTopArc.colour_eq {l m : ℕ} {D : Diagram l m} (hD : D.IsColoured (colour 2)) {p q : ℕ}
    (h : HasTopArc D p q) : colour 2 p = colour 2 q := by
  obtain ⟨hp, hq, h⟩ := h
  have h1 := hD (inr ⟨p, hp⟩)
  rw [h] at h1
  exact h1.symm

/-- A top arc between neighbours is at the boundary of two blocks. -/
theorem HasTopArc.odd {l m : ℕ} {D : Diagram l m} (hD : D.IsColoured (colour 2)) {p : ℕ}
    (h : HasTopArc D p (p + 1)) : p % 2 = 1 :=
  odd_of_colour_two_eq (h.colour_eq hD)

/-- The points below a top arc are joined among themselves. -/
theorem HasTopArc.between {l m : ℕ} {D : Diagram l m} {p q x : ℕ} (h : HasTopArc D p q)
    (hpx : p < x) (hxq : x < q) : ∃ y, HasTopArc D x y ∧ p < y ∧ y < q := by
  obtain ⟨hp, hq, h⟩ := h
  have hx : x < m := hxq.trans hq
  have hqp : D.1 (inr ⟨q, hq⟩) = inr ⟨p, hp⟩ := by rw [← h, D.2.1]
  have hwx : D.1 (D.1 (inr ⟨x, hx⟩)) = inr ⟨x, hx⟩ := D.2.1 _
  have hnp : D.1 (inr ⟨x, hx⟩) ≠ inr ⟨p, hp⟩ := fun e => by
    rw [e, h] at hwx
    simp only [inr.injEq, Fin.mk.injEq] at hwx
    omega
  have hnq : D.1 (inr ⟨x, hx⟩) ≠ inr ⟨q, hq⟩ := fun e => by
    rw [e, hqp] at hwx
    simp only [inr.injEq, Fin.mk.injEq] at hwx
    omega
  have hb : boundaryPos (inr ⟨q, hq⟩ : Fin l ⊕ Fin m) < boundaryPos (D.1 (inr ⟨x, hx⟩)) ∧
      boundaryPos (D.1 (inr ⟨x, hx⟩)) < boundaryPos (inr ⟨p, hp⟩ : Fin l ⊕ Fin m) := by
    have n1 : boundaryPos (D.1 (inr ⟨x, hx⟩)) ≠ boundaryPos (inr ⟨p, hp⟩ : Fin l ⊕ Fin m) :=
      fun e => hnp (boundaryPos_injective e)
    have n2 : boundaryPos (D.1 (inr ⟨x, hx⟩)) ≠ boundaryPos (inr ⟨q, hq⟩ : Fin l ⊕ Fin m) :=
      fun e => hnq (boundaryPos_injective e)
    have o1 : boundaryPos (inr ⟨q, hq⟩ : Fin l ⊕ Fin m) <
        boundaryPos (inr ⟨x, hx⟩ : Fin l ⊕ Fin m) := by simp only [boundaryPos]; omega
    have o2 : boundaryPos (inr ⟨x, hx⟩ : Fin l ⊕ Fin m) <
        boundaryPos (inr ⟨p, hp⟩ : Fin l ⊕ Fin m) := by simp only [boundaryPos]; omega
    constructor
    · by_contra hlt
      refine D.2.2.2 (D.1 (inr ⟨x, hx⟩)) (inr ⟨q, hq⟩) (by omega) ?_ ?_ <;>
        simp only [hwx, hqp] <;> omega
    · by_contra hlt
      refine D.2.2.2 (inr ⟨q, hq⟩) (inr ⟨x, hx⟩) o1 ?_ ?_ <;> simp only [hqp] <;> omega
  rcases hy : D.1 (inr ⟨x, hx⟩) with y | y <;> rw [hy] at hb <;> simp only [boundaryPos] at hb
  · omega
  · exact ⟨y, ⟨hx, y.2, hy⟩, by omega, by omega⟩

/-- **The alternatives on an edge.** -/
theorem exists_nest_or_adjacent_or_simple (D : ColouredDiagram (colour 2) (n * 2) (n * 2)) :
    (∃ j, 1 ≤ j ∧ j < n ∧ HasTopArcs D.1 j 2) ∨
    (∃ j, 1 ≤ j ∧ j + 1 < n ∧ HasTopArcs D.1 j 1 ∧ HasTopArcs D.1 (j + 1) 1) ∨
    IsSimpleTop D.1 := by
  classical
  -- arcs at neighbouring boundaries
  have hadj : ∀ p, HasTopArc D.1 p (p + 1) → HasTopArc D.1 (p + 2) (p + 3) →
      ∃ j, 1 ≤ j ∧ j + 1 < n ∧ HasTopArcs D.1 j 1 ∧ HasTopArcs D.1 (j + 1) 1 := fun p h h' => by
    have hodd := h.odd D.2
    have hq := h'.2.1
    refine ⟨(p + 1) / 2, by omega, by omega, fun s hs => ?_, fun s hs => ?_⟩ <;>
      obtain rfl : s = 0 := by omega
    · rwa [show (p + 1) / 2 * 2 - 1 - 0 = p by omega, show (p + 1) / 2 * 2 + 0 = p + 1 by omega]
    · rw [show ((p + 1) / 2 + 1) * 2 - 1 - 0 = p + 2 by omega,
        show ((p + 1) / 2 + 1) * 2 + 0 = p + 3 by omega]
      exact h'
  by_cases hlong : ∃ L p, HasTopArc D.1 p (p + L) ∧ 1 < L
  · obtain ⟨p, hpq, hL⟩ := Nat.find_spec hlong
    set L := Nat.find hlong with hLdef
    have hshort : ∀ x y, HasTopArc D.1 x y → x < y → y - x < L → y = x + 1 := by
      intro x y hxy hlt hlen
      by_contra hne
      refine Nat.find_min hlong (hLdef ▸ hlen) ⟨x, ?_, by omega⟩
      rwa [show x + (y - x) = y by omega]
    obtain ⟨y, hy, hy1, hy2⟩ := hpq.between (x := p + 1) (by omega) (by omega)
    have hy' : y = p + 2 := by
      have hne : y ≠ p + 1 := by
        rintro rfl
        obtain ⟨h1, h2, h3⟩ := hy
        exact D.1.2.2.1 _ h3
      exact hshort _ _ hy (by omega) (by omega)
    subst hy'
    have hodd : (p + 1) % 2 = 1 := hy.odd D.2
    have hq : p + L < n * 2 := hpq.2.1
    rcases Nat.lt_or_ge L 4 with hL4 | hL4
    · have hL3 : L = 3 := by omega
      rw [hL3] at hpq
      refine Or.inl ⟨(p + 2) / 2, by omega, by omega, fun s hs => ?_⟩
      rcases Nat.lt_or_ge s 1 with hs0 | hs0
      · obtain rfl : s = 0 := by omega
        rwa [show (p + 2) / 2 * 2 - 1 - 0 = p + 1 by omega,
          show (p + 2) / 2 * 2 + 0 = p + 2 by omega]
      · obtain rfl : s = 1 := by omega
        rwa [show (p + 2) / 2 * 2 - 1 - 1 = p by omega,
          show (p + 2) / 2 * 2 + 1 = p + 3 by omega]
    · obtain ⟨z, hz, hz1, hz2⟩ := hpq.between (x := p + 3) (by omega) (by omega)
      have hz' : z = p + 4 := by
        rcases Nat.lt_trichotomy z (p + 3) with hlt | heq | hgt
        · have := hshort _ _ hz.symm hlt (by omega)
          exfalso
          obtain ⟨a1, a2, a3⟩ := hy
          obtain ⟨b1, b2, b3⟩ := hz.symm
          have hzp : (⟨z, b1⟩ : Fin (n * 2)) = ⟨p + 2, a2⟩ := Fin.ext (by simp only; omega)
          have hinv : D.1.1 (inr ⟨p + 2, a2⟩) = inr ⟨p + 1, a1⟩ := by rw [← a3, D.1.2.1]
          rw [hzp, hinv] at b3
          simp at b3
        · subst heq
          obtain ⟨b1, b2, b3⟩ := hz
          exact absurd b3 (D.1.2.2.1 _)
        · exact hshort _ _ hz hgt (by omega)
      subst hz'
      exact Or.inr (Or.inl (hadj (p + 1) hy hz))
  · by_cases hnb : ∃ p, HasTopArc D.1 p (p + 1) ∧ HasTopArc D.1 (p + 2) (p + 3)
    · obtain ⟨p, h, h'⟩ := hnb
      exact Or.inr (Or.inl (hadj p h h'))
    · refine Or.inr (Or.inr ⟨fun p q hpq hlt => ?_, fun p h h' => hnb ⟨p, h, h'⟩⟩)
      by_contra hne
      exact hlong ⟨q - p, p, by rwa [show p + (q - p) = q by omega], by omega⟩

/-- A top point of a simple edge whose neighbours are not capped with it is joined below. -/
theorem exists_inl_of_isSimpleTop {l m : ℕ} {D : Diagram l m} (hD : IsSimpleTop D) {x : ℕ}
    (hx : x < m) (hnext : ¬ HasTopArc D x (x + 1))
    (hprev : ∀ p, p + 1 = x → ¬ HasTopArc D p x) : ∃ y, D.1 (inr ⟨x, hx⟩) = inl y := by
  rcases hy : D.1 (inr ⟨x, hx⟩) with y | y
  · exact ⟨y, rfl⟩
  · exfalso
    have h : HasTopArc D x y := ⟨hx, y.2, hy⟩
    rcases Nat.lt_trichotomy x y with hlt | heq | hgt
    · exact hnext (hD.1 x y h hlt ▸ h)
    · refine D.2.2.1 (inr ⟨x, hx⟩) (hy.trans ?_)
      exact congrArg inr (Fin.ext heq.symm)
    · exact hprev y (hD.1 y x h.symm hgt).symm h.symm

/-- A top arc of the reflection is a bottom arc. -/
theorem exists_inl_inl_of_flip {m : ℕ} {D : Diagram m m} {p q : ℕ} (h : HasTopArc D.flip p q) :
    ∃ (hp : p < m) (hq : q < m), D.1 (inl ⟨p, hp⟩) = inl ⟨q, hq⟩ := by
  obtain ⟨hp, hq, h⟩ := h
  change Sum.swap (D.1 (Sum.swap (inr ⟨p, hp⟩))) = inr ⟨q, hq⟩ at h
  refine ⟨hp, hq, ?_⟩
  rw [← Sum.swap_swap (D.1 (inl ⟨p, hp⟩))]
  exact congrArg Sum.swap h

/-- **The last block of a diagram with simple edges.** -/
theorem last_block_of_simple {m : ℕ}
    (D : ColouredDiagram (colour 2) ((m + 1) * 2) ((m + 1) * 2))
    (hT : IsSimpleTop D.1) (hB : IsSimpleTop D.1.flip) :
    D.1.1 (inr ⟨m * 2 + 1, by omega⟩) = inl ⟨m * 2 + 1, by omega⟩ ∧
      (D.1.1 (inr ⟨m * 2, by omega⟩) = inl ⟨m * 2, by omega⟩ ∨
        ∃ hm : 1 ≤ m, D.1.1 (inr ⟨m * 2 - 1, by omega⟩) = inr ⟨m * 2, by omega⟩ ∧
          D.1.1 (inl ⟨m * 2 - 1, by omega⟩) = inl ⟨m * 2, by omega⟩) := by
  have hflipcol : D.1.flip.IsColoured (colour 2) := Diagram.IsColoured.flip D.2
  -- a point joined below is a point joined above
  have hdown : ∀ {x : ℕ} (hx : x < (m + 1) * 2),
      (∃ y, D.1.flip.1 (inr ⟨x, hx⟩) = inl y) → ∃ y, D.1.1 (inl ⟨x, hx⟩) = inr y := by
    rintro x hx ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change Sum.swap (D.1.1 (inl ⟨x, hx⟩)) = inl y at hy
    rw [← Sum.swap_swap (D.1.1 (inl ⟨x, hx⟩)), hy]
    rfl
  -- arcs cross the middle in order
  have horder : ∀ {x y a b : Fin ((m + 1) * 2)}, D.1.1 (inr x) = inl a →
      D.1.1 (inl y) = inr b → a < y → b < x → False := by
    intro x y a b hxa hyb hay hbx
    have ha : D.1.1 (inl a) = inr x := by rw [← hxa, D.1.2.1]
    simp only [Fin.lt_def] at hay hbx
    refine D.1.2.2.2 (inl a) (inl y) ?_ ?_ ?_ <;> simp only [ha, hyb, boundaryPos] <;> omega
  have hL : (m * 2 + 1) < (m + 1) * 2 := by omega
  have hlastT : ∀ {E : Diagram ((m + 1) * 2) ((m + 1) * 2)}, E.IsColoured (colour 2) →
      IsSimpleTop E → ∃ y, E.1 (inr ⟨m * 2 + 1, hL⟩) = inl y := fun hE hS =>
    exists_inl_of_isSimpleTop hS hL (fun h => by have := h.2.1; omega)
      fun p hp h => by
        obtain rfl : p = m * 2 := by omega
        have := h.odd hE
        omega
  obtain ⟨a, ha⟩ := hlastT D.2 hT
  obtain ⟨b, hb⟩ := hdown hL (hlastT hflipcol hB)
  have hlast : D.1.1 (inr ⟨m * 2 + 1, hL⟩) = inl ⟨m * 2 + 1, hL⟩ := by
    rw [ha]
    by_contra hne
    have ha' : (a : ℕ) ≠ m * 2 + 1 := fun e => hne (congrArg inl (Fin.ext e))
    have hb' : (b : ℕ) ≠ m * 2 + 1 := fun e => by
      have e' : (b : Fin ((m + 1) * 2)) = ⟨m * 2 + 1, hL⟩ := Fin.ext e
      have h := D.1.2.1 (inl ⟨m * 2 + 1, hL⟩)
      rw [hb, e', ha] at h
      exact hne (congrArg _ (inl_injective h))
    refine horder ha hb ?_ ?_ <;> simp only [Fin.lt_def] <;> omega
  refine ⟨hlast, ?_⟩
  have hS : m * 2 < (m + 1) * 2 := by omega
  have hlast' : D.1.1 (inl ⟨m * 2 + 1, hL⟩) = inr ⟨m * 2 + 1, hL⟩ := by
    conv_lhs => rw [← hlast, D.1.2.1]
  have hnext : ∀ {E : Diagram ((m + 1) * 2) ((m + 1) * 2)}, E.IsColoured (colour 2) →
      ¬ HasTopArc E (m * 2) (m * 2 + 1) := fun hE h => by have := h.odd hE; omega
  by_cases hc : HasTopArc D.1 (m * 2 - 1) (m * 2) ∧ 1 ≤ m
  · obtain ⟨hcT, hm⟩ := hc
    by_cases hc' : HasTopArc D.1.flip (m * 2 - 1) (m * 2)
    · obtain ⟨a1, a2, a3⟩ := hcT
      obtain ⟨b1, b2, b3⟩ := exists_inl_inl_of_flip hc'
      exact Or.inr ⟨hm, a3, b3⟩
    · exfalso
      obtain ⟨b, hb⟩ := hdown hS (exists_inl_of_isSimpleTop hB hS (hnext hflipcol)
        fun p hp h => hc' ((show p = m * 2 - 1 by omega) ▸ h))
      obtain ⟨a1, a2, a3⟩ := hcT
      have a4 : D.1.1 (inr ⟨m * 2, a2⟩) = inr ⟨m * 2 - 1, a1⟩ := by rw [← a3, D.1.2.1]
      have hbv : (b : ℕ) ≠ m * 2 ∧ (b : ℕ) ≠ m * 2 - 1 ∧ (b : ℕ) ≠ m * 2 + 1 := by
        refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
          (have h := D.1.2.1 (inl ⟨m * 2, hS⟩); rw [hb] at h)
        · rw [show b = ⟨m * 2, a2⟩ from Fin.ext e, a4] at h; simp at h
        · rw [show b = ⟨m * 2 - 1, a1⟩ from Fin.ext e, a3] at h; simp at h
        · rw [show b = ⟨m * 2 + 1, hL⟩ from Fin.ext e, hlast] at h
          simp at h
      -- the place before the arc is joined below
      have hx : m * 2 - 2 < (m + 1) * 2 := by omega
      obtain ⟨c, hcx⟩ := exists_inl_of_isSimpleTop hT hx
        (fun h => by have := h.odd D.2; omega) fun p hp h => by
          have := hT.2 p (by rw [hp]; exact h)
          rw [show p + 2 = m * 2 - 1 by omega, show p + 3 = m * 2 by omega] at this
          exact this ⟨a1, a2, a3⟩
      have hcv : (c : ℕ) ≠ m * 2 + 1 := fun e => by
        have h := D.1.2.1 (inr ⟨m * 2 - 2, hx⟩)
        rw [hcx, show c = ⟨m * 2 + 1, hL⟩ from Fin.ext e, hlast'] at h
        simp only [inr.injEq, Fin.mk.injEq] at h
        omega
      have hb2 : (b : ℕ) = m * 2 - 2 := by
        by_contra hne
        have hc2 : (c : ℕ) ≠ m * 2 := fun e => by
          have h := D.1.2.1 (inr ⟨m * 2 - 2, hx⟩)
          rw [hcx, show c = ⟨m * 2, hS⟩ from Fin.ext e, hb] at h
          exact hne (congrArg Fin.val (inr_injective h))
        refine horder hcx hb ?_ ?_ <;> simp only [Fin.lt_def] <;> omega
      have hcol := D.2 (inl ⟨m * 2, hS⟩)
      rw [hb] at hcol
      change colour 2 b = colour 2 (m * 2) at hcol
      rw [hb2, colour_two_eq_iff] at hcol
      simp only [abbaColour, decide_eq_decide] at hcol
      omega
  · left
    obtain ⟨a, ha⟩ := exists_inl_of_isSimpleTop hT hS (hnext D.2) fun p hp h =>
      hc ⟨(show p = m * 2 - 1 by omega) ▸ h, by omega⟩
    rw [ha]
    by_contra hne
    have ha' : (a : ℕ) ≠ m * 2 := fun e => hne (congrArg inl (Fin.ext e))
    have ha1 : (a : ℕ) ≠ m * 2 + 1 := fun e => by
      have h := D.1.2.1 (inr ⟨m * 2, hS⟩)
      rw [ha, show a = ⟨m * 2 + 1, hL⟩ from Fin.ext e, hlast'] at h
      simp at h
    by_cases hc' : HasTopArc D.1.flip (m * 2 - 1) (m * 2) ∧ 1 ≤ m
    · obtain ⟨hcB, hm⟩ := hc'
      obtain ⟨b1, b2, b3⟩ := exists_inl_inl_of_flip hcB
      -- the place before the bottom arc is joined above
      have hx : m * 2 - 2 < (m + 1) * 2 := by omega
      obtain ⟨c, hcx⟩ := hdown hx (exists_inl_of_isSimpleTop hB hx
        (fun h => by have := h.odd hflipcol; omega) fun p hp h => by
          have := hB.2 p (by rw [hp]; exact h)
          rw [show p + 2 = m * 2 - 1 by omega, show p + 3 = m * 2 by omega] at this
          exact this hcB)
      have ha2 : (a : ℕ) = m * 2 - 2 := by
        by_contra h2
        have ha3 : (a : ℕ) ≠ m * 2 - 1 := fun e => by
          have h := D.1.2.1 (inr ⟨m * 2, hS⟩)
          rw [ha, show a = ⟨m * 2 - 1, b1⟩ from Fin.ext e, b3] at h
          simp at h
        have hc1 : (c : ℕ) ≠ m * 2 + 1 := fun e => by
          have h := D.1.2.1 (inl ⟨m * 2 - 2, hx⟩)
          rw [hcx, show c = ⟨m * 2 + 1, hL⟩ from Fin.ext e, hlast] at h
          simp only [inl.injEq, Fin.mk.injEq] at h
          omega
        have hc2 : (c : ℕ) ≠ m * 2 := fun e => by
          have h := D.1.2.1 (inl ⟨m * 2 - 2, hx⟩)
          rw [hcx, show c = ⟨m * 2, hS⟩ from Fin.ext e, ha] at h
          exact h2 (congrArg Fin.val (inl_injective h))
        refine horder ha hcx ?_ ?_ <;> simp only [Fin.lt_def] <;> omega
      have hcol := D.2 (inr ⟨m * 2, hS⟩)
      rw [ha] at hcol
      change colour 2 a = colour 2 (m * 2) at hcol
      rw [ha2, colour_two_eq_iff] at hcol
      simp only [abbaColour, decide_eq_decide] at hcol
      omega
    · obtain ⟨b, hb⟩ := hdown hS (exists_inl_of_isSimpleTop hB hS (hnext hflipcol)
        fun p hp h => hc' ⟨(show p = m * 2 - 1 by omega) ▸ h, by omega⟩)
      have hb' : (b : ℕ) ≠ m * 2 := fun e => by
        have h := D.1.2.1 (inl ⟨m * 2, hS⟩)
        rw [hb, show b = ⟨m * 2, hS⟩ from Fin.ext e, ha] at h
        exact ha' (congrArg Fin.val (inl_injective h))
      have hb1 : (b : ℕ) ≠ m * 2 + 1 := fun e => by
        have h := D.1.2.1 (inl ⟨m * 2, hS⟩)
        rw [hb, show b = ⟨m * 2 + 1, hL⟩ from Fin.ext e, hlast] at h
        simp at h
      refine horder ha hb ?_ ?_ <;> simp only [Fin.lt_def] <;> omega

/-- **Restriction.** An order embedding of the boundary points of a smaller strip whose range is
closed under the pairing of a diagram gives a diagram, and a colouring is constant on the arcs
of the bigger one exactly when it is so on the arcs outside the range and, read through the
embedding, on the arcs of the smaller one. -/
theorem exists_restrict {M N : ℕ} (D : ColouredDiagram (colour 2) N N)
    (emb : Fin M ⊕ Fin M → Fin N ⊕ Fin N)
    (hmono : ∀ v w, boundaryPos v < boundaryPos w → boundaryPos (emb v) < boundaryPos (emb w))
    (hcol : ∀ v, boundaryColour (colour 2) (emb v) = boundaryColour (colour 2) v)
    (hclosed : ∀ v, ∃ w, D.1.1 (emb v) = emb w) :
    ∃ D' : ColouredDiagram (colour 2) M M, ∀ c : Fin N ⊕ Fin N → Bool,
      Compat D.1.1 c ↔
        (∀ w, (∀ v, emb v ≠ w) → c (D.1.1 w) = c w) ∧ Compat D'.1.1 (c ∘ emb) := by
  choose g hg using hclosed
  have hlt : ∀ v w, boundaryPos (emb v) < boundaryPos (emb w) → boundaryPos v < boundaryPos w := by
    intro v w h
    rcases Nat.lt_trichotomy (boundaryPos v) (boundaryPos w) with h1 | h1 | h1
    · exact h1
    · rw [boundaryPos_injective h1] at h
      exact absurd h (lt_irrefl _)
    · exact absurd (h.trans (hmono _ _ h1)) (lt_irrefl _)
  have hinj : Function.Injective emb := fun v w h => by
    rcases Nat.lt_trichotomy (boundaryPos v) (boundaryPos w) with h1 | h1 | h1
    · exact absurd (h ▸ hmono _ _ h1) (lt_irrefl _)
    · exact boundaryPos_injective h1
    · exact absurd (h ▸ hmono _ _ h1) (lt_irrefl _)
  have hgg : ∀ v, g (g v) = v := fun v => hinj (by rw [← hg, ← hg, D.1.2.1])
  refine ⟨⟨⟨g, hgg, fun v h => D.1.2.2.1 (emb v) (by rw [hg, h]), fun v w h1 h2 h3 => ?_⟩,
    fun v => ?_⟩, fun c => ⟨fun h => ⟨fun w _ => h w, fun v => ?_⟩, fun h w => ?_⟩⟩
  · refine D.1.2.2.2 (emb v) (emb w) (hmono _ _ h1) ?_ ?_ <;> simp only [hg]
    · exact hmono _ _ h2
    · exact hmono _ _ h3
  · rw [← hcol (g v), ← hcol v, ← hg]
    exact D.2 (emb v)
  · show c (emb (g v)) = c (emb v)
    rw [← hg]
    exact h _
  · by_cases hw : ∃ v, emb v = w
    · obtain ⟨v, rfl⟩ := hw
      rw [hg]
      exact h.2 v
    · exact h.1 w (not_exists.1 hw)

end TemperleyLiebB.FussCatalan
