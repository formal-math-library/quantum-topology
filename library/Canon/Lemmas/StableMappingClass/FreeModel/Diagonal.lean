/-
Chords across the polygon of a loop system in the free model.
-/
import Canon.Lemmas.StableMappingClass.FreeModel.Polygon

/-!
# Diagonals of the polygon

The translates of the polygon of a full system fill the disc: every lift of a loop, and every
other translate of the polygon, lies beyond one side of it. So a diagonal of the polygon is a
simple loop disjoint from the system, and a chord from one corner across one side to a corner of
the neighbouring polygon is a simple loop disjoint from the loops other than that side, as long
as its two halves do not interlace in the polygon. At its ends it stays in the corners.

## Main definitions

* `InSide`: lying beyond a side of the polygon.
* `sideShift`: the translation to the neighbour across a side.

## Main results

* `not_linked_diagonal`, `not_linked_crossChord`, `not_linked_crossChord_germ`.
* `lt_crossChord_of_le`, `crossChord_lt_of_ge`: the position at the corner.
-/

namespace StableMappingClass.FreeModel

open Surface Chord

noncomputable section

variable {g : ℕ} {ι : Type*}

attribute [local instance] ribbonLinearOrder

/-- A chord between a point beyond side `l` and the vertex `b` and one between the vertex `a` and a
point beyond side `i` do not link if their places round the polygon do not. -/
private theorem not_linked_of_places {α : Type*} [LinearOrder α] {w : ℕ → α} {a b i l m : ℕ}
    (hw : ∀ c e, c ≤ e → e ≤ m → w e ≤ w c) (ha : a ≤ m) (hb : b ≤ m) (hi : i < m) (hl : l < m)
    (hne : i ≠ l) {p q : α} (hp : w (l + 1) ≤ p ∧ p ≤ w l) (hq : w (i + 1) ≤ q ∧ q ≤ w i)
    (hpl : ¬Linked (2 * a) (2 * i + 1) (2 * l + 1) (2 * b)) :
    ¬Linked p (w b) (w a) q := by
  have h₁ : (a ≤ l ∧ w l ≤ w a) ∨ (l + 1 ≤ a ∧ w a ≤ w (l + 1)) := by
    rcases Nat.lt_or_ge l a with h | h
    exacts [Or.inr ⟨h, hw _ _ h ha⟩, Or.inl ⟨h, hw _ _ h hl.le⟩]
  have h₂ : (b ≤ l ∧ w l ≤ w b) ∨ (l + 1 ≤ b ∧ w b ≤ w (l + 1)) := by
    rcases Nat.lt_or_ge l b with h | h
    exacts [Or.inr ⟨h, hw _ _ h hb⟩, Or.inl ⟨h, hw _ _ h hl.le⟩]
  have h₃ : (a ≤ i ∧ w i ≤ w a) ∨ (i + 1 ≤ a ∧ w a ≤ w (i + 1)) := by
    rcases Nat.lt_or_ge i a with h | h
    exacts [Or.inr ⟨h, hw _ _ h ha⟩, Or.inl ⟨h, hw _ _ h hi.le⟩]
  have h₄ : (b ≤ i ∧ w i ≤ w b) ∨ (i + 1 ≤ b ∧ w b ≤ w (i + 1)) := by
    rcases Nat.lt_or_ge i b with h | h
    exacts [Or.inr ⟨h, hw _ _ h hb⟩, Or.inl ⟨h, hw _ _ h hi.le⟩]
  have h₅ : (i + 1 ≤ l ∧ w l ≤ w (i + 1)) ∨ (l + 1 ≤ i ∧ w i ≤ w (l + 1)) := by
    rcases Nat.lt_or_ge i l with h | h
    exacts [Or.inl ⟨h, hw _ _ h hl.le⟩,
      Or.inr ⟨by omega, hw _ _ (by omega) hi.le⟩]
  have h₆ : (a ≤ b ∧ w b ≤ w a) ∨ (b ≤ a ∧ w a ≤ w b) := by
    rcases le_total a b with h | h
    exacts [Or.inl ⟨h, hw _ _ h hb⟩, Or.inr ⟨h, hw _ _ h ha⟩]
  grind (splits := 200) [Linked, Between]

/-- The point `r` lies beyond the side `i` of the polygon, ends included. -/
def InSide (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (D : ℕ → ι × Bool) (i : ℕ) (r : FreeGroup
    (Fin g ⊕ Fin g)) : Prop :=
  walkPoint x D (i + 1) ≤ r ∧ r ≤ walkPoint x D i

/-- The translation that puts the side `l` on the side `i`. -/
def sideShift (x : ι → (FreeGroup (Fin g ⊕ Fin g))) (D : ℕ → ι × Bool) (i l : ℕ) : FreeGroup
    (Fin g ⊕ Fin g) :=
  walkPoint x D i * (walkPoint x D (l + 1))⁻¹

section Sides

variable {x : ι → FreeGroup (Fin g ⊕ Fin g)} {m : ℕ} {D : ℕ → ι × Bool}
variable (hx : IsLoopSystem x) (hD : IsFaceWalk (germ x) m D)
variable (hlast : walkPoint x D m = surfaceRelator g)
variable (hinj : ∀ i j, i < m → j < m → D i = D j → i = j)

include hx hD in
/-- Two different points cannot both lie beyond two different sides. -/
theorem InSide.unique {i l : ℕ} (hi : i < m) (hl : l < m) {p q : FreeGroup (Fin g ⊕ Fin g)}
    (hpq : p ≠ q)
    (h₁ : InSide x D i p) (h₂ : InSide x D i q) (h₃ : InSide x D l p) (h₄ : InSide x D l q) :
    i = l := by
  unfold InSide at *
  rcases lt_trichotomy i l with h | h | h
  · have := walkPoint_le hx hD (a := i + 1) (b := l) h hl.le
    grind
  · exact h
  · have := walkPoint_le hx hD (a := l + 1) (b := i) h hi.le
    grind

include hD hlast in
/-- Every point lies beyond some side. -/
theorem exists_inSide (r : FreeGroup (Fin g ⊕ Fin g)) : ∃ i < m, InSide x D i r := by
  rcases (relator_le r).lt_or_eq with h | h
  · rw [← hlast] at h
    obtain ⟨i, hi, h₁, h₂⟩ := exists_mem_interval h
    exact ⟨i, hi, h₁.le, h₂⟩
  · refine ⟨m - 1, by have := hD.pos; omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel hD.pos, hlast]; exact h.le
    · rw [← h]
      exact relator_le _

include hx hD hlast

/-- The two ends of a lift of a loop lie beyond one side. -/
theorem exists_inSide_germ (r : FreeGroup (Fin g ⊕ Fin g)) (f : ι × Bool) :
    ∃ i < m, InSide x D i r ∧ InSide x D i (r * germ x f) := by
  have inner : ∀ r f i, i < m → walkPoint x D (i + 1) < r → r < walkPoint x D i →
      InSide x D i (r * germ x f) := by
    intro r f i hi h₁ h₂
    have := hx.not_linked_germ (D i) f (walkPoint x D i) r
    rw [← walkPoint_succ] at this
    have := walkPoint_succ_lt hx hD hi
    unfold InSide
    grind [Linked, Between]
  have vertex : ∀ c e f, c < e → e ≤ m → walkPoint x D e = walkPoint x D c * germ x f →
      InSide x D c (walkPoint x D e) ∧ InSide x D c (walkPoint x D c) := by
    intro c e f hce he heq
    refine ⟨⟨succ_le_of_eq_mul_germ hx hD (by omega) (fun a ha ha' => ?_) heq ?_,
      (walkPoint_lt hx hD hce he).le⟩, (walkPoint_succ_lt hx hD (by omega)).le, le_rfl⟩
    · exact walkPoint_lt hx hD (by omega) (by omega)
    · exact walkPoint_lt hx hD hce he
  set s := r * germ x f with hs
  have hrs : r = s * germ x (flipEnd f) := by rw [hs, flipEnd, germ_not, mul_inv_cancel_right]
  obtain ⟨i, hi, hr₁, hr₂⟩ := exists_inSide hD hlast r
  by_cases h : walkPoint x D (i + 1) < r ∧ r < walkPoint x D i
  · exact ⟨i, hi, ⟨hr₁, hr₂⟩, inner r f i hi h.1 h.2⟩
  obtain ⟨l, hl, hs₁, hs₂⟩ := exists_inSide hD hlast s
  by_cases h' : walkPoint x D (l + 1) < s ∧ s < walkPoint x D l
  · exact ⟨l, hl, hrs ▸ inner s (flipEnd f) l hl h'.1 h'.2, hs₁, hs₂⟩
  obtain ⟨c, hc, rfl⟩ : ∃ c ≤ m, walkPoint x D c = r := by
    rcases hr₁.lt_or_eq with k | k
    · rcases hr₂.lt_or_eq with k' | k'
      exacts [absurd ⟨k, k'⟩ h, ⟨i, hi.le, k'.symm⟩]
    · exact ⟨i + 1, hi, k⟩
  obtain ⟨e, he, hes⟩ : ∃ e ≤ m, walkPoint x D e = s := by
    rcases hs₁.lt_or_eq with k | k
    · rcases hs₂.lt_or_eq with k' | k'
      exacts [absurd ⟨k, k'⟩ h', ⟨l, hl.le, k'.symm⟩]
    · exact ⟨l + 1, hl, k⟩
  rcases lt_trichotomy c e with k | k | k
  · obtain ⟨h₁, h₂⟩ := vertex c e f k he (hes.trans hs)
    exact ⟨c, by omega, h₂, hes ▸ h₁⟩
  · subst k
    exact absurd (mul_eq_left.1 (hes.trans hs).symm) (hx.germ_ne_one f)
  · obtain ⟨h₁, h₂⟩ := vertex e c (flipEnd f) k hc (by rw [hes]; exact hrs)
    exact ⟨e, by omega, h₁, hes ▸ h₂⟩

include hinj

/-- Every other translate of the polygon lies beyond one side. -/
theorem exists_inSide_translate {t : FreeGroup (Fin g ⊕ Fin g)} (ht : t ≠ 1) :
    ∃ l < m, ∀ j ≤ m, InSide x D l (t * walkPoint x D j) := by
  have hside : ∀ j, ∃ l < m, InSide x D l (t * walkPoint x D j) ∧
      InSide x D l (t * walkPoint x D (j + 1)) := fun j => by
    obtain ⟨l, hl, h₁, h₂⟩ := exists_inSide_germ hx hD hlast (t * walkPoint x D j) (D j)
    rw [mul_assoc, ← walkPoint_succ] at h₂
    exact ⟨l, hl, h₁, h₂⟩
  choose L hL hL₁ hL₂ using hside
  have hstep : ∀ j, j + 1 < m → L (j + 1) = L j := by
    intro j hj
    by_contra hne
    set w := t * walkPoint x D (j + 1) with hw
    have hprev : w * germ x (flipEnd (D j)) = t * walkPoint x D j := by
      rw [hw, mul_assoc, walkPoint_succ_mul_flip]
    have hnext : w * germ x (D (j + 1)) = t * walkPoint x D (j + 2) := by
      rw [hw, mul_assoc, ← walkPoint_succ]
    have p1 : t * walkPoint x D j ≠ w := fun e =>
      hx.germ_ne_one _ (mul_eq_left.1 (hprev.trans e))
    have p2 : t * walkPoint x D (j + 2) ≠ w := fun e =>
      hx.germ_ne_one _ (mul_eq_left.1 (hnext.trans e))
    have b₁ := hL₁ j
    have b₂ : InSide x D (L j) w := hL₂ j
    have b₃ : InSide x D (L (j + 1)) w := hL₁ (j + 1)
    have b₄ := hL₂ (j + 1)
    have hB := (hD.step j hj).between_germ hx w
    rw [hprev, hnext] at hB
    unfold InSide at b₁ b₂ b₃ b₄
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := walkPoint_le hx hD (a := L (j + 1) + 1) (b := L j) h (hL j).le
      grind [Between]
    · have hle := walkPoint_le hx hD (a := L j + 1) (b := L (j + 1)) h (hL _).le
      have hwv : w = walkPoint x D (L j + 1) :=
        le_antisymm (b₃.2.trans hle) b₂.1
      have hno := (hD.step j hj).not_between_germ hx w (flipEnd (D (L j)))
      rw [hprev, hnext, hwv, walkPoint_succ_mul_flip, ← hwv] at hno
      have heq : t * walkPoint x D j = walkPoint x D (L j) := by
        grind [Between]
      rw [← hprev, hwv, ← walkPoint_succ_mul_flip x D (L j), mul_right_inj] at heq
      have hjL := hinj j (L j) (by omega) (hL j) (flipEnd_injective (hx.germ_injective heq))
      rw [hw, ← hjL] at hwv
      exact ht (mul_eq_right.1 hwv)
  have hall : ∀ j, j < m → L j = L 0 := by
    intro j
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun hj => (hstep j hj).trans (ih (by omega))
  refine ⟨L 0, hL 0, fun j hj => ?_⟩
  rcases j with _ | j
  · exact hL₁ 0
  · rw [← hall j (by omega)]; exact hL₂ j

/-- A diagonal of the polygon crosses no other translate of itself. -/
theorem not_linked_diagonal {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (h : FreeGroup (Fin g ⊕ Fin g)) :
    ¬Linked 1 ((walkPoint x D a)⁻¹ * walkPoint x D b) h
      (h * ((walkPoint x D a)⁻¹ * walkPoint x D b)) := by
  intro hl
  set w := walkPoint x D a * h * (walkPoint x D a)⁻¹ with hw
  rw [← linked_mul_left (walkPoint x D a)] at hl
  simp only [mul_one, ← mul_assoc, ← hw] at hl
  rw [show walkPoint x D a * h = w * walkPoint x D a by rw [hw, inv_mul_cancel_right]] at hl
  rcases eq_or_ne w 1 with h1 | h1
  · rw [h1] at hl
    simp only [one_mul, mul_inv_cancel] at hl
    grind [Linked, Between]
  obtain ⟨I, hI, hall⟩ := exists_inSide_translate hx hD hlast hinj h1
  have hA := hall a ha
  have hB := hall b hb
  simp only [mul_inv_cancel, one_mul] at hl
  have f₁ : walkPoint x D a ≤ walkPoint x D (I + 1) ∨ walkPoint x D I ≤ walkPoint x D a := by
    rcases Nat.lt_or_ge I a with k | k
    exacts [Or.inl (walkPoint_le hx hD k ha), Or.inr (walkPoint_le hx hD k hI.le)]
  have f₂ : walkPoint x D b ≤ walkPoint x D (I + 1) ∨ walkPoint x D I ≤ walkPoint x D b := by
    rcases Nat.lt_or_ge I b with k | k
    exacts [Or.inl (walkPoint_le hx hD k hb), Or.inr (walkPoint_le hx hD k hI.le)]
  unfold InSide at hA hB
  grind [Linked, Between]

omit hinj in
/-- A diagonal of the polygon crosses no loop of the system. -/
theorem not_linked_diagonal_germ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) (k : ι) (h : FreeGroup
    (Fin g ⊕ Fin g)) :
    ¬Linked 1 ((walkPoint x D a)⁻¹ * walkPoint x D b) h (h * x k) := by
  intro hl
  rw [← linked_mul_left (walkPoint x D a)] at hl
  simp only [mul_one, mul_inv_cancel_left] at hl
  obtain ⟨I, hI, h₁, h₂⟩ := exists_inSide_germ hx hD hlast (walkPoint x D a * h) (k, true)
  rw [germ_true, mul_assoc] at h₂
  have f₁ : walkPoint x D a ≤ walkPoint x D (I + 1) ∨ walkPoint x D I ≤ walkPoint x D a := by
    rcases Nat.lt_or_ge I a with k | k
    exacts [Or.inl (walkPoint_le hx hD k ha), Or.inr (walkPoint_le hx hD k hI.le)]
  have f₂ : walkPoint x D b ≤ walkPoint x D (I + 1) ∨ walkPoint x D I ≤ walkPoint x D b := by
    rcases Nat.lt_or_ge I b with k | k
    exacts [Or.inl (walkPoint_le hx hD k hb), Or.inr (walkPoint_le hx hD k hI.le)]
  unfold InSide at h₁ h₂
  grind [Linked, Between]

end Sides

section Across

variable {x : ι → FreeGroup (Fin g ⊕ Fin g)} {m : ℕ} {D : ℕ → ι × Bool}
variable (hx : IsLoopSystem x) (hD : IsFaceWalk (germ x) m D)
variable (hlast : walkPoint x D m = surfaceRelator g)
variable (hinj : ∀ i j, i < m → j < m → D i = D j → i = j)
variable {i l : ℕ} (hi : i < m) (hl : l < m) (hil : D l = flipEnd (D i))

include hil in
/-- The shift carries the start of the side `l` to the end of the side `i`. -/
theorem sideShift_mul : sideShift x D i l * walkPoint x D l = walkPoint x D (i + 1) := by
  have : walkPoint x D l = walkPoint x D (l + 1) * germ x (D i) := by
    rw [← walkPoint_succ_mul_flip x D l, hil, flipEnd_flipEnd]
  rw [sideShift, this, mul_assoc, inv_mul_cancel_left, ← walkPoint_succ]

/-- The shift carries the end of the side `l` to the start of the side `i`. -/
theorem sideShift_mul_succ (i l : ℕ) :
    sideShift x D i l * walkPoint x D (l + 1) = walkPoint x D i := by
  rw [sideShift, inv_mul_cancel_right]

include hil in
/-- The opposite shift is the inverse. -/
theorem sideShift_inv : (sideShift x D i l)⁻¹ = sideShift x D l i := by
  have h := sideShift_mul (x := x) hil
  rw [inv_eq_iff_mul_eq_one, show sideShift x D l i = walkPoint x D l * (walkPoint x D (i + 1))⁻¹
    from rfl, ← mul_assoc, h, mul_inv_cancel]

include hx hD hi hl hil in
/-- The neighbour across a side is another polygon. -/
theorem sideShift_ne_one : sideShift x D i l ≠ 1 := by
  intro h
  have h₁ := sideShift_mul_succ (x := x) (D := D) i l
  have h₂ := sideShift_mul (x := x) hil
  rw [h, one_mul] at h₁ h₂
  rcases lt_trichotomy i (l + 1) with k | k | k
  · exact absurd h₁ (walkPoint_lt hx hD k hl).ne
  · subst k
    exact absurd h₂ (walkPoint_lt hx hD (a := l) (b := l + 1 + 1) (by omega) hi).ne'
  · exact absurd h₁.symm (walkPoint_lt hx hD k hi.le).ne

include hx hD hlast hinj hi hl hil

/-- The neighbour across a side lies beyond it. -/
theorem inSide_sideShift {j : ℕ} (hj : j ≤ m) :
    InSide x D i (sideShift x D i l * walkPoint x D j) := by
  obtain ⟨L, hL, hall⟩ :=
    exists_inSide_translate hx hD hlast hinj (sideShift_ne_one hx hD hi hl hil)
  have h₁ := hall (l + 1) hl
  have h₂ := hall l hl.le
  rw [sideShift_mul_succ] at h₁
  rw [sideShift_mul hil] at h₂
  have hlt := walkPoint_succ_lt hx hD hi
  have := InSide.unique hx hD hi hL hlt.ne' ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩ h₁ h₂
  exact this ▸ hall j hj

/-- The polygon lies beyond the side of its neighbour. -/
theorem inSide_sideShift_inv {j : ℕ} (hj : j ≤ m) :
    InSide x D l ((sideShift x D i l)⁻¹ * walkPoint x D j) := by
  rw [sideShift_inv hil]
  exact inSide_sideShift hx hD hlast hinj hl hi (by rw [hil, flipEnd_flipEnd]) hj

/-- A chord between two corners across a side can be linked with a chord beyond single sides of
both polygons only if that chord is the side. -/
theorem eq_side_of_linked {a b I I' : ℕ} (ha : a ≤ m) (hb : b ≤ m) (hI : I < m) (hI' : I' < m)
    {P Q : FreeGroup (Fin g ⊕ Fin g)} (hP : InSide x D I P) (hQ : InSide x D I Q)
    (hP' : InSide x D I' ((sideShift x D i l)⁻¹ * P))
    (hQ' : InSide x D I' ((sideShift x D i l)⁻¹ * Q))
    (hlk : Linked (walkPoint x D a) (sideShift x D i l * walkPoint x D b) P Q) :
    (P = walkPoint x D i ∧ Q = walkPoint x D (i + 1)) ∨
      (P = walkPoint x D (i + 1) ∧ Q = walkPoint x D i) := by
  have hq := inSide_sideShift hx hD hlast hinj hi hl hil hb
  have hp := inSide_sideShift_inv hx hD hlast hinj hi hl hil ha
  set u := sideShift x D i l with hu
  have base : ∀ {i I a : ℕ} {q P Q : FreeGroup (Fin g ⊕ Fin g)}, i < m → I < m → i ≠ I → a ≤ m →
      InSide x D i q →
      InSide x D I P → InSide x D I Q → ¬Linked (walkPoint x D a) q P Q := by
    intro i I a q P Q hi hI hne ha hq hP hQ
    have f₁ : walkPoint x D a ≤ walkPoint x D (I + 1) ∨ walkPoint x D I ≤ walkPoint x D a := by
      rcases Nat.lt_or_ge I a with k | k
      exacts [Or.inl (walkPoint_le hx hD k ha), Or.inr (walkPoint_le hx hD k hI.le)]
    have f₂ : walkPoint x D i ≤ walkPoint x D (I + 1) ∨
        walkPoint x D I ≤ walkPoint x D (i + 1) := by
      rcases Nat.lt_or_gt_of_ne hne with k | k
      exacts [Or.inr (walkPoint_le hx hD k hI.le), Or.inl (walkPoint_le hx hD k hi.le)]
    unfold InSide at hq hP hQ
    grind [Linked, Between]
  have hI1 : I = i := by
    by_contra hne
    exact base hi hI (Ne.symm hne) ha hq hP hQ hlk
  have hI2 : I' = l := by
    by_contra hne
    refine base hl hI' (Ne.symm hne) hb hp hP' hQ' (linked_swap_left.1 ?_)
    rw [← linked_mul_left u⁻¹] at hlk
    rwa [inv_mul_cancel_left] at hlk
  rw [hI1] at hP hQ
  rw [hI2] at hP' hQ'
  have hend : ∀ R, InSide x D i R → InSide x D l (u⁻¹ * R) →
      R = walkPoint x D i ∨ R = walkPoint x D (i + 1) := by
    intro R hR hR'
    rcases hR'.1.lt_or_eq with k | k
    · rcases hR'.2.lt_or_eq with k' | k'
      · exfalso
        have hb : Between (walkPoint x D (l + 1)) (u⁻¹ * R) (walkPoint x D l) := Or.inl ⟨k, k'⟩
        rw [← between_mul_left u, sideShift_mul_succ, mul_inv_cancel_left, sideShift_mul hil] at hb
        have := walkPoint_succ_lt hx hD hi
        rcases hb with ⟨h₁, -⟩ | ⟨h₁, -⟩ | ⟨-, h₁⟩
        exacts [absurd hR.2 (not_le.2 h₁), absurd hR.1 (not_le.2 h₁), absurd hR.2 (not_le.2 h₁)]
      · exact Or.inr (by rw [← sideShift_mul hil, ← k', mul_inv_cancel_left])
    · exact Or.inl (by rw [← sideShift_mul_succ (x := x) (D := D) i l, k, mul_inv_cancel_left])
  have hne : P ≠ Q := by
    rintro rfl
    rcases hlk with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact h₁.asymm h₂
  rcases hend P hP hP' with k | k <;> rcases hend Q hQ hQ' with k' | k'
  · exact absurd (k.trans k'.symm) hne
  · exact Or.inl ⟨k, k'⟩
  · exact Or.inr ⟨k, k'⟩
  · exact absurd (k.trans k'.symm) hne

/-- A chord across one side whose halves do not interlace crosses no translate of itself. -/
theorem not_linked_crossChord {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m)
    (hpl : ¬Linked (2 * a) (2 * i + 1) (2 * l + 1) (2 * b)) (h : FreeGroup (Fin g ⊕ Fin g)) :
    ¬Linked 1 ((walkPoint x D a)⁻¹ * (sideShift x D i l * walkPoint x D b)) h
      (h * ((walkPoint x D a)⁻¹ * (sideShift x D i l * walkPoint x D b))) := by
  intro hlk
  set u := sideShift x D i l with hu
  set w := walkPoint x D a * h * (walkPoint x D a)⁻¹ with hw
  rw [← linked_mul_left (walkPoint x D a)] at hlk
  simp only [mul_one, ← mul_assoc, ← hw] at hlk
  rw [show walkPoint x D a * h = w * walkPoint x D a by rw [hw, inv_mul_cancel_right]] at hlk
  simp only [mul_inv_cancel, one_mul] at hlk
  have hne : i ≠ l := by
    rintro rfl
    have := congrArg Prod.snd hil
    simp at this
  have overlap : ¬Linked (u⁻¹ * walkPoint x D a) (walkPoint x D b) (walkPoint x D a)
      (u * walkPoint x D b) :=
    not_linked_of_places (fun c e h h' => walkPoint_le hx hD h h') ha hb hi hl hne
      (inSide_sideShift_inv hx hD hlast hinj hi hl hil ha)
      (inSide_sideShift hx hD hlast hinj hi hl hil hb) hpl
  rcases eq_or_ne w 1 with h1 | h1
  · rw [h1, one_mul, one_mul] at hlk
    grind [Linked, Between]
  rcases eq_or_ne w u with h2 | h2
  · apply overlap
    rw [h2, ← linked_mul_left u⁻¹] at hlk
    simpa [mul_assoc] using hlk
  rcases eq_or_ne (w * u) 1 with h3 | h3
  · apply overlap
    rw [eq_inv_of_mul_eq_one_left h3, inv_mul_cancel, one_mul] at hlk
    exact linked_comm.1 hlk
  have key : ∀ t, t ≠ 1 → t * u ≠ 1 → ∃ I < m, InSide x D I (t * walkPoint x D a) ∧
      InSide x D I (t * u * walkPoint x D b) := by
    intro t ht htu
    obtain ⟨I, hI, hall⟩ := exists_inSide_translate hx hD hlast hinj ht
    obtain ⟨J, hJ, hall'⟩ := exists_inSide_translate hx hD hlast hinj htu
    have h₁ := hall' (l + 1) hl
    have h₂ := hall' l hl.le
    rw [mul_assoc, hu, sideShift_mul_succ] at h₁
    rw [mul_assoc, hu, sideShift_mul hil] at h₂
    obtain rfl := InSide.unique hx hD hI hJ
      (fun e => (walkPoint_succ_lt hx hD hi).ne (mul_left_cancel e).symm)
      (hall i hi.le) (hall (i + 1) hi) h₁ h₂
    exact ⟨I, hI, hall a ha, hall' b hb⟩
  obtain ⟨I, hI, hP, hQ⟩ := key w h1 h3
  obtain ⟨I', hI', hP', hQ'⟩ := key (u⁻¹ * w) (fun e => h2 (inv_mul_eq_one.1 e).symm)
    (fun e => h1 (by
      have := eq_inv_of_mul_eq_one_left e
      exact mul_left_cancel (this.trans (mul_one u⁻¹).symm)))
  simp only [mul_assoc] at hP' hQ' hQ
  rw [mul_assoc w u] at hlk
  have hy : (walkPoint x D a)⁻¹ * (u * walkPoint x D b) =
      (w * walkPoint x D a)⁻¹ * (w * (u * walkPoint x D b)) := by group
  have hend : ∃ f, u * walkPoint x D b = walkPoint x D a * germ x f := by
    rcases eq_side_of_linked hx hD hlast hinj hi hl hil ha hb hI hI' hP hQ hP' hQ' hlk with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · refine ⟨D i, eq_mul_of_inv_mul_eq ?_⟩
      rw [hy, h₁, h₂, walkPoint_succ, inv_mul_cancel_left]
    · refine ⟨flipEnd (D i), eq_mul_of_inv_mul_eq ?_⟩
      rw [hy, h₁, h₂, walkPoint_succ, flipEnd, germ_not, mul_inv_rev, inv_mul_cancel_right]
  obtain ⟨f, hf⟩ := hend
  rw [hf, ← mul_assoc] at hlk
  exact hx.not_linked_germ f f _ _ hlk

/-- A chord across one side crosses no loop but that of the side. -/
theorem not_linked_crossChord_germ {a b : ℕ} (ha : a ≤ m) (hb : b ≤ m) {k : ι}
    (hk : k ≠ (D i).1) (h : FreeGroup (Fin g ⊕ Fin g)) :
    ¬Linked 1 ((walkPoint x D a)⁻¹ * (sideShift x D i l * walkPoint x D b)) h (h * x k) := by
  intro hlk
  rw [← linked_mul_left (walkPoint x D a)] at hlk
  simp only [mul_one, mul_inv_cancel_left] at hlk
  obtain ⟨I, hI, hP, hQ⟩ := exists_inSide_germ hx hD hlast (walkPoint x D a * h) (k, true)
  obtain ⟨I', hI', hP', hQ'⟩ := exists_inSide_germ hx hD hlast
    ((sideShift x D i l)⁻¹ * (walkPoint x D a * h)) (k, true)
  simp only [germ_true, mul_assoc] at hQ hQ'
  rcases eq_side_of_linked hx hD hlast hinj hi hl hil ha hb hI hI' hP hQ hP' hQ' hlk with
    ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine hk (congrArg Prod.fst (hx.germ_injective (a₁ := (k, true)) (a₂ := D i) ?_))
    rw [← mul_assoc, h₁, walkPoint_succ, mul_right_inj] at h₂
    exact h₂
  · refine hk (congrArg Prod.fst (hx.germ_injective (a₁ := (k, true)) (a₂ := flipEnd (D i)) ?_))
    rw [← mul_assoc, h₁, ← walkPoint_succ_mul_flip x D i, mul_right_inj] at h₂
    exact h₂

end Across

section Corner

variable {x : ι → FreeGroup (Fin g ⊕ Fin g)} {m : ℕ} {D : ℕ → ι × Bool}
variable (hx : IsLoopSystem x) (hD : IsFaceWalk (germ x) m D)

include hx hD

/-- A point outside the side before a corner comes after it at the corner. -/
theorem flip_le_of_outside {c : ℕ} (hc : c + 1 ≤ m) {q : FreeGroup (Fin g ⊕ Fin g)}
    (hq : q ≠ walkPoint x D (c + 1))
    (hout : q ≤ walkPoint x D (c + 1) ∨ walkPoint x D c ≤ q) :
    germ x (flipEnd (D c)) ≤ (walkPoint x D (c + 1))⁻¹ * q := by
  rcases eq_or_ne q (walkPoint x D c) with rfl | hne
  · rw [← walkPoint_succ_mul_flip x D c, inv_mul_cancel_left]
  · refine le_of_lt ((between_one_iff (hx.germ_ne_one _) (fun e => hq (inv_mul_eq_one.1 e).symm)).1
        ?_)
    rw [← between_mul_left (walkPoint x D (c + 1)), mul_one, mul_inv_cancel_left,
      walkPoint_succ_mul_flip]
    have := walkPoint_succ_lt hx hD (j := c) hc
    grind [Between]

/-- A point outside the side after a corner comes before it at the corner. -/
theorem le_of_outside {c : ℕ} (hc : c < m) {q : FreeGroup (Fin g ⊕ Fin g)} (hq : q ≠ walkPoint x D
    c)
    (hout : q ≤ walkPoint x D (c + 1) ∨ walkPoint x D c ≤ q) :
    (walkPoint x D c)⁻¹ * q ≤ germ x (D c) := by
  rcases eq_or_ne q (walkPoint x D (c + 1)) with rfl | hne
  · rw [walkPoint_succ, inv_mul_cancel_left]
  · refine le_of_lt ((between_one_iff (fun e => hq (inv_mul_eq_one.1 e).symm) (hx.germ_ne_one _)).1
        ?_)
    rw [← between_mul_left (walkPoint x D c), mul_one, mul_inv_cancel_left, ← walkPoint_succ]
    have := walkPoint_succ_lt hx hD (j := c) hc
    grind [Between]

variable (hlast : walkPoint x D m = surfaceRelator g)
variable (hinj : ∀ i j, i < m → j < m → D i = D j → i = j)
variable {i l : ℕ} (hi : i < m) (hl : l < m) (hil : D l = flipEnd (D i))

include hlast hinj hi hl hil

/-- At its corner a chord across a side comes after the ends below the corner. -/
theorem lt_crossChord_of_le {c b : ℕ} (hc : c + 1 ≤ m) (hb : b ≤ m) {d : ι × Bool}
    (hd : d.1 ≠ (D i).1) (hdc : germ x d ≤ germ x (flipEnd (D c)))
    (hy1 : (walkPoint x D (c + 1))⁻¹ * (sideShift x D i l * walkPoint x D b) ≠ 1)
    (hyd : (walkPoint x D (c + 1))⁻¹ * (sideShift x D i l * walkPoint x D b) ≠ germ x d) :
    germ x d < (walkPoint x D (c + 1))⁻¹ * (sideShift x D i l * walkPoint x D b) := by
  refine lt_of_le_of_ne ?_ (Ne.symm hyd)
  rcases eq_or_ne i c with rfl | hic
  · set u := sideShift x D i l with hu
    have e : (walkPoint x D (i + 1))⁻¹ * (u * walkPoint x D b) =
        (walkPoint x D l)⁻¹ * walkPoint x D b := by
      rw [← sideShift_mul hil, ← hu]; group
    rw [e] at hy1 ⊢
    have hlt : germ x d < germ x (D l) := by
      rw [hil]
      refine lt_of_le_of_ne hdc fun e => hd ?_
      exact (congrArg Prod.fst (hx.germ_injective e)).trans rfl
    obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := Nat.exists_eq_succ_of_ne_zero fun e => by
      subst e
      exact absurd (hD.first d) (not_le.2 hlt)
    refine (not_lt.1 fun k => absurd hlt (not_lt.2 ((hD.step n hl).2 _ k))).trans
      (flip_le_of_outside hx hD hl.le (fun e => hy1 (by rw [e, inv_mul_cancel])) ?_)
    rcases Nat.lt_or_ge n b with k | k
    exacts [Or.inl (walkPoint_le hx hD k hb), Or.inr (walkPoint_le hx hD k (by omega))]
  · have hq := inSide_sideShift hx hD hlast hinj hi hl hil hb
    refine hdc.trans (flip_le_of_outside hx hD hc (fun e => hy1 (by rw [e, inv_mul_cancel])) ?_)
    rcases Nat.lt_or_gt_of_ne hic with k | k
    exacts [Or.inr ((walkPoint_le hx hD k (by omega)).trans hq.1),
      Or.inl (hq.2.trans (walkPoint_le hx hD k hi.le))]

/-- At its corner a chord across a side comes before the ends above the corner. -/
theorem crossChord_lt_of_ge {c b : ℕ} (hc : c < m) (hb : b ≤ m) {d : ι × Bool}
    (hd : d.1 ≠ (D i).1) (hdc : germ x (D c) ≤ germ x d)
    (hy1 : (walkPoint x D c)⁻¹ * (sideShift x D i l * walkPoint x D b) ≠ 1)
    (hyd : (walkPoint x D c)⁻¹ * (sideShift x D i l * walkPoint x D b) ≠ germ x d) :
    (walkPoint x D c)⁻¹ * (sideShift x D i l * walkPoint x D b) < germ x d := by
  refine lt_of_le_of_ne ?_ hyd
  rcases eq_or_ne i c with rfl | hic
  · set u := sideShift x D i l with hu
    have e : (walkPoint x D i)⁻¹ * (u * walkPoint x D b) =
        (walkPoint x D (l + 1))⁻¹ * walkPoint x D b := by
      rw [← sideShift_mul_succ (x := x) (D := D) i l, ← hu]; group
    rw [e] at hy1 ⊢
    have hgt : germ x (flipEnd (D l)) < germ x d := by
      rw [hil, flipEnd_flipEnd]
      refine lt_of_le_of_ne hdc fun e => hd ?_
      exact (congrArg Prod.fst (hx.germ_injective e)).symm
    have hlm : l + 1 < m := by
      rcases Nat.lt_or_ge (l + 1) m with k | k
      · exact k
      · have := hD.last d
        rw [show m - 1 = l by omega] at this
        exact absurd this (not_le.2 hgt)
    refine (le_of_outside hx hD hlm (fun e => hy1 (by rw [e, inv_mul_cancel])) ?_).trans
      ((hD.step l hlm).2 d hgt)
    rcases Nat.lt_or_ge (l + 1) b with k | k
    exacts [Or.inl (walkPoint_le hx hD k hb), Or.inr (walkPoint_le hx hD k hlm.le)]
  · have hq := inSide_sideShift hx hD hlast hinj hi hl hil hb
    refine (le_of_outside hx hD hc (fun e => hy1 (by rw [e, inv_mul_cancel])) ?_).trans hdc
    rcases Nat.lt_or_gt_of_ne hic with k | k
    exacts [Or.inr ((walkPoint_le hx hD k (by omega)).trans hq.1),
      Or.inl (hq.2.trans (walkPoint_le hx hD k hi.le))]

end Corner

end

end StableMappingClass.FreeModel
