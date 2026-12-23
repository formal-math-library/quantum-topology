/-
Decorations of lists of slices and the isotopy moves: free windows, height exchanges, zigzags.
-/
import Canon.Lemmas.PlanarAlgebra.StringErasure.Decoration

/-!
# Decorations and the moves on lists of slices

A list of slices that only touches a window of free strings has a decoration in which it is left
unchanged.  When two slices exchange heights, or when a zigzag is removed or put in, a decoration
of the one list of slices gives a decoration of the other, between the same rows, and what is
left after erasing the distinguished string is the same or differs by the same kind of move.

## Main statements

* `PlanarAlgebraB.Erase.Erasure.free_window`: a valid list of slices acting on a window of free
  strings.
* `PlanarAlgebraB.Erase.Erasure.exchange`, `PlanarAlgebraB.Erase.Erasure.exchange_symm`: height
  exchange, in both directions.
* `PlanarAlgebraB.Erase.Erasure.snake_left`, `PlanarAlgebraB.Erase.Erasure.snake_right`: a zigzag
  removed.
* `PlanarAlgebraB.Erase.Erasure.of_snake_left`, `PlanarAlgebraB.Erase.Erasure.of_snake_right`: a
  zigzag put in.
-/

universe u

namespace PlanarAlgebraB.Erase

variable {L : ℕ → Type u}

/-- The numbers of end points of a slice do not depend on its position. -/
theorem top_eq_top (i j : ℕ) (κ : Bool ⊕ Sigma L) :
    Slice.top ((i, κ) : Slice L) = Slice.top ((j, κ) : Slice L) := by
  rcases κ with (_ | _) | x <;> rfl

/-- The numbers of end points of a slice do not depend on its position. -/
theorem bot_eq_bot (i j : ℕ) (κ : Bool ⊕ Sigma L) :
    Slice.bot ((i, κ) : Slice L) = Slice.bot ((j, κ) : Slice L) := by
  rcases κ with (_ | _) | x <;> rfl

/-- Between two rationals there are six, in order. -/
theorem exists_six_between {a b : ℚ} (h : a < b) :
    ∃ q₁ q₂ q₃ q₄ q₅ q₆ : ℚ, a < q₁ ∧ q₁ < q₂ ∧ q₂ < q₃ ∧ q₃ < q₄ ∧ q₄ < q₅ ∧ q₅ < q₆ ∧ q₆ < b := by
  obtain ⟨q₁, h1, h1'⟩ := exists_between h
  obtain ⟨q₂, h2, h2'⟩ := exists_between h1'
  obtain ⟨q₃, h3, h3'⟩ := exists_between h2'
  obtain ⟨q₄, h4, h4'⟩ := exists_between h3'
  obtain ⟨q₅, h5, h5'⟩ := exists_between h4'
  obtain ⟨q₆, h6, h6'⟩ := exists_between h5'
  exact ⟨q₁, q₂, q₃, q₄, q₅, q₆, h1, h2, h3, h4, h5, h6, h6'⟩

/-- A cut of a window of free strings in three parts. -/
theorem replicate_free_split {m p t r : ℕ} (h : m = p + (t + r)) :
    List.replicate m Mark.free =
      List.replicate p Mark.free ++ (List.replicate t Mark.free ++ List.replicate r Mark.free) := by
  rw [h, List.replicate_add, List.replicate_add]

/-- The two strings leaving a cap: both free, or a turn of the distinguished string, which comes
up the one and goes down the other at a later time. -/
inductive CapPair : Mark → Mark → Bool → Prop
  | free : CapPair Mark.free Mark.free false
  | left {t₁ t₂ : ℚ} : t₁ < t₂ → CapPair (Mark.dn t₂) (Mark.up t₁) true
  | right {t₁ t₂ : ℚ} : t₁ < t₂ → CapPair (Mark.up t₁) (Mark.dn t₂) true

/-- The two strings entering a cup: both free, or a turn of the distinguished string, which comes
down the one and goes up the other at a later time. -/
inductive CupPair : Mark → Mark → Bool → Prop
  | free : CupPair Mark.free Mark.free false
  | left {t₁ t₂ : ℚ} : t₁ < t₂ → CupPair (Mark.dn t₁) (Mark.up t₂) true
  | right {t₁ t₂ : ℚ} : t₁ < t₂ → CupPair (Mark.up t₂) (Mark.dn t₁) true

/-- A cap has no string entering it and two strings leaving it. -/
theorem Loc.cap_shape {T T' : List Mark} {m : Bool}
    (h : Loc (Sum.inl true : Bool ⊕ Sigma L) T T' m) :
    T = [] ∧ ∃ x y, T' = [x, y] ∧ CapPair x y m := by
  cases h with
  | cap => exact ⟨rfl, _, _, rfl, .free⟩
  | capL h => exact ⟨rfl, _, _, rfl, .left h⟩
  | capR h => exact ⟨rfl, _, _, rfl, .right h⟩

/-- A cup has two strings entering it and no string leaving it. -/
theorem Loc.cup_shape {T T' : List Mark} {m : Bool}
    (h : Loc (Sum.inl false : Bool ⊕ Sigma L) T T' m) :
    T' = [] ∧ ∃ p q, T = [p, q] ∧ CupPair p q m := by
  cases h with
  | cup => exact ⟨rfl, _, _, rfl, .free⟩
  | cupL h => exact ⟨rfl, _, _, rfl, .left h⟩
  | cupR h => exact ⟨rfl, _, _, rfl, .right h⟩

/-- The two strings of a cap as a slice. -/
theorem CapPair.loc {x y : Mark} {m : Bool} (h : CapPair x y m) :
    Loc (Sum.inl true : Bool ⊕ Sigma L) [] [x, y] m := by
  cases h with
  | free => exact .cap
  | left h => exact .capL h
  | right h => exact .capR h

/-- The two strings of a cup as a slice. -/
theorem CupPair.loc {p q : Mark} {m : Bool} (h : CupPair p q m) :
    Loc (Sum.inl false : Bool ⊕ Sigma L) [p, q] [] m := by
  cases h with
  | free => exact .cup
  | left h => exact .cupL h
  | right h => exact .cupR h

/-- The string of a zigzag whose cap is on the left of its cup: the string `z` that enters the cup
from above comes out as the left leg `x` of the cap, later; the cap and the cup are turns
together. -/
theorem snake_adv_left {x y x₁ p q z : Mark} {m₁ m₂ : Bool} (hcap : CapPair x y m₁)
    (hcup : CupPair p q m₂) (hx : x.Adv x₁) (hy : y.Adv p) (hz : z.Adv q) :
    z.Adv x₁ ∧ m₁ = m₂ ∧ (m₁ = false → x₁ = Mark.free ∧ z = Mark.free) := by
  cases hcap <;> cases hcup <;> cases hx <;> cases hy <;> cases hz
  · exact ⟨.free, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨.dn (by linarith), rfl, by simp⟩
  · exact ⟨.up (by linarith), rfl, by simp⟩

/-- The string of a zigzag whose cap is on the right of its cup: the string `z` that enters the
cup from above comes out as the right leg `y` of the cap, later; the cap and the cup are turns
together. -/
theorem snake_adv_right {x y y₁ p q z : Mark} {m₁ m₂ : Bool} (hcap : CapPair x y m₁)
    (hcup : CupPair p q m₂) (hx : x.Adv q) (hy : y.Adv y₁) (hz : z.Adv p) :
    z.Adv y₁ ∧ m₁ = m₂ ∧ (m₁ = false → y₁ = Mark.free ∧ z = Mark.free) := by
  cases hcap <;> cases hcup <;> cases hx <;> cases hy <;> cases hz
  · exact ⟨.free, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · exact ⟨.up (by linarith), rfl, by simp⟩
  · exact ⟨.dn (by linarith), rfl, by simp⟩

/-- Marks for a zigzag put into a string, the cap on the left of the cup: the string first goes
on as `za`, `zc` into the cup, whose other leg `yc` comes from the leg `y` of the cap; the other
leg `x` of the cap goes on as `xc` and ends as the string did. -/
theorem exists_snake_left {z z' : Mark} (h : z.Adv z') :
    ∃ (za zc x y xc yc : Mark) (m : Bool), z.Adv za ∧ za.Adv zc ∧ CapPair x y m ∧ x.Adv xc ∧
      y.Adv yc ∧ CupPair yc zc m ∧ xc.Adv z' ∧ (m = false → xc = Mark.free ∧ za = Mark.free) := by
  cases h with
  | free =>
    exact ⟨.free, .free, .free, .free, .free, .free, false, .free, .free, .free, .free, .free,
      .free, .free, fun _ => ⟨rfl, rfl⟩⟩
  | dn h =>
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_between h
    exact ⟨.dn q₁, .dn q₂, .dn q₅, .up q₄, .dn q₆, .up q₃, true, .dn h1, .dn h2, .left h5,
      .dn h6, .up h4, .right h3, .dn h7, by simp⟩
  | up h =>
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_between h
    exact ⟨.up q₆, .up q₅, .up q₂, .dn q₃, .up q₁, .dn q₄, true, .up h7, .up h6, .right h3,
      .up h2, .dn h4, .left h5, .up h1, by simp⟩

/-- Marks for a zigzag put into a string, the cap on the right of the cup: the string first goes
on as `za`, `zc` into the cup, whose other leg `xc` comes from the leg `x` of the cap; the other
leg `y` of the cap goes on as `yc` and ends as the string did. -/
theorem exists_snake_right {z z' : Mark} (h : z.Adv z') :
    ∃ (za zc x y xc yc : Mark) (m : Bool), z.Adv za ∧ za.Adv zc ∧ CapPair x y m ∧ x.Adv xc ∧
      y.Adv yc ∧ CupPair zc xc m ∧ yc.Adv z' ∧ (m = false → yc = Mark.free ∧ za = Mark.free) := by
  cases h with
  | free =>
    exact ⟨.free, .free, .free, .free, .free, .free, false, .free, .free, .free, .free, .free,
      .free, .free, fun _ => ⟨rfl, rfl⟩⟩
  | dn h =>
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_between h
    exact ⟨.dn q₁, .dn q₂, .up q₄, .dn q₅, .up q₃, .dn q₆, true, .dn h1, .dn h2, .right h5,
      .up h4, .dn h6, .left h3, .dn h7, by simp⟩
  | up h =>
    obtain ⟨q₁, q₂, q₃, q₄, q₅, q₆, h1, h2, h3, h4, h5, h6, h7⟩ := exists_six_between h
    exact ⟨.up q₆, .up q₅, .dn q₃, .up q₂, .dn q₄, .up q₁, true, .up h7, .up h6, .left h3,
      .dn h4, .up h2, .right h5, .up h1, by simp⟩

namespace Erasure

/-- A valid list of slices acting on a window of `m` free strings, with any strings on the two
sides of the window and an even number of marked strings on its left, has a decoration in which
no slice is a turn; erasing the distinguished string moves the list of slices to the left by the
number of marked strings on the left of the window. -/
theorem free_window {s : Bool} {w : List (Slice L)} {m m' : ℕ} {A A' B B' : List Mark}
    (hv : Valid s m w m') (hA : RowAdv A A') (hB : RowAdv B B') (hpar : Even (nmarked A)) :
    Erasure (A ++ (List.replicate m Mark.free ++ B)) (w.map (Slice.shift A.length))
      (A' ++ (List.replicate m' Mark.free ++ B')) (w.map (Slice.shift (nfree A))) := by
  induction w generalizing m A B with
  | nil =>
    have e : m = m' := hv
    subst e
    exact .nil (hA.append ((RowAdv.replicate_free m).append hB))
  | cons g w ih =>
    obtain ⟨hg, hv⟩ := hv
    obtain ⟨A₁, hA1, hA2⟩ := hA.dense
    obtain ⟨B₁, hB1, hB2⟩ := hB.dense
    have hle := hg.pos_add_top_le
    obtain ⟨i, κ⟩ := g
    have hle : i + Slice.top ((i, κ) : Slice L) ≤ m := hle
    have ih' := ih hv hA2 hB2 (hA1.nmarked_eq ▸ hpar)
    rw [← hA1.length_eq, ← hA1.nfree_eq] at ih'
    have hcore : Core (Slice.shift A.length ((i, κ) : Slice L))
        (A₁ ++ (List.replicate m Mark.free ++ B₁))
        (A₁ ++ (List.replicate (m - Slice.top ((i, κ) : Slice L)
          + Slice.bot ((i, κ) : Slice L)) Mark.free ++ B₁))
        [Slice.shift (nfree A) ((i, κ) : Slice L)] := by
      refine ⟨A₁ ++ List.replicate i Mark.free,
        List.replicate (m - i - Slice.top ((i, κ) : Slice L)) Mark.free ++ B₁,
        List.replicate (Slice.top ((i, κ) : Slice L)) Mark.free,
        List.replicate (Slice.bot ((i, κ) : Slice L)) Mark.free, false, ?_, ?_, ?_,
        Loc.of_free κ i, ?_, ?_⟩
      · rw [replicate_free_split (m := m) (p := i) (t := Slice.top ((i, κ) : Slice L))
          (r := m - i - Slice.top ((i, κ) : Slice L)) (by omega)]
        simp only [List.append_assoc]
      · rw [replicate_free_split (m := m - Slice.top ((i, κ) : Slice L)
          + Slice.bot ((i, κ) : Slice L)) (p := i) (t := Slice.bot ((i, κ) : Slice L))
          (r := m - i - Slice.top ((i, κ) : Slice L)) (by omega)]
        simp only [List.append_assoc]
      · rw [List.length_append, List.length_replicate, ← hA1.length_eq]
        rfl
      · intro _
        rw [nmarked_append, nmarked_replicate_free, Nat.add_zero, ← hA1.nmarked_eq]
        exact hpar
      · rw [nfree_append, nfree_replicate_free, ← hA1.nfree_eq]
        rfl
    exact .cons (hA1.append ((RowAdv.replicate_free m).append hB1)) hcore ih'

/-- Height exchange.  A decoration of a slice above a slice on its right gives a decoration of
the two slices at exchanged heights, between the same rows; what is left after erasing the
distinguished string is the same, or the two slices left exchange heights. -/
theorem exchange {g : Slice L} {t : Bool ⊕ Sigma L} {d : ℕ} {ρ ρ' : List Mark}
    {o : List (Slice L)} (h : Erasure ρ [g, (g.pos + g.bot + d, t)] ρ' o) :
    ∃ o', Erasure ρ [(g.pos + g.top + d, t), g] ρ' o' ∧ (o = o' ∨ Exchange o o') := by
  obtain ⟨i, κ⟩ := g
  obtain ⟨ρa, ρb, og, o₁, h1, hg, ht1, rfl⟩ := cons_iff.1 h
  obtain ⟨ρc, ρd, oh, o₂, h2, hh, ht2, rfl⟩ := cons_iff.1 ht1
  obtain ⟨h3, rfl⟩ := nil_iff.1 ht2
  obtain ⟨A, B, Tg, Tg', mg, rfl, rfl, hA, hlg, hpg, rfl⟩ := hg
  obtain ⟨A₂, B₂, Th, Th', mh, rfl, rfl, hA₂, hlh, hph, rfl⟩ := hh
  have hA : A.length = i := hA
  have hlg : Loc κ Tg Tg' mg := hlg
  have hpg : κ.isRight = true → Even (nmarked A) := hpg
  have hA₂ : A₂.length = i + Slice.bot ((i, κ) : Slice L) + d := hA₂
  have hlh : Loc t Th Th' mh := hlh
  have hph : t.isRight = true → Even (nmarked A₂) := hph
  obtain ⟨A₁, R, e, hAA, hR⟩ := h2.of_append_left
  obtain ⟨Tg₁', B₁, rfl, hTT, hBB⟩ := hR.of_append_left
  have hl : A₂.length = (A₁ ++ Tg₁').length + d := by
    rw [List.length_append, ← hAA.length_eq, ← hTT.length_eq, hlg.length_bot i, hA, hA₂]
  obtain ⟨D₁, hD₁, rfl, rfl⟩ := exists_of_append_eq_append
    (X := A₁ ++ Tg₁') (Y := B₁) (A := A₂) (Z := Th ++ B₂) (by rw [List.append_assoc, e]) hl
  obtain ⟨D, R', rfl, hDD, hR'⟩ := hBB.of_append_right
  obtain ⟨Th₀, B₀, rfl, hTh, hB₀⟩ := hR'.of_append_right
  obtain ⟨Th₀', hlh₀, hTh'⟩ := hlh.early hTh
  obtain ⟨Tg₁, hlg₁, hTg⟩ := hlg.late hTT
  have hEg := hlg.even_nmarked_top
  have hEg' := hlg.even_nmarked_bot
  have core1 : Core ((i + Slice.top ((i, κ) : Slice L) + d, t) : Slice L)
      (A ++ (Tg ++ (D ++ (Th₀ ++ B₀)))) ((A ++ (Tg ++ D)) ++ (Th₀' ++ B₀))
      (if mh then [] else [(nfree (A ++ (Tg ++ D)), t)]) := by
    refine ⟨A ++ (Tg ++ D), B₀, Th₀, Th₀', mh, by simp only [List.append_assoc], rfl, ?_, hlh₀,
      ?_, rfl⟩
    · show (A ++ (Tg ++ D)).length = i + Slice.top ((i, κ) : Slice L) + d
      rw [List.length_append, List.length_append, hA, hlg.length_top i, hDD.length_eq, hD₁]
      omega
    · intro ht
      have := hph ht
      rw [nmarked_append, nmarked_append, ← hAA.nmarked_eq, ← hTT.nmarked_eq,
        ← hDD.nmarked_eq] at this
      rw [nmarked_append, nmarked_append]
      rw [Nat.even_add, Nat.even_add] at this ⊢
      simp only [hEg, hEg', true_iff, iff_true] at this ⊢
      exact this
  have core2 : Core ((i, κ) : Slice L) (A₁ ++ (Tg₁ ++ (D₁ ++ (Th' ++ B₂))))
      (A₁ ++ (Tg₁' ++ (D₁ ++ (Th' ++ B₂)))) (if mg then [] else [(nfree A₁, κ)]) :=
    ⟨A₁, D₁ ++ (Th' ++ B₂), Tg₁, Tg₁', mg, rfl, rfl, hAA.length_eq ▸ hA, hlg₁,
      fun hk => hAA.nmarked_eq ▸ hpg hk, rfl⟩
  have adv2 : RowAdv ((A ++ (Tg ++ D)) ++ (Th₀' ++ B₀)) (A₁ ++ (Tg₁ ++ (D₁ ++ (Th' ++ B₂)))) := by
    have := hAA.append (hTg.append (hDD.append (hTh'.append hB₀)))
    simpa only [List.append_assoc] using this
  have adv3 : RowAdv (A₁ ++ (Tg₁' ++ (D₁ ++ (Th' ++ B₂)))) ρ' := by
    simpa only [List.append_assoc] using h3
  refine ⟨_, .cons h1 core1 (.cons adv2 core2 (.nil adv3)), ?_⟩
  cases mg with
  | true =>
    left
    have e1 : nfree (A₁ ++ Tg₁' ++ D₁) = nfree (A ++ (Tg ++ D)) := by
      simp only [nfree_append, ← hAA.nfree_eq, ← hTT.nfree_eq, ← hDD.nfree_eq,
        hlg.nfree_top_of_true, hlg.nfree_bot_of_true]
      omega
    simp only [e1, if_true, List.nil_append, List.append_nil]
  | false =>
    cases mh with
    | true => left; simp [hAA.nfree_eq]
    | false =>
      right
      refine ⟨(nfree A, κ), t, nfree D, ?_, ?_⟩
      · have e1 : nfree (A₁ ++ Tg₁' ++ D₁)
            = nfree A + Slice.bot ((nfree A, κ) : Slice L) + nfree D := by
          simp only [nfree_append, ← hAA.nfree_eq, ← hTT.nfree_eq, ← hDD.nfree_eq]
          rw [hlg.bot_eq_of_false i, nfree_replicate_free, bot_eq_bot i (nfree A)]
        simp only [e1, Bool.false_eq_true, if_false, List.cons_append, List.nil_append,
          List.append_nil]
        rfl
      · have e1 : nfree (A ++ (Tg ++ D))
            = nfree A + Slice.top ((nfree A, κ) : Slice L) + nfree D := by
          simp only [nfree_append]
          rw [hlg.top_eq_of_false i, nfree_replicate_free, top_eq_top i (nfree A)]
          omega
        simp only [e1, ← hAA.nfree_eq, Bool.false_eq_true, if_false, List.cons_append,
          List.nil_append, List.append_nil]
        rfl

/-- Height exchange, the other way.  A decoration of a slice above a slice on its left gives a
decoration of the two slices at exchanged heights, between the same rows; what is left after
erasing the distinguished string is the same, or the two slices left exchange heights. -/
theorem exchange_symm {g : Slice L} {t : Bool ⊕ Sigma L} {d : ℕ} {ρ ρ' : List Mark}
    {o' : List (Slice L)} (h : Erasure ρ [(g.pos + g.top + d, t), g] ρ' o') :
    ∃ o, Erasure ρ [g, (g.pos + g.bot + d, t)] ρ' o ∧ (o = o' ∨ Exchange o o') := by
  obtain ⟨i, κ⟩ := g
  obtain ⟨ρa, ρb, oh, o₁, h1, hh, ht1, rfl⟩ := cons_iff.1 h
  obtain ⟨ρc, ρd, og, o₂, h2, hg, ht2, rfl⟩ := cons_iff.1 ht1
  obtain ⟨h3, rfl⟩ := nil_iff.1 ht2
  obtain ⟨A₂, B₂, Th, Th', mh, rfl, rfl, hA₂, hlh, hph, rfl⟩ := hh
  obtain ⟨A, B, Tg, Tg', mg, rfl, rfl, hA, hlg, hpg, rfl⟩ := hg
  have hA : A.length = i := hA
  have hlg : Loc κ Tg Tg' mg := hlg
  have hpg : κ.isRight = true → Even (nmarked A) := hpg
  have hA₂ : A₂.length = i + Slice.top ((i, κ) : Slice L) + d := hA₂
  have hlh : Loc t Th Th' mh := hlh
  have hph : t.isRight = true → Even (nmarked A₂) := hph
  obtain ⟨A₂c, R, e, hAA, hR⟩ := h2.of_append_left
  obtain ⟨Thc', B₂c, rfl, hTT, hBB⟩ := hR.of_append_left
  have hl : A₂c.length = (A ++ Tg).length + d := by
    rw [List.length_append, ← hAA.length_eq, hlg.length_top i, hA, hA₂]
  obtain ⟨Dc, hDc, rfl, rfl⟩ := exists_of_append_eq_append
    (X := A ++ Tg) (Y := B) (A := A₂c) (Z := Thc' ++ B₂c) (by rw [List.append_assoc, e]) hl
  rw [List.append_assoc] at hAA
  obtain ⟨A₀, R', rfl, hA₀, hR'⟩ := hAA.of_append_right
  obtain ⟨Tg₀, D₀, rfl, hTg, hDD⟩ := hR'.of_append_right
  obtain ⟨Tg₀', hlg₀, hTg'⟩ := hlg.early hTg
  obtain ⟨Thc, hlhc, hTh⟩ := hlh.late hTT
  have hEg := hlg.even_nmarked_top
  have hEg' := hlg.even_nmarked_bot
  have core1 : Core ((i, κ) : Slice L) (A₀ ++ (Tg₀ ++ (D₀ ++ (Th ++ B₂))))
      (A₀ ++ (Tg₀' ++ (D₀ ++ (Th ++ B₂)))) (if mg then [] else [(nfree A₀, κ)]) :=
    ⟨A₀, D₀ ++ (Th ++ B₂), Tg₀, Tg₀', mg, rfl, rfl, hA₀.length_eq ▸ hA, hlg₀,
      fun hk => hA₀.nmarked_eq ▸ hpg hk, rfl⟩
  have core2 : Core ((i + Slice.bot ((i, κ) : Slice L) + d, t) : Slice L)
      (A ++ (Tg' ++ (Dc ++ (Thc ++ B₂c)))) ((A ++ (Tg' ++ Dc)) ++ (Thc' ++ B₂c))
      (if mh then [] else [(nfree (A ++ (Tg' ++ Dc)), t)]) := by
    refine ⟨A ++ (Tg' ++ Dc), B₂c, Thc, Thc', mh, by simp only [List.append_assoc], rfl, ?_,
      hlhc, ?_, rfl⟩
    · show (A ++ (Tg' ++ Dc)).length = i + Slice.bot ((i, κ) : Slice L) + d
      rw [List.length_append, List.length_append, hA, hlg.length_bot i, hDc]
      omega
    · intro ht
      have := hph ht
      rw [nmarked_append, nmarked_append, hA₀.nmarked_eq, hTg.nmarked_eq,
        hDD.nmarked_eq] at this
      rw [nmarked_append, nmarked_append]
      rw [Nat.even_add, Nat.even_add] at this ⊢
      simp only [hEg, hEg', true_iff] at this ⊢
      exact this
  have adv1 : RowAdv ρ (A₀ ++ (Tg₀ ++ (D₀ ++ (Th ++ B₂)))) := by
    simpa only [List.append_assoc] using h1
  have adv2 : RowAdv (A₀ ++ (Tg₀' ++ (D₀ ++ (Th ++ B₂)))) (A ++ (Tg' ++ (Dc ++ (Thc ++ B₂c)))) :=
    hA₀.append (hTg'.append (hDD.append (hTh.append hBB)))
  have adv3 : RowAdv ((A ++ (Tg' ++ Dc)) ++ (Thc' ++ B₂c)) ρ' := by
    simpa only [List.append_assoc] using h3
  refine ⟨_, .cons adv1 core1 (.cons adv2 core2 (.nil adv3)), ?_⟩
  cases mg with
  | true =>
    left
    have e1 : nfree (A₀ ++ (Tg₀ ++ D₀)) = nfree (A ++ (Tg' ++ Dc)) := by
      simp only [nfree_append, hA₀.nfree_eq, hTg.nfree_eq, hDD.nfree_eq,
        hlg.nfree_top_of_true, hlg.nfree_bot_of_true]
    simp only [e1, if_true, List.nil_append, List.append_nil]
  | false =>
    cases mh with
    | true => left; simp [hA₀.nfree_eq]
    | false =>
      right
      refine ⟨(nfree A, κ), t, nfree Dc, ?_, ?_⟩
      · have e1 : nfree (A ++ (Tg' ++ Dc))
            = nfree A + Slice.bot ((nfree A, κ) : Slice L) + nfree Dc := by
          simp only [nfree_append]
          rw [hlg.bot_eq_of_false i, nfree_replicate_free, bot_eq_bot i (nfree A)]
          omega
        simp only [e1, hA₀.nfree_eq, Bool.false_eq_true, if_false, List.cons_append,
          List.nil_append, List.append_nil]
        rfl
      · have e1 : nfree (A₀ ++ (Tg₀ ++ D₀))
            = nfree A + Slice.top ((nfree A, κ) : Slice L) + nfree Dc := by
          simp only [nfree_append, hA₀.nfree_eq, hTg.nfree_eq, hDD.nfree_eq]
          rw [hlg.top_eq_of_false i, nfree_replicate_free, top_eq_top i (nfree A)]
          omega
        simp only [e1, Bool.false_eq_true, if_false, List.cons_append, List.nil_append,
          List.append_nil]
        rfl

/-- A zigzag removed, the cap on the left of the cup.  A decoration of the zigzag takes the row
above it to the row below it as a step down would; what is left after erasing the distinguished
string is nothing, or a zigzag. -/
theorem snake_left {i : ℕ} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ [Slice.cap i, Slice.cup (i + 1)] ρ' o) : RowAdv ρ ρ' ∧ (o = [] ∨ Snake o) := by
  obtain ⟨ρa, ρb, og, o₁, h1, hg, ht1, rfl⟩ := cons_iff.1 h
  obtain ⟨ρc, ρd, oh, o₂, h2, hh, ht2, rfl⟩ := cons_iff.1 ht1
  obtain ⟨h3, rfl⟩ := nil_iff.1 ht2
  obtain ⟨A, B, T, T', m₁, rfl, rfl, hA, hl₁, -, rfl⟩ := hg
  obtain ⟨A₂, B₂, T₂, T₂', m₂, rfl, rfl, hA₂, hl₂, -, rfl⟩ := hh
  have hA : A.length = i := hA
  have hA₂ : A₂.length = i + 1 := hA₂
  obtain ⟨rfl, x, y, rfl, hcap⟩ := Loc.cap_shape hl₁
  obtain ⟨rfl, p, q, rfl, hcup⟩ := Loc.cup_shape hl₂
  obtain ⟨A₁, R, e, hAA, hR⟩ := h2.of_append_left
  obtain ⟨x₁, R', hx, hR', rfl⟩ := List.forall₂_cons_left_iff.1 hR
  obtain ⟨y₁, B₁, hy, hBB, rfl⟩ := List.forall₂_cons_left_iff.1 hR'
  obtain ⟨D, hD, rfl, e'⟩ := exists_of_append_eq_append (X := A₁) (Y := x₁ :: y₁ :: B₁)
    (A := A₂) (Z := [p, q] ++ B₂) (d := 1) e.symm (by rw [hA₂, ← hAA.length_eq, hA])
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hD
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e'
  obtain ⟨rfl, rfl, rfl⟩ := e'
  obtain ⟨z, B₀, hz, hB₀, rfl⟩ := List.forall₂_cons_right_iff.1 hBB
  obtain ⟨hzx, rfl, hfree⟩ := snake_adv_left hcap hcup hx hy hz
  refine ⟨h1.trans (RowAdv.trans ?_ h3), ?_⟩
  · have := hAA.append (List.Forall₂.cons hzx hB₀)
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  · cases m₁ with
    | true => left; simp
    | false =>
      obtain ⟨rfl, rfl⟩ := hfree rfl
      exact Or.inr ⟨nfree A, Or.inl (by simp [hAA.nfree_eq, Slice.cap, Slice.cup])⟩

/-- A zigzag removed, the cap on the right of the cup.  A decoration of the zigzag takes the row
above it to the row below it as a step down would; what is left after erasing the distinguished
string is nothing, or a zigzag. -/
theorem snake_right {i : ℕ} {ρ ρ' : List Mark} {o : List (Slice L)}
    (h : Erasure ρ [Slice.cap (i + 1), Slice.cup i] ρ' o) : RowAdv ρ ρ' ∧ (o = [] ∨ Snake o) := by
  obtain ⟨ρa, ρb, og, o₁, h1, hg, ht1, rfl⟩ := cons_iff.1 h
  obtain ⟨ρc, ρd, oh, o₂, h2, hh, ht2, rfl⟩ := cons_iff.1 ht1
  obtain ⟨h3, rfl⟩ := nil_iff.1 ht2
  obtain ⟨A, B, T, T', m₁, rfl, rfl, hA, hl₁, -, rfl⟩ := hg
  obtain ⟨A₂, B₂, T₂, T₂', m₂, rfl, rfl, hA₂, hl₂, -, rfl⟩ := hh
  have hA : A.length = i + 1 := hA
  have hA₂ : A₂.length = i := hA₂
  obtain ⟨rfl, x, y, rfl, hcap⟩ := Loc.cap_shape hl₁
  obtain ⟨rfl, p, q, rfl, hcup⟩ := Loc.cup_shape hl₂
  obtain ⟨A₁, R, e, hAA, hR⟩ := h2.of_append_left
  obtain ⟨x₁, R', hx, hR', rfl⟩ := List.forall₂_cons_left_iff.1 hR
  obtain ⟨y₁, B₁, hy, hBB, rfl⟩ := List.forall₂_cons_left_iff.1 hR'
  obtain ⟨D, hD, rfl, e'⟩ := exists_of_append_eq_append (X := A₂) (Y := [p, q] ++ B₂)
    (A := A₁) (Z := x₁ :: y₁ :: B₁) (d := 1) e (by rw [hA₂, ← hAA.length_eq, hA])
  obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hD
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at e'
  obtain ⟨rfl, rfl, rfl⟩ := e'
  obtain ⟨A₀, Z, rfl, hA₀, hZ⟩ := hAA.of_append_right
  obtain ⟨z, Z', hz, hZ', rfl⟩ := List.forall₂_cons_right_iff.1 hZ
  obtain rfl := List.forall₂_nil_right_iff.1 hZ'
  obtain ⟨hzy, rfl, hfree⟩ := snake_adv_right hcap hcup hx hy hz
  refine ⟨h1.trans (RowAdv.trans ?_ h3), ?_⟩
  · have : RowAdv (A₀ ++ z :: B) (A₂ ++ y₁ :: B₁) := hA₀.append (List.Forall₂.cons hzy hBB)
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  · cases m₁ with
    | true => left; simp
    | false =>
      obtain ⟨rfl, rfl⟩ := hfree rfl
      exact Or.inr ⟨nfree A₂, Or.inr (by simp [hA₀.nfree_eq, Slice.cap, Slice.cup])⟩

/-- A zigzag put in, the cap on the left of the cup.  Where a step down takes a row with more
than `i` strings to a row, the zigzag on the string after the first `i` has a decoration between
the same rows; what is left after erasing the distinguished string is nothing, or a zigzag. -/
theorem of_snake_left {i : ℕ} {ρ ρ' : List Mark} (h : RowAdv ρ ρ') (hi : i < ρ.length) :
    ∃ o : List (Slice L), Erasure ρ [Slice.cap i, Slice.cup (i + 1)] ρ' o ∧
      (o = [] ∨ Snake o) := by
  obtain ⟨A, z, B, rfl, hA⟩ : ∃ A z B, ρ = A ++ z :: B ∧ A.length = i :=
    ⟨ρ.take i, ρ[i], ρ.drop (i + 1), by simp, by simp; omega⟩
  obtain ⟨A', R, rfl, hAA, hR⟩ := h.of_append_left
  obtain ⟨z', B', hz, hBB, rfl⟩ := List.forall₂_cons_left_iff.1 hR
  obtain ⟨Aa, hA1, hA2⟩ := hAA.dense
  obtain ⟨Ac, hA3, hA4⟩ := hA2.dense
  obtain ⟨Ba, hB1, hB2⟩ := RowAdv.dense hBB
  obtain ⟨Bc, hB3, hB4⟩ := hB2.dense
  obtain ⟨za, zc, x, y, xc, yc, m, h1, h2, hcap, h3, h4, hcup, h5, hfree⟩ := exists_snake_left hz
  have core1 : Core (Slice.cap i : Slice L) (Aa ++ ([] ++ za :: Ba)) (Aa ++ ([x, y] ++ za :: Ba))
      (if m then [] else [(nfree Aa, Sum.inl true)]) :=
    ⟨Aa, za :: Ba, [], [x, y], m, rfl, rfl, hA1.length_eq ▸ hA, hcap.loc,
      fun hk => Bool.noConfusion hk, rfl⟩
  have core2 : Core (Slice.cup (i + 1) : Slice L) ((Ac ++ [xc]) ++ ([yc, zc] ++ Bc))
      ((Ac ++ [xc]) ++ ([] ++ Bc)) (if m then [] else [(nfree (Ac ++ [xc]), Sum.inl false)]) :=
    ⟨Ac ++ [xc], Bc, [yc, zc], [], m, rfl, rfl, by
      show (Ac ++ [xc]).length = i + 1
      rw [List.length_append, ← hA3.length_eq, ← hA1.length_eq, hA]
      rfl, hcup.loc, fun hk => Bool.noConfusion hk, rfl⟩
  have adv1 : RowAdv (A ++ z :: B) (Aa ++ ([] ++ za :: Ba)) := hA1.append (.cons h1 hB1)
  have adv2 : RowAdv (Aa ++ ([x, y] ++ za :: Ba)) ((Ac ++ [xc]) ++ ([yc, zc] ++ Bc)) := by
    have := hA3.append (List.Forall₂.cons h3 (.cons h4 (.cons h2 hB3)))
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  have adv3 : RowAdv ((Ac ++ [xc]) ++ ([] ++ Bc)) (A' ++ z' :: B') := by
    have := hA4.append (List.Forall₂.cons h5 hB4)
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  refine ⟨_, .cons adv1 core1 (.cons adv2 core2 (.nil adv3)), ?_⟩
  cases m with
  | true => left; simp
  | false =>
    obtain ⟨rfl, rfl⟩ := hfree rfl
    exact Or.inr ⟨nfree Aa, Or.inl (by simp [hA3.nfree_eq, Slice.cap, Slice.cup])⟩

/-- A zigzag put in, the cap on the right of the cup.  Where a step down takes a row with more
than `i` strings to a row, the zigzag on the string after the first `i` has a decoration between
the same rows; what is left after erasing the distinguished string is nothing, or a zigzag. -/
theorem of_snake_right {i : ℕ} {ρ ρ' : List Mark} (h : RowAdv ρ ρ') (hi : i < ρ.length) :
    ∃ o : List (Slice L), Erasure ρ [Slice.cap (i + 1), Slice.cup i] ρ' o ∧
      (o = [] ∨ Snake o) := by
  obtain ⟨A, z, B, rfl, hA⟩ : ∃ A z B, ρ = A ++ z :: B ∧ A.length = i :=
    ⟨ρ.take i, ρ[i], ρ.drop (i + 1), by simp, by simp; omega⟩
  obtain ⟨A', R, rfl, hAA, hR⟩ := h.of_append_left
  obtain ⟨z', B', hz, hBB, rfl⟩ := List.forall₂_cons_left_iff.1 hR
  obtain ⟨Aa, hA1, hA2⟩ := hAA.dense
  obtain ⟨Ac, hA3, hA4⟩ := hA2.dense
  obtain ⟨Ba, hB1, hB2⟩ := RowAdv.dense hBB
  obtain ⟨Bc, hB3, hB4⟩ := hB2.dense
  obtain ⟨za, zc, x, y, xc, yc, m, h1, h2, hcap, h3, h4, hcup, h5, hfree⟩ :=
    exists_snake_right hz
  have core1 : Core (Slice.cap (i + 1) : Slice L) ((Aa ++ [za]) ++ ([] ++ Ba))
      ((Aa ++ [za]) ++ ([x, y] ++ Ba)) (if m then [] else [(nfree (Aa ++ [za]), Sum.inl true)]) :=
    ⟨Aa ++ [za], Ba, [], [x, y], m, rfl, rfl, by
      show (Aa ++ [za]).length = i + 1
      rw [List.length_append, ← hA1.length_eq, hA]
      rfl, hcap.loc, fun hk => Bool.noConfusion hk, rfl⟩
  have core2 : Core (Slice.cup i : Slice L) (Ac ++ ([zc, xc] ++ yc :: Bc))
      (Ac ++ ([] ++ yc :: Bc)) (if m then [] else [(nfree Ac, Sum.inl false)]) :=
    ⟨Ac, yc :: Bc, [zc, xc], [], m, rfl, rfl, by
      show Ac.length = i
      rw [← hA3.length_eq, ← hA1.length_eq, hA], hcup.loc, fun hk => Bool.noConfusion hk, rfl⟩
  have adv1 : RowAdv (A ++ z :: B) ((Aa ++ [za]) ++ ([] ++ Ba)) := by
    have := hA1.append (List.Forall₂.cons h1 hB1)
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  have adv2 : RowAdv ((Aa ++ [za]) ++ ([x, y] ++ Ba)) (Ac ++ ([zc, xc] ++ yc :: Bc)) := by
    have := hA3.append (List.Forall₂.cons h2 (.cons h3 (.cons h4 hB3)))
    simpa only [List.append_assoc, List.nil_append, List.cons_append] using this
  have adv3 : RowAdv (Ac ++ ([] ++ yc :: Bc)) (A' ++ z' :: B') := hA4.append (.cons h5 hB4)
  refine ⟨_, .cons adv1 core1 (.cons adv2 core2 (.nil adv3)), ?_⟩
  cases m with
  | true => left; simp
  | false =>
    obtain ⟨rfl, rfl⟩ := hfree rfl
    exact Or.inr ⟨nfree Ac, Or.inr (by simp [hA3.nfree_eq, Slice.cap, Slice.cup])⟩

end Erasure

end PlanarAlgebraB.Erase
