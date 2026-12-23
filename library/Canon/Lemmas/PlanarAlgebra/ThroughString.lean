/-
Lists of slices with a through string: the parts on its two sides separate.
-/
import Canon.PlanarAlgebra.Basic
import Canon.Lemmas.PlanarAlgebra.PresentationCongr
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Through strings

When no slice of a valid list touches a given string, the slices on the left of the string
may be moved above all the slices on its right: the list is isotopic to a list for the left
part followed by a list for the right part.  For a presentation whose closed networks are
scalars, the tangles with one string whose string is straight therefore span the scalars as
soon as the networks on the right of a string do.
-/

namespace PlanarAlgebraB

universe u v w

variable {L : ℕ → Type u}

/-- The shading of the region on the far right is the same above and below a valid list. -/
theorem Valid.shade_eq {s : Bool} {a b : ℕ} {w : List (Slice L)} (h : Valid s a w b) (s' : Bool) :
    shade s' a = shade s' b := by
  induction w generalizing a with
  | nil =>
    have e : a = b := h
    rw [e]
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    rw [← ih hw]
    rcases g with ⟨i, (_ | _) | x⟩
    · have h2 : i + 2 ≤ a := hg
      show shade s' a = shade s' (a - 2 + 0)
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
      rw [shade_add_two]
      rfl
    · show shade s' a = shade s' (a - 0 + 2)
      rw [shade_add_two]
      rfl
    · have hx : i + x.1 ≤ a := hg.1
      show shade s' a = shade s' (a - x.1 + x.1)
      rw [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left _ _) hx)]

/-- A slice that fits and lies on the left of a string fits on the strings on the left of
that string. -/
theorem Slice.Fits.of_le {s : Bool} {c p : ℕ} {g : Slice L} (h : g.Fits s c)
    (hp : g.pos + g.top ≤ p) : g.Fits s p := by
  rcases g with ⟨x, (_ | _) | y⟩
  · exact hp
  · exact hp
  · exact ⟨hp, h.2⟩

/-- A slice that fits and lies on the right of `i` strings fits, moved to the left, on the
strings on their right. -/
theorem Slice.Fits.unshift {s : Bool} {c i x : ℕ} {κ : Bool ⊕ Sigma L}
    (h : Slice.Fits s c ((x, κ) : Slice L)) (hi : i ≤ x) :
    Slice.Fits (shade s i) (c - i) ((x - i, κ) : Slice L) := by
  rcases κ with (_ | _) | y
  · have h' : x + 2 ≤ c := h
    show x - i + 2 ≤ c - i
    omega
  · have h' : x ≤ c := h
    show x - i ≤ c - i
    omega
  · have h' : x + y.1 ≤ c ∧ shade s x = false := h
    refine ⟨?_, ?_⟩
    · show x - i + y.1 ≤ c - i
      omega
    · show shade (shade s i) (x - i) = false
      rw [← shade_add, Nat.add_sub_cancel' hi]
      exact h'.2

open Presentation in
/-- **Splitting along a through string.** If no slice of a valid list touches the string that
starts at position `p`, and the string ends at position `q`, then the list is isotopic to a
list of slices on the left of the string followed by a list of slices on its right. -/
theorem IsotopicB.exists_split : ∀ (w : List (Slice L)) {s : Bool} {a b p q : ℕ},
    Valid s a w b → p < a → straight.passWord w p = some q →
    ∃ (wL wR : List (Slice L)) (n n' : ℕ), a = p + 1 + n ∧ b = q + 1 + n' ∧ Valid s p wL q ∧
      Valid (shade s (p + 1)) n wR n' ∧
      IsotopicB s a b w (wL ++ wR.map (Slice.shift (q + 1)))
  | [], s, a, b, p, q, h, hp, hpass => by
    have hq : p = q := Option.some.inj hpass
    have hab : a = b := h
    subst hq
    subst hab
    exact ⟨[], [], a - (p + 1), a - (p + 1), by omega, by omega, rfl, rfl,
      Relation.EqvGen.refl _⟩
  | (x, κ) :: w, s, a, b, p, q, h, hp, hpass => by
    obtain ⟨hg, hw⟩ := h
    have hle : x + Slice.top ((x, κ) : Slice L) ≤ a := hg.pos_add_top_le
    have hpass' : (straight.pass ((x, κ) : Slice L) p).bind (straight.passWord w) = some q :=
      hpass
    have hone : Valid s a [((x, κ) : Slice L)]
        (a - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L)) := ⟨hg, rfl⟩
    unfold straight.pass at hpass'
    by_cases h1 : p < Slice.pos ((x, κ) : Slice L)
    · rw [if_pos h1] at hpass'
      have h1' : p < x := h1
      have hpw : straight.passWord w p = some q := hpass'
      obtain ⟨wL, wR, n, n', ha', hb, hL, hR, iso⟩ :=
        IsotopicB.exists_split w hw (by omega) hpw
      have hshade : shade s (p + 1) = shade s (q + 1) := congrArg (fun c => !c) (hL.shade_eq s)
      have hρ : Slice.Fits (shade s (p + 1)) (a - (p + 1)) ((x - (p + 1), κ) : Slice L) :=
        hg.unshift (by omega)
      have hR' : Valid (shade s (p + 1)) (a - (p + 1)) (((x - (p + 1), κ) : Slice L) :: wR) n' := by
        refine ⟨hρ, ?_⟩
        have e : a - (p + 1) - Slice.top ((x - (p + 1), κ) : Slice L)
            + Slice.bot ((x - (p + 1), κ) : Slice L) = n := by
          have e1 : Slice.top ((x - (p + 1), κ) : Slice L) = Slice.top ((x, κ) : Slice L) := by
            rcases κ with (_ | _) | y <;> rfl
          have e2 : Slice.bot ((x - (p + 1), κ) : Slice L) = Slice.bot ((x, κ) : Slice L) := by
            rcases κ with (_ | _) | y <;> rfl
          rw [e1, e2]
          omega
        rw [e]
        exact hR
      refine ⟨wL, ((x - (p + 1), κ) : Slice L) :: wR, a - (p + 1), n', by omega, hb, hL, hR', ?_⟩
      have i1 : IsotopicB s a b (((x, κ) : Slice L) :: w)
          ([((x, κ) : Slice L)] ++ (wL ++ wR.map (Slice.shift (q + 1)))) :=
        IsotopicB.append_left hone iso
      have hT : Valid s a
          (wL ++ (((x - (p + 1), κ) : Slice L) :: wR).map (Slice.shift (q + 1))) b := by
        have hL' := hL.add_right (1 + (a - (p + 1)))
        have hR'' : Valid (shade s (q + 1)) (a - (p + 1))
            (((x - (p + 1), κ) : Slice L) :: wR) n' := hshade ▸ hR'
        have hS := hR''.shift (s := s) (i := q + 1) 0
        have e1 : p + (1 + (a - (p + 1))) = a := by omega
        have e2 : q + (1 + (a - (p + 1))) = q + 1 + (a - (p + 1)) + 0 := by omega
        have e3 : q + 1 + n' + 0 = b := by omega
        rw [e1, e2] at hL'
        rw [e3] at hS
        exact hL'.append hS
      have e4 : wL ++ (((x - (p + 1), κ) : Slice L) :: wR).map (Slice.shift (q + 1))
          = [] ++ (wL ++ [((x - p, κ) : Slice L)].map (Slice.shift q))
            ++ wR.map (Slice.shift (q + 1)) := by
        have e : q + 1 + (x - (p + 1)) = q + (x - p) := by omega
        simp [Slice.shift, e]
      have e5 : [] ++ ([((x - p, κ) : Slice L)].map (Slice.shift p) ++ wL)
            ++ wR.map (Slice.shift (q + 1))
          = [((x, κ) : Slice L)] ++ (wL ++ wR.map (Slice.shift (q + 1))) := by
        have e : p + (x - p) = x := by omega
        simp [Slice.shift, e]
      rw [e4] at hT ⊢
      have i2 := IsotopicB.block_up_list wL hL [((x - p, κ) : Slice L)] []
        (wR.map (Slice.shift (q + 1))) hT
      rw [e5] at i2
      exact Relation.EqvGen.trans _ _ _ i1 (Relation.EqvGen.symm _ _ i2)
    · rw [if_neg h1] at hpass'
      by_cases h2 : Slice.pos ((x, κ) : Slice L) + Slice.top ((x, κ) : Slice L) ≤ p
      · rw [if_pos h2] at hpass'
        have hpw : straight.passWord w
            (p + Slice.bot ((x, κ) : Slice L) - Slice.top ((x, κ) : Slice L)) = some q := hpass'
        have h2' : x + Slice.top ((x, κ) : Slice L) ≤ p := h2
        obtain ⟨wL, wR, n, n', ha', hb, hL, hR, iso⟩ :=
          IsotopicB.exists_split w hw (by omega) hpw
        have hgp : Slice.Fits s p ((x, κ) : Slice L) := hg.of_le h2
        have hone' : Valid s p [((x, κ) : Slice L)]
            (p - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L)) := ⟨hgp, rfl⟩
        have e : p + Slice.bot ((x, κ) : Slice L) - Slice.top ((x, κ) : Slice L)
            = p - Slice.top ((x, κ) : Slice L) + Slice.bot ((x, κ) : Slice L) := by omega
        have hshade : shade s (p + 1)
            = shade s (p + Slice.bot ((x, κ) : Slice L) - Slice.top ((x, κ) : Slice L) + 1) := by
          rw [e]
          exact congrArg (fun c => !c) (hone'.shade_eq s)
        refine ⟨((x, κ) : Slice L) :: wL, wR, n, n', by omega, hb, ⟨hgp, ?_⟩, ?_, ?_⟩
        · rw [← e]
          exact hL
        · rw [hshade]
          exact hR
        · exact IsotopicB.append_left hone iso
      · rw [if_neg h2] at hpass'
        cases hpass'

section Straight

variable {K : Type w} [CommRing K] {P : ℕ → Type v} [∀ k, Ring (P k)] [∀ k, Algebra K (P k)]
  {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- If the closed networks of a presentation are scalars, and the networks on the right of a
straight string are scalars, then the tangles on one string whose string is straight span the
scalars only. -/
theorem Presentation.straight_one_one_eq_bot (Φ : Presentation K L P incl)
    (h0 : ∀ T : TangleB L false 0 0,
      Φ.toFun 0 (MonoidAlgebra.of K _ T) ∈ (⊥ : Subalgebra K (P 0)))
    (h1 : ∀ T : TangleB L true 0 0,
      Φ.toFun 1 (MonoidAlgebra.of K _ T.addStrandLeft) ∈ (⊥ : Subalgebra K (P 1))) :
    Φ.straight 1 1 = ⊥ := by
  refine le_antisymm (Algebra.adjoin_le ?_) bot_le
  rintro y ⟨w, h, hstr, rfl⟩
  have hpass := hstr 0 Nat.zero_lt_one
  obtain ⟨wL, wR, n, n', ha, hb, hL, hR, iso⟩ :=
    IsotopicB.exists_split w h Nat.zero_lt_one hpass
  obtain rfl : n = 0 := by omega
  obtain rfl : n' = 0 := by omega
  have hR' : Valid true 0 wR 0 := hR
  have hv := (IsotopicB.valid_iff iso).1 h
  rw [iso.ofWord_eq h hv]
  obtain ⟨X, Y, hX, hY, e⟩ : ∃ X Y : TangleB L false 1 1, X = (TangleB.ofWord wL hL).addStrand ∧
      Y = (TangleB.ofWord wR hR').addStrandLeft ∧
      TangleB.ofWord (wL ++ wR.map (Slice.shift (0 + 1))) hv = X * Y :=
    ⟨_, _, rfl, rfl, rfl⟩
  rw [e, Φ.toFun_of_mul, hX, hY, Φ.map_addStrand]
  refine Subalgebra.mul_mem _ ?_ (h1 _)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (h0 (TangleB.ofWord wL hL))
  rw [← hc, AlgHom.commutes]
  exact Subalgebra.algebraMap_mem _ c

/-- Over a field, under the same hypotheses, the space spanned by the tangles on one string
whose string is straight is one-dimensional. -/
theorem Presentation.finrank_straight_one_one {F : Type w} [Field F] {P : ℕ → Type v}
    [∀ k, Ring (P k)] [∀ k, Algebra F (P k)] {incl : ∀ k, P k →ₐ[F] P (k + 1)} [Nontrivial (P 1)]
    (Φ : Presentation F L P incl)
    (h0 : ∀ T : TangleB L false 0 0,
      Φ.toFun 0 (MonoidAlgebra.of F _ T) ∈ (⊥ : Subalgebra F (P 0)))
    (h1 : ∀ T : TangleB L true 0 0,
      Φ.toFun 1 (MonoidAlgebra.of F _ T.addStrandLeft) ∈ (⊥ : Subalgebra F (P 1))) :
    Module.finrank F (Φ.straight 1 1) = 1 := by
  rw [Φ.straight_one_one_eq_bot h0 h1]
  exact Subalgebra.finrank_bot

end Straight

end PlanarAlgebraB
