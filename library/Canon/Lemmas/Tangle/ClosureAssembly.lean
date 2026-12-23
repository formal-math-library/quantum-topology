/-
The normalised bracket of the diagrams of isotopic tangles, through closures to links.
-/
import Canon.Lemmas.Tangle.ClosureGeometry
import Canon.Lemmas.Tangle.ClosureSum
import Canon.Lemmas.Tangle.PresentsReparam
import Canon.Lemmas.Tangle.ClosureCodeCups
import Canon.Lemmas.Tangle.PlaneMove
import Canon.Lemmas.Tangle.SwapWords
import Canon.Lemmas.Tangle.HalfTwist
import Canon.Lemmas.Tangle.BendFamily
import Canon.Lemmas.Tangle.PresentsSwap
import Canon.Lemmas.Tangle.PresentsCups
import Canon.Lemmas.Tangle.CupClosure
import Canon.Lemmas.Tangle.BracketClosure
import Canon.Lemmas.Tangle.CollaredFamily
import Canon.Lemmas.Tangle.LinkBracket
import Canon.Lemmas.LinkPoly.UnnormalizedJonesInvariance
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Tangle.EvenTangle

/-!
# The normalised bracket of the diagrams of isotopic tangles

Two diagrams of isotopic tangles with `2 n` bottom and `2 m` top end points have the same
normalised bracket.  The tangles are not compared by moves of their diagrams: they are closed up
to links, and the invariance of the unnormalised Jones polynomial of link diagrams is used.

An isotopy of the two tangles is a smooth family with fixed end points, which can be taken
vertical near the two faces all the time.  Bending the strip so that the top face comes to lie
on the bottom face, to the right of the bottom end points, gives a family of tangles with all
`2 (n + m)` end points at the places `1, …, 2 (n + m)` of the bottom face, and renames the end
points of the two codes.  Half twists near the bottom face exchange two neighbouring end points
and add a crossing to the codes; after a word of half twists that sorts the end points, so that
every arc joins the places `2 j + 1` and `2 j + 2`, the family is closed up by small arcs below
the box to an isotopy of links, of which the closed-up codes are diagrams.  So the closed-up codes
have the same normalised bracket, for every such word, and the normalised brackets of the two
codes agree because these closures separate the combinations of crossingless pairings.

## Main definitions

* `TangleB.HasPlaces`: the places of the end points of the arcs of a tangle with all end points
  on the bottom face.
* `TangleB.IsSortedPlaces`: every arc joins the places `2 j + 1` and `2 j + 2`.

## Main results

* `TangleB.exists_bent_codes`: from an isotopy of even tangles to a family of tangles with all end
  points on the bottom face, with the renamed codes at its two ends.
* `TangleB.exists_twisted_family`: the half twists of a word, applied to such a family and to the
  codes of its two ends.
* `TangleB.closed_codes_of_sorted`: after a word that sorts the end points, the closed-up codes of
  the two ends are planar and have the same normalised bracket.
* `TangleB.RawPD.Presents.normalizedBracket_eq_of_isotopic`: the codes of the diagrams of isotopic
  even tangles have the same normalised bracket.
-/

open Set
open scoped ContDiff Manifold

namespace TangleB

variable {a b k l N : ℕ}

/-! ### The places of the end points -/

/-- The places of the end points of the arcs of a tangle with all end points on the bottom face:
the arc `i` starts at the place `ρ (i, false) + 1` and ends at the place `ρ (i, true) + 1` of
the bottom line. -/
def HasPlaces (T : TangleB N l) (ρ : Fin N × Bool → ℕ) : Prop :=
  ∀ i, T.arc i 0 = ((ρ (i, false) : ℝ) + 1, 0, 0) ∧ T.arc i 1 = ((ρ (i, true) : ℝ) + 1, 0, 0)

/-- A tangle collared at the bottom has places, all of them among the first `2 N`. -/
theorem IsBottomCollared.exists_hasPlaces {T : TangleB N l} {η ζ : ℝ}
    (hT : T.IsBottomCollared η ζ) : ∃ ρ : Fin N × Bool → ℕ, T.HasPlaces ρ ∧ ∀ x, ρ x < 2 * N := by
  obtain ⟨-, -, -, -, hends, -⟩ := hT
  choose p q hp hq h0 h1 using hends
  refine ⟨fun x => if x.2 then q x.1 else p x.1,
    fun i => ⟨by simpa using h0 i, by simpa using h1 i⟩, fun x => ?_⟩
  by_cases hx : x.2 <;> simp [hx, hp, hq]

/-- The places of the end points of the arcs of a tangle are pairwise different. -/
theorem HasPlaces.injective {T : TangleB N l} {ρ : Fin N × Bool → ℕ} (hρ : T.HasPlaces ρ) :
    Function.Injective ρ := by
  have key : ∀ x : Fin N × Bool, T.arc x.1 (if x.2 then 1 else 0) = ((ρ x : ℝ) + 1, 0, 0) := by
    rintro ⟨i, b⟩
    cases b
    · simpa using (hρ i).1
    · simpa using (hρ i).2
  have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
    intro b
    cases b <;> simp
  intro x y hxy
  have e : T.arc x.1 (if x.2 then 1 else 0) = T.arc y.1 (if y.2 then 1 else 0) := by
    rw [key, key, hxy]
  obtain ⟨h1, h2⟩ := T.arc_injective x.1 y.1 _ (hmem x.2) _ (hmem y.2) e
  have h3 : x.2 = y.2 := by
    rcases x with ⟨i, b⟩
    rcases y with ⟨i', b'⟩
    cases b <;> cases b' <;> simp_all
  exact Prod.ext h1 h3

/-- A half twist exchanges the two places at which it is made. -/
theorem IsTwistOf.hasPlaces {T T' : TangleB N l} {η ζ : ℝ} (hT : T.IsBottomCollared η ζ)
    {k : ℕ} (hk : k + 1 < 2 * N) {front : Bool} (h : T'.IsTwistOf T ζ k front)
    {ρ : Fin N × Bool → ℕ} (hρ : T.HasPlaces ρ) : T'.HasPlaces (swapPlace k ∘ ρ) := by
  have key : ∀ p : ℕ, (if (p : ℝ) + 1 = (k : ℝ) + 1 then (k : ℝ) + 2
      else if (p : ℝ) + 1 = (k : ℝ) + 2 then (k : ℝ) + 1 else (p : ℝ) + 1) =
      ((swapPlace k p : ℕ) : ℝ) + 1 := by
    intro p
    have c1 : (p : ℝ) + 1 = (k : ℝ) + 1 ↔ p = k :=
      ⟨fun e => by exact_mod_cast add_right_cancel e, fun e => by rw [e]⟩
    have c2 : (p : ℝ) + 1 = (k : ℝ) + 2 ↔ p = k + 1 := by
      constructor
      · intro e
        have : (p : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        exact_mod_cast this
      · rintro rfl
        push_cast
        ring
    unfold swapPlace
    by_cases h1 : p = k
    · rw [if_pos (c1.2 h1), if_pos h1]
      push_cast
      ring
    · rw [if_neg fun e => h1 (c1.1 e), if_neg h1]
      by_cases h2 : p = k + 1
      · rw [if_pos (c2.2 h2), if_pos h2]
      · rw [if_neg fun e => h2 (c2.1 e), if_neg h2]
  intro i
  have e0 := h.arc_end hT hk i 0 (Or.inl rfl)
  have e1 := h.arc_end hT hk i 1 (Or.inr rfl)
  rw [(hρ i).1] at e0
  rw [(hρ i).2] at e1
  simp only at e0 e1
  rw [key] at e0 e1
  exact ⟨e0, e1⟩

/-- The places of the ends of the arcs are sorted: every arc joins the places `2 j` and
`2 j + 1` for some `j`, counted from `0`. -/
def IsSortedPlaces (ρ : Fin N × Bool → ℕ) : Prop :=
  ∀ i, ∃ j : ℕ, (ρ (i, false) = 2 * j ∧ ρ (i, true) = 2 * j + 1) ∨
    (ρ (i, false) = 2 * j + 1 ∧ ρ (i, true) = 2 * j)

/-- A tangle with sorted places is sorted. -/
theorem HasPlaces.isSorted {T : TangleB N l} {ρ : Fin N × Bool → ℕ} (hρ : T.HasPlaces ρ)
    (hs : IsSortedPlaces ρ) : T.IsSorted := by
  intro i
  obtain ⟨j, ⟨h0, h1⟩ | ⟨h0, h1⟩⟩ := hs i
  · refine ⟨j, Or.inl ⟨?_, ?_⟩⟩
    · rw [(hρ i).1, h0]
      push_cast
      ring
    · rw [(hρ i).2, h1]
      push_cast
      ring
  · refine ⟨j, Or.inr ⟨?_, ?_⟩⟩
    · rw [(hρ i).1, h0]
      push_cast
      ring
    · rw [(hρ i).2, h1]
      push_cast
      ring

/-! ### Bending the strip -/

/-- A rescaling of the box keeps the arcs vertical near their end points. -/
theorem IsRescaling.hasVerticalEnds {T T' : TangleB k l} (h : T.IsRescaling T')
    (hv : T.HasVerticalEnds) : T'.HasVerticalEnds := by
  obtain ⟨f, g, hf, hg, -, -, -, -, harc, -⟩ := h
  intro i
  obtain ⟨ε, hε, hv⟩ := hv i
  refine ⟨ε, hε, fun t ht => ?_⟩
  obtain ⟨e1, e2⟩ := hv t ht
  have hT : HasDerivAt (T.arc i) (deriv (T.arc i) t) t :=
    ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt
  obtain ⟨hx, hy, hz⟩ := hasDerivAt_coords hT
  have hfx : HasDerivAt (fun s => f (T.arc i s).1)
      (deriv f (T.arc i t).1 * (deriv (T.arc i) t).1) t :=
    ((hf.1.differentiable (by simp) _).hasDerivAt).comp t hx
  have hgz : HasDerivAt (fun s => g (T.arc i s).2.2)
      (deriv g (T.arc i t).2.2 * (deriv (T.arc i) t).2.2) t :=
    ((hg.1.differentiable (by simp) _).hasDerivAt).comp t hz
  have hall : HasDerivAt (T'.arc i) (deriv f (T.arc i t).1 * (deriv (T.arc i) t).1,
      (deriv (T.arc i) t).2.1, deriv g (T.arc i t).2.2 * (deriv (T.arc i) t).2.2) t := by
    have e : T'.arc i = fun s => (f (T.arc i s).1, (T.arc i s).2.1, g (T.arc i s).2.2) :=
      funext fun s => harc i s
    rw [e]
    exact hfx.prodMk (hy.prodMk hgz)
  rw [hall.deriv]
  exact ⟨by rw [e1, mul_zero], e2⟩

/-- From an isotopy of even tangles to a family of tangles with all end points on the bottom
face, collared there: the two ends of the family carry the codes of the two tangles with the
end points renamed, and the two codes have the same directions at their end points. -/
theorem exists_bent_codes (m n : ℕ) {c : ℕ} (T T' : TangleB (n + m) c)
    (hT : T.IsEvenTangle m n) (hT' : T'.IsEvenTangle m n) (h : T.IsotopicB T')
    (P P' : RawPD (2 * n) (2 * m)) (o : P.Orientation) (o' : P'.Orientation)
    (hP : P.Presents o T) (hP' : P'.Presents o' T') (hc : 2 * n + 2 * m = 2 * (n + m)) :
    ∃ (B : ℝ → TangleB (n + m) c) (η ζ : ℝ), IsSmoothFamily B ∧ HasFixedEnds B ∧
      (∀ u, (B u).IsBottomCollared η ζ) ∧
      (P.reindex (RawPD.bendEquiv (2 * n) (2 * m) hc)).Presents
        (o.reindex (RawPD.bendEquiv (2 * n) (2 * m) hc)) (B 0) ∧
      (P'.reindex (RawPD.bendEquiv (2 * n) (2 * m) hc)).Presents
        (o'.reindex (RawPD.bendEquiv (2 * n) (2 * m) hc)) (B 1) ∧
      ∀ p, o.out (Sum.inr p) = o'.out (Sum.inr p) := by
  obtain ⟨T₁, hresc, F, hF, hE, hr0, hr1⟩ := h.exists_rescaling
  have hP0 : P.Presents o (F 0) := (hP.of_isRescaling hresc).of_isReparam hr0
  have hP1 : P'.Presents o' (F 1) := hP'.of_isReparam hr1.symm
  have hF1 : (F 1).IsEvenTangle m n := hr1.symm.isEvenTangle hT'
  have hends : ∀ e, (F 0).endPoint e = (F 1).endPoint e := by
    rintro ⟨i, b⟩
    cases b
    · exact ((hE 1 i).1).symm
    · exact ((hE 1 i).2).symm
  have hh01 : (F 0).height = (F 1).height := (hF.2.1 1).symm
  have hT₁ : T₁.IsEvenTangle m n := by
    refine ⟨?_, ?_, hresc.hasVerticalEnds hT.2.2⟩
    · rw [hr0.height_eq, hh01]
      exact hF1.1
    · rw [range_endPoint_congr hr0.height_eq hr0.carrier_eq, ← hF1.2.1]
      exact congrArg range (funext hends)
  have hF0 : (F 0).IsEvenTangle m n := hr0.isEvenTangle hT₁
  obtain ⟨G, hG, hGE, hG0, hG1, η, ζ, hcol⟩ := exists_isCollared_family hF hE hF0.2.2 hF1.2.2
  have e0 : G 0 = F 0 := hG0 0 le_rfl
  have e1 : G 1 = F 1 := hG1 1 le_rfl
  have hh0 : (G 0).height = 1 := by
    rw [e0]
    exact hF0.1
  have hh1 : (G 1).height = 1 := by
    rw [e1]
    exact hF1.1
  have hw1 : (G 1).width = (G 0).width := hG.1 1
  obtain ⟨ψ, B, ζ', hψ, hinj, hdet, hbot, htop, hbm, htm, hlt, hBs, hBE, hBc, harc, hcirc⟩ :=
    exists_bent_family (n := n) (m := m) rfl hG hGE hcol hh0 (by rw [e0]; exact hF0.2.1)
  refine ⟨B, η, ζ', hBs, hBE, hBc, ?_, ?_, ?_⟩
  · have hP0' : P.Presents o (G 0) := by
      rw [e0]
      exact hP0
    exact hP0'.of_bend hc ψ hψ (by rw [hh0]; exact hinj) (by rw [hh0]; exact hdet) hbot
      (by rw [hh0]; exact htop) hbm (by rw [hh0]; exact htm) (by rw [hh0]; exact hlt)
      (harc 0) (hcirc 0)
  · have hP1' : P'.Presents o' (G 1) := by
      rw [e1]
      exact hP1
    exact hP1'.of_bend hc ψ hψ (by rw [hh1, hw1]; exact hinj) (by rw [hh1, hw1]; exact hdet)
      (by rw [hw1]; exact hbot) (by rw [hh1, hw1]; exact htop) (by rw [hw1]; exact hbm)
      (by rw [hh1, hw1]; exact htm) (by rw [hh1, hw1]; exact hlt) (harc 1) (hcirc 1)
  · exact fun p => hP0.out_inr_eq hP1 hh01 hends p

/-! ### Half twists along a word -/

/-- One half twist applied to all members of a family collared at the bottom. -/
theorem exists_twist_family {B : ℝ → TangleB N l} (hB : IsSmoothFamily B) (hE : HasFixedEnds B)
    {η ζ : ℝ} (hc : ∀ u, (B u).IsBottomCollared η ζ) {k : ℕ} (hk : k + 1 < 2 * N) (front : Bool) :
    ∃ B' : ℝ → TangleB N l, IsSmoothFamily B' ∧ HasFixedEnds B' ∧
      ∀ u, (B' u).IsTwistOf (B u) ζ k front := by
  choose B' hB' using fun u => exists_isTwistOf (hc u) hk front
  exact ⟨B', IsTwistOf.isSmoothFamily hB hB', IsTwistOf.hasFixedEnds hE hB', hB'⟩

/-- The half twists of a word applied, one after the other, to a family collared at the bottom:
the new family is collared at the bottom, its places are those of the old one with the exchanges
of the word made, and its two ends carry the codes of the two ends of the old family with the
crossings of the word added. -/
theorem exists_twisted_family (w : List (ℕ × Bool)) :
    ∀ {B : ℝ → TangleB N l} (_ : IsSmoothFamily B) (_ : HasFixedEnds B) {η ζ : ℝ}
      (_ : ∀ u, (B u).IsBottomCollared η ζ) {ρ : Fin N × Bool → ℕ} (_ : (B 0).HasPlaces ρ)
      (X X' : Σ D : RawPD (2 * N) 0, D.Orientation) (_ : X.1.Presents X.2 (B 0))
      (_ : X'.1.Presents X'.2 (B 1)),
      ∃ (B' : ℝ → TangleB N l) (ζ' : ℝ), IsSmoothFamily B' ∧ HasFixedEnds B' ∧
        (∀ u, (B' u).IsBottomCollared η ζ') ∧ (B' 0).HasPlaces (wordPlaces (2 * N) w ρ) ∧
        (RawPD.swapLetters X w).1.Presents (RawPD.swapLetters X w).2 (B' 0) ∧
        (RawPD.swapLetters X' w).1.Presents (RawPD.swapLetters X' w).2 (B' 1) := by
  induction w with
  | nil =>
    intro B hB hE η ζ hc ρ hρ X X' hX hX'
    exact ⟨B, ζ, hB, hE, hc, hρ, hX, hX'⟩
  | cons x w ih =>
    intro B hB hE η ζ hc ρ hρ X X' hX hX'
    by_cases hk : x.1 + 1 < 2 * N
    · obtain ⟨B₁, hB₁, hE₁, ht⟩ := exists_twist_family hB hE hc hk x.2
      have hl : ∀ Y : Σ D : RawPD (2 * N) 0, D.Orientation,
          RawPD.swapLetter Y x = ⟨Y.1.swap x.1 hk x.2, Y.2.swap x.1 hk x.2⟩ := fun Y => dif_pos hk
      have hY : (RawPD.swapLetter X x).1.Presents (RawPD.swapLetter X x).2 (B₁ 0) := by
        rw [hl]
        exact hX.swap_of_isTwistOf (hc 0) hk (ht 0)
      have hY' : (RawPD.swapLetter X' x).1.Presents (RawPD.swapLetter X' x).2 (B₁ 1) := by
        rw [hl]
        exact hX'.swap_of_isTwistOf (hc 1) hk (ht 1)
      have key := ih hB₁ hE₁ (fun u => (ht u).isBottomCollared (hc u) hk)
        ((ht 0).hasPlaces (hc 0) hk hρ) (RawPD.swapLetter X x) (RawPD.swapLetter X' x) hY hY'
      have e : wordPlaces (2 * N) (x :: w) ρ = wordPlaces (2 * N) w (swapPlace x.1 ∘ ρ) := by
        simp [wordPlaces, hk]
      rw [e]
      exact key
    · have key := ih hB hE hc hρ X X' hX hX'
      have e : wordPlaces (2 * N) (x :: w) ρ = wordPlaces (2 * N) w ρ := by
        simp [wordPlaces, hk]
      have e1 : ∀ Y : Σ D : RawPD (2 * N) 0, D.Orientation,
          RawPD.swapLetters Y (x :: w) = RawPD.swapLetters Y w := by
        intro Y
        simp [RawPD.swapLetters, RawPD.swapLetter, hk]
      rw [e, e1, e1]
      exact key

/-! ### Closing up -/

/-- For a word after which the places are sorted, the closed-up codes of the two ends of a family
collared at the bottom are planar and have the same normalised bracket: the family, twisted along
the word and closed up by cups, is an isotopy of links, and the closed-up codes are diagrams of
its two ends. -/
theorem closed_codes_of_sorted {B : ℝ → TangleB N l} (hB : IsSmoothFamily B) (hE : HasFixedEnds B)
    {η ζ : ℝ} (hc : ∀ u, (B u).IsBottomCollared η ζ) {ρ : Fin N × Bool → ℕ}
    (hρ : (B 0).HasPlaces ρ) (X X' : Σ D : RawPD (2 * N) 0, D.Orientation)
    (hX : X.1.Presents X.2 (B 0)) (hX' : X'.1.Presents X'.2 (B 1)) (w : List (ℕ × Bool))
    (hs : IsSortedPlaces (wordPlaces (2 * N) w ρ)) :
    ∃ (h : ∀ j : Fin N,
        (RawPD.swapLetters X w).2.out (RawPD.cupPair (RawPD.swapLetters X w).1.numCrossings j).2 =
          !(RawPD.swapLetters X w).2.out (RawPD.cupPair (RawPD.swapLetters X w).1.numCrossings j).1)
      (h' : ∀ j : Fin N,
        (RawPD.swapLetters X' w).2.out (RawPD.cupPair (RawPD.swapLetters X' w).1.numCrossings j).2 =
          !(RawPD.swapLetters X' w).2.out
            (RawPD.cupPair (RawPD.swapLetters X' w).1.numCrossings j).1),
      (RawPD.swapLetters X w).1.closeCups.rawLinkCode.IsPlanar ∧
      (RawPD.swapLetters X' w).1.closeCups.rawLinkCode.IsPlanar ∧
      (RawPD.swapLetters X w).1.closeCups.normalizedBracket
          ((RawPD.swapLetters X w).2.closeCups h) =
        (RawPD.swapLetters X' w).1.closeCups.normalizedBracket
          ((RawPD.swapLetters X' w).2.closeCups h') := by
  obtain ⟨B', ζ', hB', hE', hc', hρ', hY, hY'⟩ := exists_twisted_family w hB hE hc hρ X X' hX hX'
  have hs0 : (B' 0).IsSorted := hρ'.isSorted hs
  have hρ1 : (B' 1).HasPlaces (wordPlaces (2 * N) w ρ) := fun i => by
    rw [(hE' 1 i).1, (hE' 1 i).2]
    exact hρ' i
  have hs1 : (B' 1).IsSorted := hρ1.isSorted hs
  obtain ⟨L, hL, hcl⟩ := exists_cupClosure_family hB' hE' hc' hs0
  obtain ⟨h, hp, hd⟩ := hY.isDiagramOf_closeCups (hc' 0) hs0 (hcl 0)
  obtain ⟨h', hp', hd'⟩ := hY'.isDiagramOf_closeCups (hc' 1) hs1 (hcl 1)
  have hiso : (L 0).IsotopicB (L 1) := ⟨L, hL, rfl, rfl⟩
  have hd1 := hd.of_isotopic hiso
  refine ⟨h, h', (RawPD.isPlanar_rawLinkCode_iff _).2 hp,
    (RawPD.isPlanar_rawLinkCode_iff _).2 hp', ?_⟩
  rw [RawPD.normalizedBracket_eq_single_invert_unnormalizedJones _ hp _ ⟨id, by decide⟩,
    RawPD.normalizedBracket_eq_single_invert_unnormalizedJones _ hp' _ ⟨id, by decide⟩,
    LinkPoly.unnormalizedJones_eq_of_jones_eq hd1 hd'
      fun _ => LinkPoly.jones_eq_of_isDiagramOf hd1 hd']

/-! ### The invariance of the normalised bracket -/

/-- The codes of the plane diagrams of two isotopic tangles with `2 n` bottom and `2 m` top end
points have the same normalised bracket. -/
theorem RawPD.Presents.normalizedBracket_eq_of_isotopic {m n c : ℕ} {T T' : TangleB (n + m) c}
    {P P' : RawPD (2 * n) (2 * m)} {o : P.Orientation} {o' : P'.Orientation}
    (hP : P.Presents o T) (hP' : P'.Presents o' T') (hT : T.IsEvenTangle m n)
    (hT' : T'.IsEvenTangle m n) (h : T.IsotopicB T') :
    P.normalizedBracket o = P'.normalizedBracket o' := by
  have hc : 2 * n + 2 * m = 2 * (n + m) := by ring
  obtain ⟨B, η, ζ, hB, hE, hcol, hX, hX', hends⟩ :=
    exists_bent_codes m n T T' hT hT' h P P' o o' hP hP' hc
  obtain ⟨ρ, hρ, hρM⟩ := (hcol 0).exists_hasPlaces
  have hρi := hρ.injective
  have hcard : Fintype.card (Fin (n + m) × Bool) = 2 * (n + m) := by
    simp [Fintype.card_prod, mul_comm]
  -- the sorted arrangement of the places
  let τ : Fin (n + m) × Bool → ℕ := fun x => 2 * (x.1 : ℕ) + if x.2 then 1 else 0
  have hτi : Function.Injective τ := by
    rintro ⟨i, b⟩ ⟨i', b'⟩ e
    have e' : 2 * (i : ℕ) + (if b then 1 else 0) = 2 * (i' : ℕ) + if b' then 1 else 0 := e
    cases b <;> cases b' <;> simp at e' <;> first
      | exact Prod.ext (Fin.ext (by omega)) rfl
      | omega
  have hτM : ∀ x, τ x < 2 * (n + m) := by
    rintro ⟨i, b⟩
    have := i.isLt
    show 2 * (i : ℕ) + (if b then 1 else 0) < 2 * (n + m)
    cases b
    · simp only [Bool.false_eq_true, if_false]
      omega
    · simp only [if_true]
      omega
  have hτs : IsSortedPlaces τ := fun i => ⟨i, Or.inl ⟨by simp [τ], by simp [τ]⟩⟩
  refine RawPD.normalizedBracket_eq_of_closures hc P P' o o' hends
    {w | IsSortedPlaces (wordPlaces (2 * (n + m)) w ρ)} ?_
    (exists_wordPlaces_eq hcard hρi hρM hτi hτM).choose ?_ ?_
  · obtain ⟨v, hv⟩ := exists_wordPlaces_eq hcard
      (wordPlaces_injective (RawPD.sweepWord (2 * (n + m))) hρi)
      (wordPlaces_lt (RawPD.sweepWord (2 * (n + m))) hρM) hτi hτM
    refine ⟨v, ?_⟩
    show IsSortedPlaces _
    rw [wordPlaces_append, hv]
    exact hτs
  · intro u
    show IsSortedPlaces _
    rw [wordPlaces_append, (exists_wordPlaces_eq hcard hρi hρM hτi hτM).choose_spec,
      wordPlaces_flatMap_pair]
    exact hτs
  · rintro w hw X X' rfl rfl
    exact closed_codes_of_sorted hB hE hcol hρ _ _ hX hX' w hw

end TangleB
