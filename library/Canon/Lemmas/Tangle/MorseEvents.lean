/-
The events of a family of tangle diagrams in general position with respect to the height, what
a small window of the plane reads when the family passes an event, and slabs of the family
whose words keep their morphism.
-/
import Canon.Lemmas.Tangle.MorseWord
import Canon.Lemmas.Tangle.HeightEvents
import Canon.Lemmas.Tangle.Ribbon.Word

/-!
# Events of a family of diagrams with words

A generic one-parameter family of tangles is in Morse position (`TangleB.IsMorseAt`), so that
its diagram has a word in crossings, cups and caps (`TangleB.IsMorseWord`), at a dense set of
times. At the other times events happen: a cusp, a tangency or a triple point of the projection
(`TangleB.IsCuspEvent`, `TangleB.IsTangencyEvent`, `TangleB.IsTripleEvent`), a birth or death of
critical points of the height (`TangleB.IsBirthEvent`), a double point passing a critical point
(`TangleB.IsCrossCritEvent`), or two nodes at one height. This file says what a small window of
the plane reads near such a time.

* `TangleB.IsWordPairAt G e q w₁ w₂`: near the time `e` all small windows round the point `q` of
  the plane read one of the two words `w₁`, `w₂`.
* `TangleB.turnWord`, `TangleB.curlWord`: the words of a cap or cup, and of a cap or cup whose
  legs cross.
* `TangleB.IsProjImmersed T`: the projection of `T` has no cusp.
* `TangleB.IsBandStable G e 𝓜 p q`: near the time `e` the words of the slab between the heights
  `p` and `q` of the members in Morse position give one morphism of the ribbon category.
-/

open Set Filter Autonomous.WordCat
open scoped Topology

namespace TangleB

variable {a c : ℕ}

/-- Near the time `e` the family `G` reads one of the two words `w₁`, `w₂` in every small
window round the point `q` of the plane: for all abscissas `x₀ < q.1 < x₁` close to `q.1` there
is a bound such that for all heights `a' < q.2 < b'` within the bound, the levels of the window
`[x₀, x₁] × [a', b']` of `G e` other than the level of `q` are regular, and the window of `G u`
reads `w₁` or `w₂` for all `u ≠ e` close to `e` at which the family is in Morse position. -/
def IsWordPairAt (G : ℝ → TangleB a c) (e : ℝ) (q : ℝ × ℝ)
    (w₁ w₂ : List (Slab RibbonCat.sig)) : Prop :=
  ∃ ε > 0, ∀ x₀ x₁ : ℝ, q.1 - ε < x₀ → x₀ < q.1 → q.1 < x₁ → x₁ < q.1 + ε →
    ∃ δ > 0, ∀ a' b' : ℝ, q.2 - δ < a' → a' < q.2 → q.2 < b' → b' < q.2 + δ →
      (∀ z ∈ Icc a' b', z ≠ q.2 → ∃ l, (G e).IsLevelWord x₀ x₁ z l) ∧
      ∀ᶠ u in 𝓝[≠] e, IsMorseAt G u →
        (G u).IsWordIn x₀ x₁ a' b' [] w₁ ∨ (G u).IsWordIn x₀ x₁ a' b' [] w₂

/-- The word of a window that contains one cap of sign `s`, when `top` holds, or one cup of
sign `s`, and nothing else. -/
def turnWord (top s : Bool) : List (Slab RibbonCat.sig) :=
  if top then [⟨[], .cap s, []⟩] else [⟨[], .cup s, []⟩]

/-- The word of a window that contains a cap, when `top` holds, or a cup whose two legs cross
once, and nothing else: the crossing has the kind `(p, !s, s)`, and it lies below the cap and
above the cup. The legs of the cap of sign `s` and of the cap of sign `!s` with crossed legs
read the same word `[!s, s]` at the bottom of the window. -/
def curlWord (top p s : Bool) : List (Slab RibbonCat.sig) :=
  if top then [⟨[], .box (p, !s, s), []⟩, ⟨[], .cap (!s), []⟩]
  else [⟨[], .cup (!s), []⟩, ⟨[], .box (p, !s, s), []⟩]

/-- The projection of the tangle `T` to the plane is an immersion: the projected velocity
vanishes nowhere, so that the diagram has no cusp. -/
def IsProjImmersed (T : TangleB a c) : Prop :=
  ∀ j ∈ T.jets, proj j.2 ≠ 0

/-- Near the time `e` the slab between the heights `p` and `q` keeps its morphism: for any two
times `u`, `v` close to `e` at which the family `G` is in Morse position, the levels `p` and `q`
are regular in `G u` and in `G v` with the same sign words, the slab reads a word in `G u` with
the marks `𝓜 u` and a word in `G v` with the marks `𝓜 v`, and the two words give the same
morphism of the ribbon category. -/
def IsBandStable (G : ℝ → TangleB a c) (e : ℝ) (𝓜 : ℝ → List (Mark a c)) (p q : ℝ) : Prop :=
  ∃ ε > 0, ∀ u v : ℝ, |u - e| < ε → |v - e| < ε → IsMorseAt G u → IsMorseAt G v →
    ∃ (l l' : List Bool) (W W' : List (Slab RibbonCat.sig)) (hp : IsPath l W l')
      (hp' : IsPath l W' l'),
      (G u).IsLevelWord 0 (G u).width p l ∧ (G u).IsLevelWord 0 (G u).width q l' ∧
      (G v).IsLevelWord 0 (G v).width p l ∧ (G v).IsLevelWord 0 (G v).width q l' ∧
      (G u).IsWordIn 0 (G u).width p q (𝓜 u) W ∧ (G v).IsWordIn 0 (G v).width p q (𝓜 v) W' ∧
      RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp'

end TangleB
