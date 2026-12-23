import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.PlanarPiece
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Stretches of a surface with a movie

A stretch of time has a movie when every drawing of its first slice leads to every drawing of its
last one by a movie. A time has an event move when, for all small windows about it, a horizontal
isotopy resting outside the window makes the window such a stretch.

## Main definitions

* `LinkCobordism.MovieBetween`, `LinkCobordism.IsWindowIsotopy`, `LinkCobordism.HasEventMove`.

## Main results

* `LinkCobordism.MovieBetween.trans`, `LinkCobordism.MovieBetween.of_isSliceFamily`,
  `LinkCobordism.MovieBetween.of_step`.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon

open LinkHomology

namespace LinkHomology.Movie

variable {L₀ L₁ : Link} {T : LinkCobordism L₀ L₁}

/-- Two movies, the second beginning with the last drawing of the first, follow one another. -/
theorem nonempty_append {D D' D'' : LinkDiagram} {L L' L'' : Link} {a b c : ℝ}
    {V : D.Drawing L} {W : D'.Drawing L'} {V' : D''.Drawing L''} (J : Movie T a V b W)
    (J' : Movie T b W c V') : Nonempty (Movie T a V c V') := by
  induction J' with
  | nil _ => exact ⟨J⟩
  | cons _ step lt hs hsw ih => exact (ih J).map fun K => K.cons step lt hs hsw

end LinkHomology.Movie

namespace LinkCobordism

variable {L₀ L₁ : Link} (T : LinkCobordism L₀ L₁)

/-- Any two drawings of the slices at the two times are joined by a movie of the surface. -/
def MovieBetween (a b : ℝ) : Prop :=
  ∀ (D : LinkDiagram) (L : Link) (V : D.Drawing L) (D' : LinkDiagram) (L' : Link)
    (V' : D'.Drawing L'), T.IsSliceAt a L → T.IsSliceAt b L' → Nonempty (Movie T a V b V')

/-- An isotopy of space-time from the identity that keeps all times and rests outside the
window. -/
structure IsWindowIsotopy (a b : ℝ) (F : ℝ → SpaceTime ≃ SpaceTime) : Prop where
  /-- The isotopy is smooth. -/
  contDiff : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => F q.1 q.2
  /-- So are the inverses. -/
  contDiff_symm : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (F q.1).symm q.2
  /-- It starts at the identity. -/
  map_zero : F 0 = Equiv.refl SpaceTime
  /-- The times are kept. -/
  snd_eq : ∀ s p, (F s p).2 = p.2
  /-- Nothing moves outside the window. -/
  eq_self : ∀ s p, p.2 ∉ Ioo a b → F s p = p

/-- Every small window about `t` has an isotopy after which it has a movie. -/
def HasEventMove (t : ℝ) : Prop :=
  ∀ ε > 0, ∃ (a b : ℝ) (F : ℝ → SpaceTime ≃ SpaceTime),
    t - ε < a ∧ a < t ∧ t < b ∧ b < t + ε ∧ IsWindowIsotopy a b F ∧
      ∀ T' : LinkCobordism L₀ L₁, T'.carrier = F 1 '' T.carrier →
        (∀ p u v, T.IsPositiveFrame p u v →
          T'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)) →
        T'.MovieBetween a b

namespace MovieBetween

variable {T} {a b c : ℝ}

/-- Stretches follow one another at a time whose slice has a drawing. -/
theorem trans (h : T.MovieBetween a b) (h' : T.MovieBetween b c) {D : LinkDiagram} {L : Link}
    (W : D.Drawing L) (hL : T.IsSliceAt b L) : T.MovieBetween a c :=
  fun _ _ V _ _ V' ha hc =>
    let ⟨J⟩ := h _ _ V _ _ W ha hL
    let ⟨J'⟩ := h' _ _ W _ _ V' hL hc
    J.nonempty_append J'

/-- Where the slices form a moving link in general position at all times a relabelling is a
movie. -/
theorem of_isSliceFamily {F : CurveFamily} (hF : T.IsSliceFamily a b F)
    (hgen : ∀ s, ∀ hs : s ∈ Icc (0 : ℝ) 1, (F.link hs).IsGeneric) : T.MovieBetween a b :=
  fun _ _ V _ _ V' ha hb =>
    let ⟨M, hM⟩ := hF.exists_isPlanarIsotopyPiece hgen ha hb V V'
    ⟨(Movie.nil V).cons (.relabel M) hF.1 hb hM⟩

/-- A swept step between two drawings, with stretches on either side of it, gives a movie. -/
theorem of_step {a' b' : ℝ} (h : T.MovieBetween a a') (h' : T.MovieBetween b' b) (hab : a' < b')
    {D D' : LinkDiagram} {L L' : Link} {V : D.Drawing L} {V' : D'.Drawing L'}
    (hL : T.IsSliceAt a' L) (hL' : T.IsSliceAt b' L') (step : MovieStep D D')
    (hstep : step.IsSweptOut T a' b' V V') : T.MovieBetween a b :=
  fun _ _ U _ _ U' ha hb =>
    let ⟨J⟩ := h _ _ U _ _ V ha hL
    let ⟨J'⟩ := h' _ _ V' _ _ U' hL' hb
    (J.cons step hab hL' hstep).nonempty_append J'

end MovieBetween

end LinkCobordism

end Canon
