import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentShadow
import Canon.Other.Proofs.LinkHomology.Khovanov.Movie

/-!
# Sweeps of a far arc in stretches

A sweep of a far arc is a bend that falls into stretches in which the projection stays in general
position and stretches with one Reidemeister move over a small disc. In the moves the top of the
arc is the strand that slides: the crossings that appear, disappear or change places are crossings
of the top, and in a third move the kept corner is a crossing of the rest.

## Main definitions

* `Link.FarArc.IsTopCrossing`, `Link.FarArc.SlidesTop`;
* `Link.FarArc.IsRegularStretch`, `Link.FarArc.IsSlideStretch`, `Link.FarArc.IsCurlStretch`;
* `Link.FarArc.IsSweep`.
-/

noncomputable section

open Set
open Real (cos)
open scoped ContDiff Real

namespace Canon

open LinkHomology

namespace Link.FarArc

variable {L L' : Link} (F : L.FarArc) {D D' : LinkDiagram}

/-- The parameter of a link with the components of the arc's link lies on the top between `a` and
`b`. -/
def OnTop (a b : ℝ) (i : ℕ) (t : ℝ) : Prop :=
  i = F.component ∧ ∃ k : ℤ, t + k ∈ Ioo a b

/-- One of the strands of the crossing lies on the top. -/
def IsTopCrossing (a b : ℝ) (V : D.Drawing L') (c : Fin D.numCrossings) : Prop :=
  ∃ β, F.OnTop a b (V.strand (c, β)).1 (V.strand (c, β)).2

/-- The top is the strand that moves in the move: the crossings made are of the top, and of the
triangle the corners that the slide exchanges, the kept one being of the rest. -/
def SlidesTop (a b : ℝ) (V : D.Drawing L') {L'' : Link} (V' : D'.Drawing L'') :
    ReidemeisterMove D D' → Prop
  | .one _ => False
  | .two M => F.IsTopCrossing a b V' M.crossingA ∧ F.IsTopCrossing a b V' M.crossingB
  | .three M => F.IsTopCrossing a b V M.crossingA ∧ F.IsTopCrossing a b V M.crossingB ∧
      ¬F.IsTopCrossing a b V M.crossingC
  | .mirrorThree M =>
      let A : Fin D.numCrossings := M.crossingA
      let B : Fin D.numCrossings := M.crossingB
      let C : Fin D.numCrossings := M.crossingC
      F.IsTopCrossing a b V A ∧ F.IsTopCrossing a b V B ∧ ¬F.IsTopCrossing a b V C

/-- The curl crosses itself on the top and its loop holds the parameter `t` of the arc. -/
def CurlsAt (a b t : ℝ) {L'' : Link} (V' : D'.Drawing L'')
    (M : ReidemeisterOneData D D') : Prop :=
  F.IsTopCrossing a b V' M.crossing ∧
    ∃ i : Fin L''.numComponents, (i : ℕ) = F.component ∧
      V'.LiesOn (.inl (M.crossing, M.s)) (i, t)

variable {F} {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ}

/-- The link at a time of a bend. -/
def IsBend.stage (h : F.IsBend β θ d) (s : ℝ) : Link :=
  F.bentLink (θ s) (d s) (h.contDiff_apply s) (h.fits s)

/-- A stretch of time in which the projection stays in general position. -/
def IsRegularStretch (F : L.FarArc) (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) (c c' : ℝ) : Prop :=
  ∀ s ∈ Icc c c', F.IsClear fun x => cos (θ s) + d s x

/-- A stretch of time in which the angle rests and only points over a small disc move, whose
drawn ends, seen with the bend or with the opposite angle as `σ` says, differ as `P` says. -/
def IsDrawnStretch (h : F.IsBend β θ d) (c c' : ℝ) (σ : Bool)
    (P : ∀ {D D' : LinkDiagram} {K K' : Link}, D.Drawing K → D'.Drawing K' → Set (ℝ × ℝ) → Prop) :
    Prop :=
  (∀ s ∈ Icc c c', θ s = π / 2) ∧
  ∃ (q : ℝ × ℝ) (r : ℝ), 0 < r ∧
    (∀ s ∈ Icc c c', ∀ i t, F.bentCurve (θ s) (d s) i t = F.bentCurve (θ c) (d c) i t ∨
      (h.stage s).shadow i t ∈ openRoundDisc q r ∧ (h.stage c).shadow i t ∈ openRoundDisc q r) ∧
    (∀ i, ∃ t, (h.stage c).shadow i t ∉ closure (openRoundDisc q r)) ∧
    ∃ (D D' : LinkDiagram) (V : D.Drawing ((cond σ h.neg.stage h.stage) c))
      (V' : D'.Drawing ((cond σ h.neg.stage h.stage) c')), P V V' (openRoundDisc q r)

/-- A stretch with a second or third move in which the top slides, in the strip over the ball. -/
def IsSlideStretch (a b : ℝ) (h : F.IsBend β θ d) (c c' : ℝ) : Prop :=
  ∃ σ, F.IsDrawnStretch h c c' σ fun V V' U => (∀ p ∈ U, |p.1| < F.radius) ∧
    ((∃ m, m.IsDrawnOver V V' U ∧ F.SlidesTop a b V V' m) ∨
      ∃ m, m.IsDrawnOver V' V U ∧ F.SlidesTop a b V' V m)

/-- A stretch in which the turn at the parameter `t` makes a curl off the strip over the ball, or,
with `back`, loses one. -/
def IsCurlStretch (a b : ℝ) (h : F.IsBend β θ d) (c c' t : ℝ) (back : Bool) : Prop :=
  F.IsDrawnStretch h c c' false fun {_ _ _ _} V V' U => (∀ p ∈ U, F.radius < |p.1|) ∧
    if back then ∃ M, (ReidemeisterMove.one M).IsDrawnOver V' V U ∧ F.CurlsAt a b t V M
    else ∃ M, (ReidemeisterMove.one M).IsDrawnOver V V' U ∧ F.CurlsAt a b t V' M

/-- A sweep: a bend to the opposite place that falls into finitely many stretches, in general
position at the times between: a curl made at one turn, slides of the top at a right angle, and
that curl undone at the other turn, with regular stretches between. -/
def IsSweep (F : L.FarArc) (a b : ℝ) (θ : ℝ → ℝ) (d : ℝ → ℝ → ℝ) : Prop :=
  ∃ h : F.IsBend π θ d, ∃ (n k₀ k₁ : ℕ) (c : ℕ → ℝ) (t₀ t₁ : ℝ),
    c 0 = 0 ∧ c n = 1 ∧ k₀ < k₁ ∧ k₁ < n ∧ (t₀ = a ∧ t₁ = b ∨ t₀ = b ∧ t₁ = a) ∧
    (∀ k ≤ n, F.IsClear fun x => cos (θ (c k)) + d (c k) x) ∧ (∀ k < n, c k < c (k + 1)) ∧
    F.IsCurlStretch a b h (c k₀) (c (k₀ + 1)) t₀ false ∧
    F.IsCurlStretch a b h (c k₁) (c (k₁ + 1)) t₁ true ∧
    (∀ s ∈ Icc (c k₀) (c (k₁ + 1)), θ s = π / 2) ∧
    ∀ k < n, k ≠ k₀ → k ≠ k₁ → F.IsRegularStretch θ d (c k) (c (k + 1)) ∨
      k₀ < k ∧ k < k₁ ∧ F.IsSlideStretch a b h (c k) (c (k + 1))

end Link.FarArc

end Canon

end
