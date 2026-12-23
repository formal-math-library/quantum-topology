import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut

/-!
# Stages of a sutured decomposition

A stage is reached from the first piece by demotions and by children along sheets all of whose
children are taut and have sutures, whose components meet the edge and whose rims are normal: off
the filled sutures
they have no trivial circle and no bigon with the sutures, circles parallel to filled sutures
are coherent with them, and these circles lie in bands about the filled sutures on which the sheet
climbs with the suture function. A demotion forgets some of
the sutures to be filled. A cancellation is a demotion of one suture beside which a disc crosses
the sutures in one point of it and one point of a suture that is not filled.

## Main definitions

* `Canon.Sutured.Piece.HasCoherentRim`, `Canon.Sutured.Piece.HasNormalRim`
* `Canon.Sutured.Piece.filledBand`, `Canon.Sutured.Piece.HasBandRim`
* `Canon.Sutured.IsStage`
* `Canon.Sutured.IsCancellation`
* `Canon.Sutured.HasClassOffFilled`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The map to the circle has a lift on the set. -/
def HasLiftOn {N : Type*} [TopologicalSpace N] (g : N → Circle) (S : Set N) : Prop :=
  ∃ θ : N → ℝ, ContinuousOn θ S ∧ ∀ x ∈ S, Circle.exp (θ x) = g x

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- `P'` is `P` with fewer sutures to fill. -/
def IsDemotion (P P' : Piece N) : Prop :=
  P'.height = P.height ∧ P'.sign = P.sign ∧ P'.filled ⊂ P.filled

/-- Each boundary circle of the sheet that is parallel to a filled suture runs as a copy of it
pushed into its part of the edge would: some annulus to a filled suture has `sign * Im φ < 0`
just off the circle. -/
def Piece.HasCoherentRim (P : Piece N) (φ : N → ℂ) : Prop :=
  ∀ x, P.IsParallelToFilled φ x → ∃ c : Circle × ℝ → N,
    ContinuousOn c (univ ×ˢ Icc 0 1) ∧ InjOn c (univ ×ˢ Icc 0 1) ∧
    MapsTo c (univ ×ˢ Icc 0 1) P.edge ∧
    c '' (univ ×ˢ {0}) = connectedComponentIn (P.rim φ) x ∧ (∀ θ, c (θ, 1) ∈ P.filled) ∧
    (∀ θ, ∀ s ∈ Ico (0 : ℝ) 1, P.sign (c (θ, s)) ≠ 0) ∧
    ∀ θ, ∀ᶠ s in 𝓝[>] (0 : ℝ), P.sign (c (θ, s)) * (φ (c (θ, s))).im < 0

/-- Off the filled sutures the boundary of the sheet has no trivial circle and no bigon with the
sutures, and its circles parallel to filled sutures are coherent with them. -/
def Piece.HasNormalRim (P : Piece N) (φ : N → ℂ) : Prop :=
  NoTrivialCircle (P.edge \ P.filled) (P.rim φ) ∧
    ¬ HasBigon (P.edge \ P.filled) (P.rim φ) (P.sutures \ P.filled) ∧ P.HasCoherentRim φ

/-- The points of the edge that are joined to a filled suture inside the band of width `δ`. -/
def Piece.filledBand (P : Piece N) (δ : ℝ) : Set N :=
  {y | ∃ x ∈ P.filled, y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x}

/-- On the band of width `δ` about each filled suture the sheet climbs as a function of the suture
function and is not one at the ends, and all circles parallel to filled sutures are there. -/
def Piece.HasBandRimOfWidth (P : Piece N) (φ : N → ℂ) (δ : ℝ) : Prop :=
  (∀ x ∈ P.filled, ∃ θ : ℝ → ℝ, MonotoneOn θ (Icc (-δ) δ) ∧ ContinuousOn θ (Icc (-δ) δ) ∧
      Circle.exp (θ (-δ)) ≠ 1 ∧ Circle.exp (θ δ) ≠ 1 ∧
      ∀ y ∈ connectedComponentIn {z ∈ P.edge | |P.sign z| ≤ δ} x,
        φ y = Circle.exp (θ (P.sign y))) ∧
    ∀ x, P.IsParallelToFilled φ x → x ∈ P.filledBand δ

/-- The rim runs in some bands about the filled sutures as parallels of them. -/
def Piece.HasBandRim (P : Piece N) (φ : N → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ P.HasBandRimOfWidth φ δ

/-- A piece reached from `P₀` by children along normal sheets with taut children, all of which
have sutures, and demotions. -/
inductive IsStage (P₀ : Piece N) : Piece N → Prop
  | refl : IsStage P₀ P₀
  | child {P P' : Piece N} {φ : N → ℂ} :
      IsStage P₀ P → P.IsSheet φ → P.MeetsEdge φ → P.HasNormalRim φ → P.HasBandRim φ →
        (∀ Q, P.IsChild φ Q → Q.IsTaut) → (∀ Q, P.IsChild φ Q → Q.sutures.Nonempty) →
        P.IsChild φ P' → IsStage P₀ P'
  | demote {P P' : Piece N} : IsStage P₀ P → IsDemotion P P' → IsStage P₀ P'

/-- Some class of the piece vanishes on the filled sutures without vanishing. -/
def HasClassOffFilled (P : Piece N) : Prop :=
  ∃ g : N → Circle, ContinuousOn g P.side ∧ HasLiftOn g P.filled ∧ ¬ HasLiftOn g P.side

/-- `P'` is `P` with one suture `a` no longer filled, and a smooth disc sheet of `P'` meets the
sutures in one point of `a` and one point of a suture that is not filled in `P`. -/
def IsCancellation (P P' : Piece N) : Prop :=
  IsDemotion P P' ∧ ∃ a b : N, P.filled = P'.filled ∪ connectedComponentIn P.sutures a ∧
    b ∈ P.sutures \ P.filled ∧ ∃ φ : N → ℂ, P'.IsSheet φ ∧
      Nonempty (P'.sheet φ ≃ₜ closedBall (0 : ℂ) 1) ∧ P'.rim φ ∩ P'.sutures = {a, b}

end Canon.Sutured

end
