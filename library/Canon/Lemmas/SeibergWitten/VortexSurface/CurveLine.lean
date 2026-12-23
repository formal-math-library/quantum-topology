/-
Rigid solutions for moving one-forms whose curvature follows a curve.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Following
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Region.Curves
import Canon.Lemmas.SeibergWitten.VortexSurface.CurvatureFlux
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Rigid solutions that follow curves

On the product of the line with a closed three-manifold the Seiberg-Witten equations are perturbed
by an exact one-form that moves for a bounded time. Some means of the curvature say which curve a
solution follows. We collect what must be known of a rigid solution, and of the other solutions, in
order to find a term of the differential of monopole Floer homology.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.curvatureMeans`: means of the curvature.
* `FurtherProofs.MonopoleKnot.SliceDatum.velocityFlux`: the flux of the curvature through the
  velocity of the one-forms.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsCurveEnd`: the one-form at an end of a line.
* `FurtherProofs.MonopoleKnot.SliceDatum.CurveLine`: a rigid solution that follows a curve.
-/

open MeasureTheory MonopoleFloer Set
open SeibergWitten.VortexSurface

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable (D : SliceDatum) {Λ κ Q : Type*} {A : Λ → ℝ}

/-- The means of the curvature against the one-forms `η j`, with the weights `ρ j`. -/
def curvatureMeans (ρ : κ → Weight) (η : κ → D.Slice → Fin 3 → ℝ)
    (z : ℝ → MonopoleFloer.Field D.Slice) (j : κ) : ℝ :=
  curvatureMean D.isLocalFrameOn D.field (ρ j).1 (η j) z

/-- The flux of the curvature through the velocity of the one-forms with the primitives `ξ`. -/
def velocityFlux (ξ : ℝ → D.Slice → Fin 3 → ℝ) : (ℝ → MonopoleFloer.Field D.Slice) → ℝ :=
  curvatureFlux D.isLocalFrameOn D.field fun t y => deriv (fun t => ξ t y) t

/-- The pair `x` is the only stationary pair for the exact one-form with the primitive `ξ` that has
the label `l`, up to gauge transformations. -/
structure IsOnlyPair (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)) (l : GradedLabel A)
    (ξ : D.Slice → Fin 3 → ℝ) (x : MonopoleFloer.Field D.Slice) : Prop where
  mem : x ∈ lab l
  exists_eq {y : MonopoleFloer.Field D.Slice} {m : GradedLabel A} :
    IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) y → y ∈ lab m →
      m.label = l.label → ∃ g ∈ gaugeGroup D.Slice, gaugeField D.isLocalFrameOn D.field g y = x

/-- What is known of the exact one-form with the primitive `ξ`, at an end of a line. The monopoles
have labels up to the level `a`, and trajectories between the labels `l 0` and `l 1` follow the
curves. If the first Chern class is torsion, the value of monopoles with labels is at most `v`, and
that of reducible ones is at least `v'`. -/
structure IsCurveEnd (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))
    (l : Fin 2 → GradedLabel A) (ρ : κ → Weight) (η : κ → D.Slice → Fin 3 → ℝ) (x : Fin 2 → κ → ℝ)
    (c : Q → ℝ → κ → ℝ) (V : Set ((κ → ℝ) × (κ → ℝ))) (h a ε E v v' : ℝ)
    (ξ : D.Slice → Fin 3 → ℝ) : Prop where
  exists_isClusterLabelling : ∃ b, D.IsClusterLabelling lab
    (fun _ => exactForm D.isLocalFrameOn ξ) h (fun _ => b) a ε E
  followsCurves : D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V (fun _ => -1) E
    fun _ => exactPerturbation D.isLocalFrameOn ξ
  value_mem (hξ : IsTame D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ))
    {y : MonopoleFloer.Field D.Slice} : HasFlatConnection D.isLocalFrameOn D.field →
    IsStationary D.isLocalFrameOn D.field (exactPerturbation D.isLocalFrameOn ξ) y →
      ((∃ m, y ∈ lab m ∧ A m.label ≤ a) → (D.perturb hξ).value y 0 ≤ v) ∧
        (y.2 = 0 → v' ≤ (D.perturb hξ).value y 0)

theorem IsCurveEnd.mono {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ}
    {c : Q → ℝ → κ → ℝ} {V V' : Set ((κ → ℝ) × (κ → ℝ))} {h a ε E v v' : ℝ}
    {ξ : D.Slice → Fin 3 → ℝ} (H : D.IsCurveEnd lab l ρ η x c V h a ε E v v' ξ) (hV : V ⊆ V') :
    D.IsCurveEnd lab l ρ η x c V' h a ε E v v' ξ :=
  { H with followsCurves := H.followsCurves.mono hV }

/-- The exact one-forms with the primitives `ξ` lead to that with the primitive `ξ₁`.  A rigid
solution `z` for them follows the curve `c q`, and it is the only solution with the clock `k` in a
region about this curve.  The trajectories for these one-forms between pairs with the labels `l 0`
and `l 1` follow the curves, if their flux is near that of `z`.  The values of monopoles hardly
rise. -/
structure CurveLine (lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice))
    (l : Fin 2 → GradedLabel A) (ρ : κ → Weight) (η : κ → D.Slice → Fin 3 → ℝ) (x : Fin 2 → κ → ℝ)
    (c : Q → ℝ → κ → ℝ) (V : Set ((κ → ℝ) × (κ → ℝ))) (J : Finset κ)
    (r R E₀ h a ε E C v α v' : ℝ) (ξ₁ : D.Slice → Fin 3 → ℝ) (k : κ) (q : Q) where
  /-- The primitives. -/
  primitive : ℝ → D.Slice → Fin 3 → ℝ
  isSmooth : IsSmoothFunctionFamily primitive
  /-- The one-forms are at rest before minus this time and after it. -/
  time : ℝ
  nonneg : 0 ≤ time
  eq_left {t : ℝ} : t ≤ -time → primitive t = primitive (-time)
  eq_right {t : ℝ} : time ≤ t → primitive t = ξ₁
  isCurveEnd : D.IsCurveEnd lab l ρ η x c V h a ε E v v' (primitive (-time))
  /-- The early monopole. -/
  left : MonopoleFloer.Field D.Slice
  /-- The late monopole. -/
  right : MonopoleFloer.Field D.Slice
  /-- The rigid solution. -/
  path : ℝ → MonopoleFloer.Field D.Slice
  isRigidLine : D.IsRigidLine (fun t => exactForm D.isLocalFrameOn (primitive t)) (time + 22)
    (fun _ : Fin 1 => (ρ k).1) (fun _ => η k) left right path
  isOnlyPair_left : D.IsOnlyPair lab (l 0) (primitive (-time)) left
  isOnlyPair_right : D.IsOnlyPair lab (l 1) ξ₁ right
  mem (τ : ℝ) : (c q τ, D.curvatureMeans ρ η fun t => path (t + τ)) ∈ V
  integral_le (a b : ℝ) : a ≤ b →
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 path t) ^ 2 ≤ E₀
  followsCurves : D.FollowsCurves lab l (D.curvatureMeans ρ η) x c V
    (fun z => (D.velocityFlux primitive z - D.velocityFlux primitive path) ^ 2 - R ^ 2) E
    fun t => exactPerturbation D.isLocalFrameOn (primitive t)
  isOnlyIn {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    (Q : TameFamily D.isLocalFrameOn D.field H) : isRigidLine.IsOnlyIn Q fun z =>
      max (∑ j ∈ J, (D.curvatureMeans ρ η z j - c q 0 j) ^ 2 - r)
        ((D.velocityFlux primitive z - D.velocityFlux primitive path) ^ 2 - R ^ 2)
  add_integral_lt : HasFlatConnection D.isLocalFrameOn D.field →
    let u τ := fieldNorm D.frame 0 (timeDeriv 1 (fun τ => (primitive τ, 0)) τ)
    v + ∫ τ, u τ *
      (3 * u τ + fieldNorm D.frame 0 (exactForm D.isLocalFrameOn (primitive τ), 0) + C) < α

/-- A solution that follows a curve near `V` also follows it near a larger set. -/
def CurveLine.mono {D : SliceDatum} {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}
    {l : Fin 2 → GradedLabel A} {ρ : κ → Weight} {η : κ → D.Slice → Fin 3 → ℝ} {x : Fin 2 → κ → ℝ}
    {c : Q → ℝ → κ → ℝ} {V V' : Set ((κ → ℝ) × (κ → ℝ))} {J : Finset κ}
    {r R E₀ h a ε E C v α v' : ℝ} {ξ₁ : D.Slice → Fin 3 → ℝ} {k : κ} {q : Q}
    (L : D.CurveLine lab l ρ η x c V J r R E₀ h a ε E C v α v' ξ₁ k q) (hV : V ⊆ V') :
    D.CurveLine lab l ρ η x c V' J r R E₀ h a ε E C v α v' ξ₁ k q :=
  { L with
    isCurveEnd := L.isCurveEnd.mono hV
    mem := fun τ => hV (L.mem τ)
    followsCurves := L.followsCurves.mono hV }

end FurtherProofs.MonopoleKnot.SliceDatum
