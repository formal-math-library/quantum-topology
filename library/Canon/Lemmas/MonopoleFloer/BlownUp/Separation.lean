/-
Families of tame perturbations along paths of reducible pairs.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Obstruction

/-!
# Separation of reducible paths

On the boundary of the blow-up a trajectory is a path of one-forms with spinors.  Along it the
perturbations of a family see the one-forms of a path of variations through their values at the
reducible pairs, and the spinors through their derivatives there.  Families which vanish at the
reducible pairs see the spinors only.

## Main definitions

* `MonopoleFloer.AreSpinorsTurned`, `MonopoleFloer.AreFormsTangent`: what is known of a path of
  variations which is orthogonal to the perturbations.
* `FurtherProofs.MonopoleKnot.TameFamily.SeparatesReducible`: the families.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter SeibergWitten FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (z w : ℝ → Field Y)

/-- The spinors of the variations `w` are multiples of `i φ` for the spinors `φ` of `z`. -/
def AreSpinorsTurned : Prop :=
  ∀ t, ∃ l : ℝ, (w t).2 = fun y => l • spinorSMul (direction he u y) Complex.I ((z t).2 y)

/-- The one-forms of the variations `w` are tangent to the path of the one-forms of `z` modulo
gauge. -/
def AreFormsTangent : Prop :=
  ∀ t, ∃ (r : ℝ) (f : Y → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧
    (w t).1 = r • (timeDeriv 1 z t).1 + (orbitDirection he u (z t) f).1

end MonopoleFloer

namespace FurtherProofs.MonopoleKnot.TameFamily

open MonopoleFloer (IsSmoothFamily fieldNorm gaugeGroup gaugeField timeDeriv fieldInner
  fieldDerivative)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (Q : TameFamily he u E) (C : Set (MonopoleFloer.Field Y))
  {R R' : (ℝ → MonopoleFloer.Field Y) → (ℝ → MonopoleFloer.Field Y) → Prop}

/-- The perturbations *separate reducible paths* off `C` with the conclusion `R`.  Let `z` be a path
of pairs whose one-forms lead from one reducible pair of `C` to another, do not meet `C` and do not
come back to a gauge class.  Then `R z w` holds for each decaying path `w` of variations which is
orthogonal to the values of all perturbations at the one-forms of `z` and to their derivatives along
its spinors. -/
def SeparatesReducible
    (R : (ℝ → MonopoleFloer.Field Y) → (ℝ → MonopoleFloer.Field Y) → Prop) : Prop :=
  ∀ a b : Y → Fin 3 → ℝ, (a, 0) ∈ C → (b, 0) ∈ C → ∀ z w : ℝ → MonopoleFloer.Field Y,
    IsSmoothFamily z → IsSmoothFamily w → (∀ t, (z t).2 ≠ 0) → (∀ t, ((z t).1, 0) ∉ C) →
    TendsToField e atBot (fun t => ((z t).1, 0)) (a, 0) →
    TendsToField e atTop (fun t => ((z t).1, 0)) (b, 0) →
    (∃ K, ∀ t, fieldNorm e 0 (0, (z t).2) ≤ K) →
    (∀ s t, ∀ g ∈ gaugeGroup Y, ((z s).1, 0) = gaugeField he u g ((z t).1, 0) → s = t) →
    (∀ t f, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      (timeDeriv 1 z t).1 ≠ (orbitDirection he u (z t) f).1) →
    Integrable (fun t => fieldNorm e 0 (w t)) →
    (∀ ε, ∫ t, fieldInner e ((Q.map ε ((z t).1, 0)).1,
      (fieldDerivative (Q.map ε) ![(0, (z t).2)] ((z t).1, 0)).2) (w t) = 0) → R z w

variable {Q C}

/-- Weaker conclusions. -/
theorem SeparatesReducible.mono (h : Q.SeparatesReducible C R) (hR : ∀ z w, R z w → R' z w) :
    Q.SeparatesReducible C R' :=
  fun a b ha hb z w hz hw h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    hR z w (h a b ha hb z w hz hw h1 h2 h3 h4 h5 h6 h7 h8 h9)

end FurtherProofs.MonopoleKnot.TameFamily
