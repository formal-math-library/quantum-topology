/-
Exact lines of a plug that pass a page outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LabelSet
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClocks
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RigidLines
import Canon.Lemmas.SeibergWitten.VortexEnd.RigidSurface

/-!
# Exact lines that pass a page

The Seiberg-Witten equations for a large multiple of the field of a plug have solutions on the
product with the line that follow a whole page outside the plug. They lead from a generator to the
same generator with one point more of the short orbit.

## Main definitions

* `SeibergWitten.HeegaardPlug.PlugField.IsPageLine`: the solutions.
* `SeibergWitten.HeegaardPlug.AlignedField.RigidSurface.IsPage`: the rigid surface of the lines of a
  generator and a page.
-/

open HeegaardFloer Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot (IsFlowOn)
open SeibergWitten.LargeField (alphaPart)
open SeibergWitten.MovingPath (gradientForm)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin' : Set (S × ℝ)} {T L : ℝ}

/-- The path `z` is a solution for `r` times the field `v`, with an energy of at most `D * r`. It is
near the generator `[x, k]` before the time `-R`, and near `[x, k + 1]` after the time `R`. At some
time its spinor is small at a point outside the plug and off the short orbit, near the page `3`. -/
structure PlugField.IsPageLine (F : PlugField o ι a b c thin T L)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : M) → TangentSpace (𝓡 3) y) (v : M → Fin 3 → ℝ) (ε D R r : ℝ)
    (x : SymmetricProductSpace S g) (k : ℕ) (z : ℝ → MonopoleFloer.Field M) : Prop where
  isFlowOn : IsFlowOn he u (fun _ _ => (r • v, 0)) univ z
  integral_le {s t : ℝ} : s ≤ t →
    ∫ t in s..t, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 z t) ^ 2 ≤ D * r
  mem_left {t : ℝ} : t < -R → z t ∈ F.labelSet (direction he u) ε r x k
  mem_right {t : ℝ} : R < t → z t ∈ F.labelSet (direction he u) ε r x (k + 1)
  exists_small : ∃ t, ∃ y ∈ F.slab (11 / 4) (13 / 4), ε ≤ ‖F.winding y‖ ∧
    ‖alphaPart (F.field y) (direction he u y) ((√r)⁻¹ • (z t).2 y)‖ ^ 2 < 3 / 4

variable {w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η δ₁ η₁ : ℝ} {C : ℕ → ℝ}
  {u : (y : M) → TangentSpace (𝓡 3) y} {G : ExactField o} {x : SymmetricProductSpace S g} {k : ℕ}
  {F' : PlugField o ι a b c thin' T L} {X : F'.PageDisc} {O : Set (ℝ × M)}

/-- The rigid surface `R` belongs to the generator `x` and the page in the middle of the disc `X`.
The field does not move, and it leads the lines `x'` to the handles. The clocks are the first two of
`Z`. -/
structure AlignedField.RigidSurface.IsPage
    (R : N.RigidSurface K κ ℓ C η (fun _ => x) u G G x k (k + 1) 2 δ₁ η₁ (some X.time))
    (x' : Fin g ⊕ Fin g → ℝ) (Z : X.Clocks O) : Prop where
  field_eq : R.field = fun _ => G
  curve_eq : R.curve = fun j => (N.guide j fun _ => x' j).curve
  weight_eq : R.weight = fun i => (Z.weight i.castSucc).1
  test_eq : R.test = fun i => gradientForm N.frame (Z.factor i.castSucc) Z.primitive
  isRigidSurface : R.still.IsRigidSurface R.cutoff R.unit (fun _ : Unit => R.tube) (fun _ => k)
    (fun _ => k) (fun _ => k + 1) (fun _ => F.short.rotation 0) R.ends
    (N.surfaceWith (fun _ => x) R.curve (some X.time)) R.σ R.weight R.test

end SeibergWitten.HeegaardPlug
