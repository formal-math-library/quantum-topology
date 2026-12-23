/-
Holomorphic families of covers by model curves, and their parameters.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Curve
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarFunctions
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Families of covers by model curves

Besides its own cover a model curve carries nearby ones, with moved poles.  A family of these,
with parameters in a normed space `V` and holomorphic in all variables on the core, is a
`CoverDiscs.IsCoverFamily`.  The parameters that a member of the family would have as a model
cover are contour integrals on the collars, `CoverDiscs.contourParam`: the critical values, the
two power sums of the values at a node, and the values at the marks.

## Main definitions

* `CoverDiscs.coreValue`, `CoverDiscs.IsCoverFamily`.
* `CoverDiscs.collarValue`, `CoverDiscs.contourParam`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} (F : CoverDiscs C) {V : Type}

open scoped Classical in
/-- A function on model curves read on the normalisation of `C`: `0` off the core and at
parameters too large for a model curve. -/
def coreValue
    (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (q : Param F.crit C.nodes n × V) (x : C.carrier) : ℂ :=
  if h : ‖q.1‖ < 1 / 8 ∧ x ∈ F.core then G q h.1 (F.ofCore q.1 h.1 ⟨x, h.2⟩) else 0

/-- The reading of a core value in the coordinate of the model at a cut, near the circle of radius
`3 / 2`. -/
def collarValue (H : Param F.crit C.nodes n × V → C.carrier → ℂ) (s : Cut F.crit C.nodes)
    (q : Param F.crit C.nodes n × V) (u : ℂ) : ℂ :=
  H q ((F.coord (.inl s)).symm (fromPiece q.1 s u))

/-- The parameters at which the model cover has the critical values, values at nodes and values at
marks of a member of a family with core values `H`, by contour integrals. -/
def contourParam (f : C.carrier → ℂ) (r : ℂ) (H : Param F.crit C.nodes n × V → C.carrier → ℂ)
    (q : Param F.crit C.nodes n × V) : Param F.crit C.nodes n :=
  (fun j =>
      ((2 * Real.pi * Complex.I)⁻¹ * (∮ u in C(0, 3 / 2),
        F.collarValue H (.inl j) q u * deriv (deriv (F.collarValue H (.inl j) q)) u /
          deriv (F.collarValue H (.inl j) q) u) - f (F.center (.inl (.inl j)))) / r ^ 2,
    fun k =>
      let S : ℕ → ℂ := fun m => (2 * Real.pi * Complex.I)⁻¹ *
        ((∮ u in C(0, 3 / 2), F.collarValue H (.inr (k, false)) q u ^ m *
            deriv (fun z => z * deriv (F.collarValue H (.inr (k, false)) q) z) u /
              (u * deriv (F.collarValue H (.inr (k, false)) q) u)) +
          ∮ u in C(0, 3 / 2), F.collarValue H (.inr (k, true)) q u ^ m *
            deriv (fun z => z * deriv (F.collarValue H (.inr (k, true)) q) z) u /
              (u * deriv (F.collarValue H (.inr (k, true)) q) u))
      ((S 1 / 2 - f (F.center (.inl (.inr (k, false))))) / r,
        (2 * S 2 - S 1 ^ 2) / (16 * r ^ 2)),
    fun i => (H q ((F.coord (.inr i)).symm (q.1.2.2 i)) - f (F.center (.inr i))) / r)

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- A family of covers by the model curves, holomorphic in all variables on the core: for the
parameters in `O` the function `G q` has at most simple poles at the moved points `pole p q.2`, is
the cover of the model curve when `q.2 = 0`, and its derivative in `q.2` at the origin is
injective. -/
structure IsCoverFamily (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ)
    (pole : P → V → C.carrier)
    (G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ)
    (O : Set (Param F.crit C.nodes n × V)) : Prop where
  isOpen : IsOpen O
  zero_mem : (0 : Param F.crit C.nodes n × V) ∈ O
  norm_lt : ∀ q ∈ O, ‖q.1‖ < 1 / 8
  /-- The poles start at `P` and stay apart, off all discs. -/
  pole_zero : ∀ p, pole p 0 = p
  pole_continuousAt : ∀ p, ContinuousAt (pole p) 0
  pole_injective : ∀ q ∈ O, Injective fun p => pole p q.2
  pole_notMem : ∀ q ∈ O, ∀ p s, pole p q.2 ∉ (F.coord s).symm '' closedBall 0 2
  /-- The members are functions on the curves with at most simple poles at the moved points. -/
  mem_polar : ∀ q ∈ O, ∀ (hq : ‖q.1‖ < 1 / 8) (hp : ∀ p, pole p q.2 ∈ F.core),
    G q hq ∈ polarFunctions (F.node q.1 hq)
      fun p => F.ofCore q.1 hq ⟨pole p q.2, hp p⟩
  /-- At the origin of `V` the member is the cover of the model curve. -/
  apply_zero : ∀ w, (w, (0 : V)) ∈ O → ∀ hw, G (w, 0) hw = F.coverFun f r w hw
  /-- Holomorphy in all variables off the poles. -/
  differentiableAt : ∀ q ∈ O, ∀ x ∈ F.core, (∀ p, pole p q.2 ≠ x) →
    DifferentiableAt ℂ (fun a : (Param F.crit C.nodes n × V) × ℂ =>
      F.coreValue G a.1 ((chartAt ℂ x).symm a.2)) (q, chartAt ℂ x x)
  /-- The poles move holomorphically, and near each the member is a holomorphic function divided
  by the distance from it. -/
  numerator : ∀ p : P, DifferentiableAt ℂ (fun v => chartAt ℂ (p : C.carrier) (pole p v)) 0 ∧
    ∃ N : (Param F.crit C.nodes n × V) × ℂ → ℂ,
      (∀ᶠ a in 𝓝 ((0 : Param F.crit C.nodes n × V), chartAt ℂ (p : C.carrier) p),
        DifferentiableAt ℂ N a) ∧
      ∀ᶠ a in 𝓝 ((0 : Param F.crit C.nodes n × V), chartAt ℂ (p : C.carrier) p),
        a.2 ≠ chartAt ℂ (p : C.carrier) (pole p a.1.2) →
          F.coreValue G a.1 ((chartAt ℂ (p : C.carrier)).symm a.2) =
            N a / (a.2 - chartAt ℂ (p : C.carrier) (pole p a.1.2))
  /-- No direction in `V` fixes the function to first order. -/
  separate : ∀ v, (∀ x ∈ F.core, x ∉ P → fderiv ℂ (fun v => F.coreValue G (0, v) x) 0 v = 0) →
    v = 0

variable {F}

/-- At the origin the values on the core are those of the cover. -/
theorem IsCoverFamily.coreValue_zero {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ}
    {pole : P → V → C.carrier}
    {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
    {O : Set (Param F.crit C.nodes n × V)} (hG : F.IsCoverFamily f P r pole G O) {x : C.carrier}
    (hx : x ∈ F.core) : F.coreValue G 0 x = f x := by
  have hw : ‖(0 : Param F.crit C.nodes n × V).1‖ < 1 / 8 := hG.norm_lt 0 hG.zero_mem
  rw [coreValue, dif_pos ⟨hw, hx⟩]
  exact congrFun (hG.apply_zero 0 hG.zero_mem hw) _

end StableMappingClass.Moduli.CoverDiscs
