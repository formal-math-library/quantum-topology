/-
Further unknowns and equations for linearised equations, given by functions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LiftedBorders
import Canon.Lemmas.SeibergWitten.VortexSurface.Mode

/-!
# Unknowns and equations given by functions

To compare the linearised Seiberg-Witten equations near vortices along a holomorphic curve with the
linearised equation of the curve, we add the same unknowns and equations to both. They are given by
functions on the product with values in the quaternions, which stand for one-forms.

## Main definitions

* `SeibergWitten.VortexSurface.FunctionBorder`: further unknowns and equations.
* `SeibergWitten.VortexSurface.FunctionBorder.lift`: operators with these unknowns and equations.
* `SeibergWitten.VortexSurface.timeSwitch`: a function that is one in an interval.
* `SeibergWitten.VortexSurface.translationBorder`: an equation that is positive on translations.
-/

open FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open scoped Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

/-- A smooth function that is one between `a` and `b` and zero before `a - 1` and after `b + 1`. -/
def timeSwitch (a b t : ℝ) : ℝ :=
  Real.smoothTransition (t - a + 1) * Real.smoothTransition (b + 1 - t)

/-- Further unknowns and equations that are given by functions on the product. -/
structure FunctionBorder (Y : Type*) where
  /-- The number of unknowns. -/
  m : ℕ
  /-- The number of equations. -/
  n : ℕ
  /-- The functions of the unknowns. -/
  unknown : Fin m → ℝ → Y → ℍ[ℝ]
  /-- The functions of the equations. -/
  equation : Fin n → ℝ → Y → ℍ[ℝ]

namespace FunctionBorder

variable {Y : Type*} (b c : FunctionBorder Y)

/-- The unknowns and equations of `b` and then those of `c`. -/
def append : FunctionBorder Y :=
  ⟨b.m + c.m, b.n + c.n, Fin.append b.unknown c.unknown, Fin.append b.equation c.equation⟩

/-- The functions of `b`, moved by the time `a`. -/
def move (a : ℝ) : FunctionBorder Y :=
  ⟨b.m, b.n, fun i t => b.unknown i (t - a), fun i t => b.equation i (t - a)⟩

/-- Each function of `b` is followed by its multiple by the vectors `v`. These are complex unknowns
and equations. -/
def double (v : Y → Fin 3 → ℝ) : FunctionBorder Y :=
  let f (i : Fin 2) (h : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
    if i = 0 then h t y else h t y * imQ (v y)
  ⟨b.m * 2, b.n * 2, fun i => f i.modNat (b.unknown i.divNat),
    fun i => f i.modNat (b.equation i.divNat)⟩

/-- The unknowns and equations with which the linearised equations stay real between the times `-s`
and `s`: those of `F` and `F'` stand where they become complex linear. -/
def before (F F' : FunctionBorder Y) (s s' : ℝ) : FunctionBorder Y :=
  (b.append (F.move (-s))).append (F'.move (-s'))

/-- The unknowns and equations with which the linearised equations are complex linear between the
times `-s'` and `s`: those of `F` and `F'` stand where they become real. -/
def after (F c F' : FunctionBorder Y) (s s' : ℝ) : FunctionBorder Y :=
  ((F.move s).append c).append (F'.move (-s'))

/-- The operator `S` with unknowns and equations for the functions of `b`, which are made vectors by
`κ` and linear forms by `π`, and with the matrix `X` between them. -/
def lift {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (S : E →L[ℝ] F) (κ : (ℝ → Y → ℍ[ℝ]) → F) (π : (ℝ → Y → ℍ[ℝ]) → E →L[ℝ] ℝ)
    (X : Matrix (Fin b.n) (Fin b.m) ℝ) : E × (Fin b.m → ℝ) →L[ℝ] F × (Fin b.n → ℝ) :=
  borderedBy S (fun i => κ (b.unknown i)) (fun j => π (b.equation j)) X

/-- The functions have their supports in `Ω` and in an interval of length `K`, and they are bounded
by `K` with their first derivatives. -/
def IsBounded [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) (Ω : Set (ℝ × Y)) (K : ℝ) : Prop :=
  ∀ h ∈ Set.range b.unknown ∪ Set.range b.equation, IsTestField Ω h ∧
    (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) ∧
    ∃ a, ∀ t y, h t y ≠ 0 → t ∈ Set.Icc a (a + K)

end FunctionBorder

/-- The equation that is positive on translations, for the weight `χ`. -/
def translationBorder {Y : Type*} (v : Y → Fin 3 → ℝ) (χ : ℝ → Y → ℝ) : FunctionBorder Y :=
  ⟨0, 1, Fin.elim0, fun _ t y => χ t y • imQ (v y)⟩

end SeibergWitten.VortexSurface
