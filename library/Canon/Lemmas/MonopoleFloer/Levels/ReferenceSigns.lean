/-
Signs of operators for the data of a family, seen from a reference.
-/
import Canon.Lemmas.MonopoleFloer.Levels.GreenData
import Canon.Lemmas.MonopoleFloer.Signs.GreenLines

/-!
# Signs seen from a reference

The operators over the cylinders for the data of a family have coherent signs for each datum.  We
compare these signs for different data along operators which lead from a limit that moves with the
data, the reference, to complex linear limits.

## Main definitions

* `FurtherProofs.MonopoleKnot.DataPath.IsMovingLimit`: limits which move continuously.
* `FurtherProofs.MonopoleKnot.DataPath.IsMovingOperator`: invertible operators between such
  limits.
* `FurtherProofs.MonopoleKnot.DataPath.IsReferenceSign`: **the signs of a reference** say how the
  coherent signs for different data fit together.
-/

open MeasureTheory UniformSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SliceDatum

variable (D : SliceDatum)

/-- Signs of operators over the cylinder, for all limits. -/
abbrev LimitSigns : Type :=
  D.Limit → D.Limit → BorderFunction D.spinc.pairs.jets (Lp PairSpace 2 D.metric.cylinder.volume)

/-- Signs of operators on paths of triples over the slice, for all limits. -/
abbrev PathSigns : Type :=
  D.Limit → D.Limit → BorderFunction (SquarePaths (Completion (SmoothSection D.pairs)))
    (SquarePaths (Completion (SmoothSection D.pairs)))

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) {W : Type*} [TopologicalSpace W]

/-- The limits `x w` of operators over the data `P.datum (s w)` move continuously. -/
def IsMovingLimit (s : W → V) (x : ∀ w, (P.datum (s w)).Limit) : Prop :=
  Continuous fun w => (P.sliceChange (s w) 0).arrowCongr (P.sliceChange (s w) 0) (x w).term

/-- The invertible operators `T w` on paths over the slices of the data `P.datum (s w)` lead from
the limits `x w` to the limits `y w`, and they move continuously. -/
structure IsMovingOperator (s : W → V) (x y : ∀ w, (P.datum (s w)).Limit) {m n : ℕ}
    (T : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (Completion (SmoothSection (P.datum (s w)).pairs)) × (Fin n → ℝ)) : Prop where
  continuous : Continuous fun w =>
    carried (pathEquiv (P.sliceChange (s w) 0)) (pathEquiv (P.sliceChange (s w) 0)) (T w)
  corner_mem (w : W) : corner (T w) ∈
    greenHull (-1) ((P.datum (s w)).green (x w).term) 0 ((y w).term - (x w).term)
  isInvertible (w : W) : (T w).IsInvertible

/-- **The signs of a reference.**  Operators lead from the limits `r w` to complex linear limits.
If they move from one parameter to another one, their coherent signs `ρ` and `ρ'` at these
parameters have the same product as `u` for `ρ` and `u` for `ρ'`. -/
structure IsReferenceSign (s : W → V) (r : ∀ w, (P.datum (s w)).Limit)
    (u : ∀ w, (P.datum (s w)).LimitSigns → ℤ) : Prop where
  mul_self {w : W} {ρ : (P.datum (s w)).LimitSigns} (hρ : (P.datum (s w)).IsLimitLine ρ) :
    u w ρ * u w ρ = 1
  mul_eq_mul {ℓ : unitInterval → W} (hℓ : Continuous ℓ)
    {y : ∀ v, (P.datum (s (ℓ v))).ComplexTerm}
    (hy : P.IsMovingLimit (fun v => s (ℓ v)) fun v => .inr (y v)) {m n : ℕ}
    {T : ∀ v, SquarePaths (Completion (SmoothSection (P.datum (s (ℓ v))).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum (s (ℓ v))).pairs)) ×
        (Fin n → ℝ)}
    (hT : P.IsMovingOperator (fun v => s (ℓ v)) (fun v => r (ℓ v)) (fun v => .inr (y v)) T)
    {ρ : (P.datum (s (ℓ 0))).LimitSigns} {ρ' : (P.datum (s (ℓ 1))).LimitSigns}
    (hρ : (P.datum (s (ℓ 0))).IsLimitLine ρ) (hρ' : (P.datum (s (ℓ 1))).IsLimitLine ρ')
    {τ : (P.datum (s (ℓ 0))).PathSigns} {τ' : (P.datum (s (ℓ 1))).PathSigns}
    (hτ : SliceDatum.IsPathLine (r (ℓ 0)).term ρ τ)
    (hτ' : SliceDatum.IsPathLine (r (ℓ 1)).term ρ' τ') :
      τ (r (ℓ 0)) (.inr (y 0)) (T 0) * τ' (r (ℓ 1)) (.inr (y 1)) (T 1) = u (ℓ 0) ρ * u (ℓ 1) ρ'

variable {P}

/-- **Signs of a reference** along a way. -/
theorem IsReferenceSign.comp {s : W → V} {r : ∀ w, (P.datum (s w)).Limit}
    {u : ∀ w, (P.datum (s w)).LimitSigns → ℤ} (hu : P.IsReferenceSign s r u) {W' : Type*}
    [TopologicalSpace W'] {ℓ : W' → W} (hℓ : Continuous ℓ) :
    P.IsReferenceSign (fun v => s (ℓ v)) (fun v => r (ℓ v)) fun v => u (ℓ v) :=
  ⟨fun hρ => hu.mul_self hρ, fun hℓ' _ hy _ _ _ hT _ _ hρ hρ' _ _ hτ hτ' =>
    hu.mul_eq_mul (hℓ.comp hℓ') hy hT hρ hρ' hτ hτ'⟩

end DataPath

end FurtherProofs.MonopoleKnot
