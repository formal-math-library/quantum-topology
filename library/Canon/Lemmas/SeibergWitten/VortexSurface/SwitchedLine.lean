/-
The linearised monopole equations over a cylinder, made complex linear at some times.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.LinearParts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.ComplexStructures
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.SliceParts
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedHessian
import Canon.Lemmas.SeibergWitten.VortexSurface.FunctionBorder

/-!
# Linearised monopole equations which are switched to complex linear ones

The linearised monopole equations over a cylinder are given by terms of order zero over the slice
which depend on the time.  To compare their signs with those of holomorphic curves, we replace these
terms by their complex linear parts at some times, and we add unknowns and equations.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.deformedTerm`: the complex linear part of a term.
* `FurtherProofs.MonopoleKnot.SliceDatum.deformedPath`: terms which are made complex linear.
* `FurtherProofs.MonopoleKnot.SliceDatum.borderedLine`: operators with unknowns and equations.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.isLinearTerm_deformedTerm`
-/

open scoped Manifold ContDiff Quaternion BoundedContinuousFunction RealInnerProductSpace
open Manifold MeasureTheory UniformSpace WithLp

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  {F : MetricBundle T V} {F' : MetricBundle T V'}

/-- The projection to the second part of a sum, on smooth sections. -/
private theorem exists_prodTerm_coe (v : SmoothSection (F.prod F')) :
    ∃ w : SmoothSection (F.prod F'), prodTerm F F' (0, .id ℝ _) v = w ∧
      ∀ y, w y = toLp 2 (0, (v y).snd) := by
  refine ⟨(isParallel_lpInr (F := F) (F' := F')).mapSections
    ((isParallel_sndL (F := F) (F' := F')).mapSections v), ?_, fun y => rfl⟩
  rw [← ContinuousLinearMap.completion_apply_coe, ← ContinuousLinearMap.completion_apply_coe]
  exact (congrArg (fun z : Completion (SmoothSection (F.prod F')) => z + _)
    (map_zero (isParallel_lpInl (F := F) (F' := F')).mapSections.completion)).trans (zero_add _)

end FurtherProofs.InstantonKnot.MetricBundle

namespace FurtherProofs.MonopoleKnot.SliceDatum

open InstantonKnot InstantonKnot.MetricBundle SeibergWitten.VortexSurface

variable {D : SliceDatum} {G : D.Slice → WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ) →L[ℝ]
  WithLp 2 (ℝ × PiLp 2 fun _ : Fin 3 => ℝ)}
  (hG : IsComplexField D.pairs slicePairSymbol (structureOf G))

private theorem exists_isLinearTerm :
    ∃ b, hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol b :=
  have ⟨b, hb, _⟩ := hG.exists_isLinearTerm D.isParallelSymbol_slicePairSymbol inner_slicePairSymbol
    slicePairSymbol_slicePairSymbol
  ⟨b, hb⟩

variable (D) in
/-- The projection to the spinors. -/
def spinorTerm : D.ZeroTerm := prodTerm D.metric.sliceForms D.spinors (0, .id ℝ _)

theorem exists_spinorTerm_coe (v : SmoothSection D.pairs) : ∃ w : SmoothSection D.pairs,
    D.spinorTerm v = w ∧ ∀ y, w y = toLp 2 (0, (v y).snd) := by
  have h := exists_prodTerm_coe (F := D.metric.sliceForms) (F' := D.spinors) v
  exact h

/-- The term of the complex linear part of the operator over the slice with the term `β`, from which
`δ` is subtracted on spinors. -/
def deformedTerm (δ : ℝ) (β : D.ZeroTerm) : D.ZeroTerm :=
  hG.linearPart (exists_isLinearTerm hG).choose β - δ • D.spinorTerm

theorem isLinearTerm_deformedTerm (δ : ℝ) (β : D.ZeroTerm) :
    hG.IsLinearTerm D.isParallelSymbol_slicePairSymbol (deformedTerm hG δ β) := by
  refine (hG.isLinearTerm_linearPart (exists_isLinearTerm hG).choose_spec β).sub fun v => ?_
  have h2 : D.spinorTerm (hG.sections v) = hG.term (D.spinorTerm v) := by
    obtain ⟨w, hw, hw'⟩ := exists_spinorTerm_coe v
    obtain ⟨w', hw₁, hw₁'⟩ := exists_spinorTerm_coe (hG.sections v)
    rw [hw, hw₁, hG.term_coe]
    refine congrArg _ (DFunLike.ext _ _ fun y => (hw₁' y).trans ?_)
    have h3 : structureOf G y (toLp 2 (0, (v y).snd)) = toLp 2 (0, (structureOf G y (v y)).snd) :=
      ofLp_injective 2 (Prod.ext (map_zero (G y)) rfl)
    exact h3.symm.trans (congrArg (structureOf G y) (hw' y)).symm
  exact (congrArg (δ • ·) h2).trans (map_smul hG.term δ _).symm

theorem lipschitzWith_deformedTerm (δ : ℝ) : LipschitzWith 1 (deformedTerm hG δ) :=
  .of_dist_le_mul fun β β' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, deformedTerm, deformedTerm,
      sub_sub_sub_cancel_right]
    exact hG.norm_linearPart_sub_le β β'

open Classical in
/-- The terms `B`, made complex linear at the times at which the function `θ` is one. -/
def deformedPath (δ : ℝ) (θ : ℝ → ℝ) (B : ℝ →ᵇ D.ZeroTerm) : ℝ →ᵇ D.ZeroTerm :=
  if h : ∃ f : ℝ →ᵇ ℝ, ⇑f = θ then
    B + h.choose • (B.comp _ (lipschitzWith_deformedTerm hG δ) - B)
  else B

theorem deformedPath_apply {δ C : ℝ} {θ : ℝ → ℝ} (hθ : Continuous θ) (hC : ∀ t, |θ t| ≤ C)
    (B : ℝ →ᵇ D.ZeroTerm) (t : ℝ) :
    deformedPath hG δ θ B t = B t + θ t • (deformedTerm hG δ (B t) - B t) := by
  have h : ∃ f : ℝ →ᵇ ℝ, ⇑f = θ := ⟨.ofNormedAddCommGroup θ hθ C hC, rfl⟩
  rw [deformedPath, dif_pos h]
  exact congrArg (fun f => B t + f t • (deformedTerm hG δ (B t) - B t)) h.choose_spec

variable (D)

/-- A variation given by quaternions, as a field over the cylinder. -/
def quaternionPath (V : ℝ → D.Slice → SpinorPair) : ℝ × D.Slice → PairSpace :=
  D.pathEquiv (fun t => (extendedSection.symm (V t)).1, fun t => (extendedSection.symm (V t)).2)

open Classical in
/-- A square integrable variation given by quaternions, as a field over the cylinder. -/
def quaternionLp (V : ℝ → D.Slice → SpinorPair) : Lp PairSpace 2 D.metric.cylinder.volume :=
  if h : MemLp (D.quaternionPath V) 2 D.metric.cylinder.volume then h.toLp else 0

/-- The operator over the cylinder with the slice terms `b`, with the further unknowns `u`, and with
further equations which are products with `w`. -/
def borderedLine (b : ℝ →ᵇ D.ZeroTerm) {p q : ℕ}
    (u : Fin p → Lp PairSpace 2 D.metric.cylinder.volume)
    (w : Fin q → Lp PairSpace 2 D.metric.cylinder.volume) (X : Matrix (Fin q) (Fin p) ℝ) :
    D.spinc.pairs.jets × (Fin p → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin q → ℝ) :=
  borderedBy (D.line b) u (fun j => innerSL ℝ (w j) ∘L D.spinc.pairs.jetValue) X

/-- The operator over the cylinder with the slice terms `b`, with unknowns and equations for the
functions of `c`, which are concentrated at the vortices of the spinor `φ` and multiplied by `a`. -/
def vortexLine (r a : ℝ) (b : ℝ →ᵇ D.ZeroTerm) (φ : ℝ → D.Slice → ℍ[ℝ])
    (c : FunctionBorder D.Slice) (X : Matrix (Fin c.n) (Fin c.m) ℝ) :
    D.spinc.pairs.jets × (Fin c.m → ℝ) →L[ℝ]
      Lp PairSpace 2 D.metric.cylinder.volume × (Fin c.n → ℝ) :=
  D.borderedLine b (fun i => a • D.quaternionLp (borderField r φ (c.unknown i)))
    (fun j => a • D.quaternionLp (borderField r φ (c.equation j))) X

variable (G) in
/-- The complex structure `G` is multiplication by the vectors `v`, and by the direction of the
spin-c structure on spinors. -/
def IsTurnStructure (v : D.Slice → Fin 3 → ℝ) : Prop :=
  ∀ (V : ℝ → D.Slice → SpinorPair) (p : ℝ × D.Slice),
    structureOf G p.2 (slicePair (D.quaternionPath V p)) =
      slicePair (D.quaternionPath (fun t y => -SeibergWitten.VortexSurface.turnPair (v y)
        (SeibergWitten.direction D.isLocalFrameOn D.field y) (V t y)) p)

end FurtherProofs.MonopoleKnot.SliceDatum

namespace SeibergWitten.VortexSurface

open LargeField FurtherProofs.MonopoleKnot

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The deformed linearised equations at the pair `(A, φ)` can be solved up to small errors. They
have the unknowns and equations of `b`, which are concentrated at the vortices of `φ₀`, and the
matrix `X`. The solutions are bounded by `K`. -/
def IsBorderedOnto (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (v : Y → Fin 3 → ℝ) (r : ℝ) (A φ φ₀ : ℝ → Y → ℍ[ℝ])
    (θ : ℝ → ℝ) (δ : ℝ) (b : FunctionBorder Y) (X : Matrix (Fin b.n) (Fin b.m) ℝ) (K : ℝ) : Prop :=
  ∀ (F : ℝ → Y → SpinorPair) (y : Fin b.n → ℝ) (ε : ℝ), IsTestField Set.univ F → 0 < ε →
    ∃ (W : ℝ → Y → SpinorPair) (s : Fin b.m → ℝ), IsTestField Set.univ W ∧
      pathMean e W + ‖s‖ ≤ K * (pathMean e F + ‖y‖) ∧
      pathMean e (fun t y => deformedHessian he u (fun _ => v) 1 A φ θ δ W t y +
        ∑ i, s i • borderField r φ₀ (b.unknown i) t y - F t y) ≤ ε ∧
      ‖(fun j => ∫ p : ℝ × Y, ⟪W p.1 p.2, borderField r φ₀ (b.equation j) p.1 p.2⟫
        ∂(volume.prod (frameVolume e)) + X.mulVec s j) - y‖ ≤ ε

end SeibergWitten.VortexSurface
