/-
Signs seen from a reference, for the data along a path in a family.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ReferenceSigns

/-!
# References for paths of data

The data along a path in a family are a family, too.  Limits and operators that move in the one move
in the other, and the signs of a reference are the same for both.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isMovingLimit_comp`: limits.
* `FurtherProofs.MonopoleKnot.DataPath.isMovingOperator_comp`: operators.
* `FurtherProofs.MonopoleKnot.DataPath.IsReferenceSign.of_comp`: the signs of a reference.
-/

open MeasureTheory UniformSpace
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {W : Type*} [TopologicalSpace W]

section Abstract

variable {W : Type*} [TopologicalSpace W] {H : W → Type*} [∀ w, NormedAddCommGroup (H w)]
  [∀ w, InnerProductSpace ℝ (H w)] {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [NormedAddCommGroup K'] [InnerProductSpace ℝ K'] {A : ∀ w, H w ≃L[ℝ] K} {A' : ∀ w, H w ≃L[ℝ] K'}
  (B : K ≃L[ℝ] K') (hA : ∀ w, A' w = (A w).trans B)
include hA

private theorem continuous_arrowCongr {b : ∀ w, H w →L[ℝ] H w}
    (h : Continuous fun w => (A w).arrowCongr (A w) (b w)) :
    Continuous fun w => (A' w).arrowCongr (A' w) (b w) := by
  obtain rfl : A' = fun w => (A w).trans B := funext hA
  exact (B.arrowCongr B).continuous.comp h

private theorem continuous_carried {m n : ℕ} {T : ∀ w, SquarePaths (H w) × (Fin m → ℝ) →L[ℝ]
      SquarePaths (H w) × (Fin n → ℝ)}
    (h : Continuous fun w => carried (pathEquiv (A w)) (pathEquiv (A w)) (T w)) :
    Continuous fun w => carried (pathEquiv (A' w)) (pathEquiv (A' w)) (T w) := by
  have h1 (w : W) : pathEquiv (A' w) = (pathEquiv (A w)).trans (pathEquiv B) := by
    refine ContinuousLinearEquiv.ext (funext fun f => Lp.ext ?_)
    filter_upwards [coeFn_pathEquiv (A' w) f, coeFn_pathEquiv B (pathEquiv (A w) f),
      coeFn_pathEquiv (A w) f] with t h1 h2 h3
    rw [h1, hA]
    exact (h2.trans (congrArg B h3)).symm
  simp only [h1]
  exact (((pathEquiv B).prodCongr (.refl ℝ (Fin m → ℝ))).arrowCongr
    ((pathEquiv B).prodCongr (.refl ℝ (Fin n → ℝ)))).continuous.comp h

end Abstract

variable (P) in
private theorem sliceChange_eq_trans (p q r : V) :
    P.sliceChange p r = (P.sliceChange p q).trans (P.sliceChange q r) :=
  ContinuousLinearEquiv.ext (funext fun v => (P.sliceChange_sliceChange p q r v).symm)

variable {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {τ : V' → V} (hτ : ContDiff ℝ ∞ τ)
  {s : W → V'}

/-- **Limits that move** along a path in the family. -/
theorem isMovingLimit_comp {x : ∀ w, (P.datum (τ (s w))).Limit} :
    (P.comp hτ).IsMovingLimit s x ↔ P.IsMovingLimit (fun w => τ (s w)) x :=
  ⟨continuous_arrowCongr (P.sliceChange (τ 0) 0) fun w => P.sliceChange_eq_trans (τ (s w)) (τ 0) 0,
    continuous_arrowCongr (P.sliceChange 0 (τ 0)) fun w => P.sliceChange_eq_trans (τ (s w)) 0 (τ 0)⟩

/-- **Operators that move** along a path in the family. -/
theorem isMovingOperator_comp {x y : ∀ w, (P.datum (τ (s w))).Limit} {m n : ℕ}
    {T : ∀ w, SquarePaths (Completion (SmoothSection (P.datum (τ (s w))).pairs)) ×
      (Fin m → ℝ) →L[ℝ] SquarePaths (Completion (SmoothSection (P.datum (τ (s w))).pairs)) ×
        (Fin n → ℝ)} :
    (P.comp hτ).IsMovingOperator s x y T ↔ P.IsMovingOperator (fun w => τ (s w)) x y T :=
  ⟨fun h => ⟨continuous_carried (P.sliceChange (τ 0) 0)
    (fun w => P.sliceChange_eq_trans (τ (s w)) (τ 0) 0) h.continuous, h.corner_mem, h.isInvertible⟩,
    fun h => ⟨continuous_carried (P.sliceChange 0 (τ 0))
      (fun w => P.sliceChange_eq_trans (τ (s w)) 0 (τ 0)) h.continuous, h.corner_mem,
        h.isInvertible⟩⟩

/-- **The signs of a reference** along a path in the family. -/
theorem IsReferenceSign.of_comp {r : ∀ w, (P.datum (τ (s w))).Limit}
    {u : ∀ w, (P.datum (τ (s w))).LimitSigns → ℤ}
    (hu : P.IsReferenceSign (fun w => τ (s w)) r u) : (P.comp hτ).IsReferenceSign s r u :=
  ⟨hu.mul_self, fun hℓ _ hy _ _ _ hT => hu.mul_eq_mul hℓ ((isMovingLimit_comp hτ).1 hy)
    ((isMovingOperator_comp hτ).1 hT)⟩

end FurtherProofs.MonopoleKnot.DataPath
