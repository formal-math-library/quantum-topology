/-
Functions that are diagonal quadratic functions in coordinates.
-/
import Canon.Lemmas.Export.Manifold.DiagonalQuadratic

/-!
# Functions that are quadratic in coordinates

* `Manifold.isCriticalPoint_iff_of_quad`, `Manifold.isNondegenerateCriticalPointB_of_quad`,
  `Manifold.morseIndexB_of_quad`: where a function is `c + ∑ wᵢ xᵢ²` in coordinates `x`, its only
  critical point is `x = 0`, non-degenerate, of index the number of negative `wᵢ`.
-/

open Filter Set
open scoped Manifold ContDiff Topology

namespace Manifold

open Export.Manifold.DiagQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {f : M → ℝ} {n : ℕ} {w : Fin n → ℝ} {ι : M → EuclideanSpace ℝ (Fin n)} {c : ℝ} {x : M}

/-- The critical points of a function that is quadratic in coordinates. -/
theorem isCriticalPoint_iff_of_quad (hw : ∀ i, w i ≠ 0)
    (hι : ContMDiffAt I (𝓡 n) ∞ ι x) (hbij : Function.Bijective (mfderiv I (𝓡 n) ι x))
    (hf : f =ᶠ[𝓝 x] fun y => c + quad w (ι y)) : IsCriticalPoint I f x ↔ ι x = 0 := by
  have hg : Differentiable ℝ fun y => c + quad w y :=
    (contDiff_const.add (contDiff_quad w)).differentiable (by simp)
  have h1 : IsCriticalPoint I f x ↔ IsCriticalPoint I ((fun y => c + quad w y) ∘ ι) x :=
    and_congr hf.mdifferentiableAt_iff (by rw [hf.mfderiv_eq]; rfl)
  rw [h1, isCriticalPoint_comp_iff (hι.mdifferentiableAt (by simp)) hbij.2 (hg _),
    ← isCriticalPoint_quad_iff w hw, isCriticalPoint_iff_fderiv, fderiv_const_add]
  exact ⟨fun h => ⟨(contDiff_quad w).differentiable (by simp) _, h⟩, fun h => h.2⟩

variable (hw : ∀ i, w i ≠ 0) (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I (𝓡 n) ∞ ι x)
  (hbij : Function.Bijective (mfderiv I (𝓡 n) ι x)) (hf : f =ᶠ[𝓝 x] fun y => c + quad w (ι y))
  (h0 : ι x = 0)

include hw hx hι hbij hf h0 in
/-- The critical point of a function that is quadratic in coordinates is non-degenerate. -/
theorem isNondegenerateCriticalPointB_of_quad [FiniteDimensional ℝ E] [IsManifold I 2 M] :
    IsNondegenerateCriticalPointB I f x := by
  have hd2 : fderiv ℝ (fderiv ℝ fun y => c + quad w y) = fderiv ℝ (fderiv ℝ (quad w)) := by
    congr 1; funext y; exact fderiv_const_add c
  have h := isNondegenerateCriticalPointB_quad w hw
  rw [isNondegenerateCriticalPoint_iff_fderiv] at h
  refine isNondegenerateCriticalPoint_of_eventuallyEq_comp (g := fun y => c + quad w y) hx
    (hι.of_le (by norm_cast)) hbij
    ((contDiff_const.add (contDiff_quad w)).of_le (by norm_cast)).contDiffAt ?_ ?_ hf
  · rw [h0, fderiv_const_add]
    exact h.1.2
  · rw [h0, hd2]
    exact h.2

include hx hι hbij hf h0 in
/-- The index of a function that is quadratic in coordinates. -/
theorem morseIndexB_of_quad : morseIndexB I f x = {i | w i < 0}.ncard := by
  have hd2 : fderiv ℝ (fderiv ℝ fun y => c + quad w y) = fderiv ℝ (fderiv ℝ (quad w)) := by
    congr 1; funext y; exact fderiv_const_add c
  rw [morseIndex_of_eventuallyEq_comp (g := fun y => c + quad w y) hx (hι.of_le (by norm_cast)) hbij
    ((contDiff_const.add (contDiff_quad w)).of_le (by norm_cast)).contDiffAt ?_ hf, h0, hd2,
    ← morseIndex_eq_sigNeg_fderiv (quad w) 0, morseIndexB_quad]
  rw [h0, fderiv_const_add]
  ext v
  simp [fderiv_quad_apply]

end Manifold
