/-
Variations that are cut off near a zero of the perturbation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CutVariation
import Canon.Lemmas.SeibergWitten.ZeroLine.Pieces

/-!
# Cut-off functions near a zero

The derivatives of a cut-off function on the length `l` are at most a multiple of `1 / l`. So the
linearised equations on the product with it are small if the variation is `l` times smaller than the
equations.

## Main results

* `SeibergWitten.ZeroLine.IsZeroPiece.pathMean_cutoff_le`: small variations.
* `SeibergWitten.ZeroLine.IsZeroPiece.pathMean_pathHessian_cutoff_le`: test fields.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

set_option maxSynthPendingDepth 3

noncomputable section

namespace SeibergWitten.ZeroLine.IsZeroPiece

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {D : Set (ℝ × ℂ)} {f : ℝ × ℂ → Y} {μ : ℂ} {c : ℝ → ℝ} {k K l R : ℝ} {ξ Λ : ℝ → Y → ℝ}
  {A φ : ℝ → Y → ℍ[ℝ]} (h : IsZeroPiece e D f μ c k l ξ Λ) (hkK : k ≤ K) (hK : 1 ≤ K) (hl : 0 < l)
  (hl1 : l ≤ 1)
  (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
  (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)

include hu hu0 h hkK hK hl hl1 hA hφ

/-- A small variation that is cut off near a zero. -/
theorem pathMean_cutoff_le {b : ℝ → ℝ} {V : ℝ → Y → SpinorPair} (hb : ContDiff ℝ ∞ b)
    (hb0 : HasCompactSupport b)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (h1 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t • V t y) ≤ l * R)
    (h2 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => deriv b t • V t y) ≤ R)
    (h3 : meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (fun t y => b t •
      (pathHessian he u 1 A φ V t y + pathQuadratic (direction he u y) (V t y) (V t y))) ≤ R) :
    IsTestField {q | q.2 ∈ f '' D} (fun t y => ξ t y * b t) ∧
      pathMean e (fun t y => (ξ t y * b t) • V t y) ≤ l * R ∧
      (∀ i, pathMean e (fun t y => pathDeriv e (fun t y => ξ t y * b t) t y (unit i) • V t y) ≤
        11 * (K * R)) ∧
      pathMean e (fun t y => pathHessian he u 1 A φ (fun t y => (ξ t y * b t) • V t y) t y +
        (ξ t y * b t) • pathQuadratic (direction he u y) (V t y) (V t y)) ≤ 11 * (K * R) := by
  have hR : 0 ≤ R := (meanOn_nonneg _).trans h2
  have hKl : K ≤ K / l := le_div_self (by linarith) hl hl1
  have hR' : R ≤ K * R := le_mul_of_one_le_left hR hK
  obtain ⟨i1, i2, i3⟩ := pathMean_cut_le (he := he) (K := K / l) (R := K * R) hu hu0 (hK.trans hKl)
    hA hφ h.contMDiff (fun t y j => ⟨(h.abs_le t y j).1,
      (le_div_iff₀' hl).2 ((h.abs_le t y j).2.trans hkK)⟩) h.subset hb hb0 hV
    ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)) (h2.trans hR')
    (h3.trans hR')
  exact ⟨i1, i2.trans h1, i3⟩

omit [T2Space Y] in
/-- A test field that is cut off near a zero. -/
theorem pathMean_pathHessian_cutoff_le {U : ℝ → Y → SpinorPair} (hU : IsTestField univ U) :
    IsTestField {q | q.2 ∈ f '' D} (fun t y => ξ t y • U t y) ∧
      pathMean e (fun t y => ξ t y • U t y) ≤ meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U ∧
      l * pathMean e (pathHessian he u (-1) A φ fun t y => ξ t y • U t y) ≤
        6 * K * (meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) U +
          l * meanOn e (tsupport fun p : ℝ × Y => ξ p.1 p.2) (pathHessian he u (-1) A φ U)) := by
  have hKl : K ≤ K / l := le_div_self (by linarith) hl hl1
  obtain ⟨i1, i2, i3⟩ := pathMean_pathHessian_cut_le (he := he) (K := K / l) hu hu0 (hK.trans hKl)
    hA hφ h.contMDiff (fun t y j => ⟨(h.abs_le t y j).1,
      (le_div_iff₀' hl).2 ((h.abs_le t y j).2.trans hkK)⟩) h.subset hU
  refine ⟨i1, i2, (mul_le_mul_of_nonneg_left i3 hl.le).trans ?_⟩
  have i4 := mul_nonneg hl.le (meanOn_nonneg (e := e) (T := tsupport fun p : ℝ × Y => ξ p.1 p.2)
    (pathHessian he u (-1) A φ U))
  have i5 := mul_le_mul_of_nonneg_right (by linarith : 1 ≤ 6 * K) i4
  rw [mul_add, mul_add, ← mul_assoc l (6 * (K / l)), show l * (6 * (K / l)) = 6 * K by field_simp]
  linarith

end SeibergWitten.ZeroLine.IsZeroPiece
