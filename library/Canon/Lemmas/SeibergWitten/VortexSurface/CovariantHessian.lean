/-
The linearised Seiberg-Witten equations on the product with covariant derivatives.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.FastPart
import Canon.Lemmas.SeibergWitten.VortexSurface.MassiveEstimate

/-!
# The linearised equations with covariant derivatives

In the linearised Seiberg-Witten equations on the product the one-form of the connection occurs only
in the covariant derivatives of the spinor. The square of the symbol on these derivatives contains
the curvature.

## Main definition

* `SeibergWitten.VortexSurface.variationDeriv`: the covariant derivative of a variation.

## Main results

* `SeibergWitten.VortexSurface.pathHessian_eq_sum_variationDeriv`: the linearised equations.
* `SeibergWitten.VortexSurface.sum_symbolProduct_variationDeriv`: the term with the curvature.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
  (u : (y : Y) → TangentSpace (𝓡 3) y)

/-- The derivative of the variation `V` along the tangent vector `h`, for the connection with the
one-form `A` and the trivial connection on the frame. -/
def variationDeriv (A : ℝ → Y → ℍ[ℝ]) (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) (h : ℍ[ℝ]) :
    SpinorPair :=
  pathDeriv e V t y h - (1 / 2 * ⟪A t y, h⟫) • spinorRight (imQ (direction he u y)) (V t y)

variable {he u} {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair} {s : ℝ}

/-- **The linearised equations** with covariant derivatives. -/
theorem pathHessian_eq_sum_variationDeriv (t : ℝ) (y : Y) : pathHessian he u s A φ V t y =
    ∑ k, pathSymbol s (unit k) (variationDeriv he u A V t y (unit k)) + sliceTerm u 0 he y (V t y) +
      massTerm (φ t y * imQ (direction he u y)) (V t y) := by
  have h1 : ∑ k, pathSymbol s (unit k) (variationDeriv he u A V t y (unit k)) =
      ∑ k, pathSymbol s (unit k) (pathDeriv e V t y (unit k)) -
        (1 / 2 : ℝ) • pathSymbol s (A t y) (spinorRight (imQ (direction he u y)) (V t y)) := by
    rw [pathSymbol_eq_sum s (A t y), Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [variationDeriv, ← symbolBilin_apply, map_sub, map_smul, smul_smul]
    rfl
  rw [h1, pathHessian, fieldTerm_eq_sub]
  abel

theorem symbolProduct_comm (s : ℝ) (j k : Fin 4) (V W : SpinorPair) :
    symbolProduct s k j V W = symbolProduct s j k W V := by
  rw [symbolProduct_apply, symbolProduct_apply, real_inner_comm V W, real_inner_comm (unit j),
    real_inner_comm (pathSymbol s (unit j) W)]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Differences of test fields. -/
theorem IsTestField.sub {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {Ω : Set (ℝ × Y)}
    {f g : ℝ → Y → W} (hf : IsTestField Ω f) (hg : IsTestField Ω g) :
    IsTestField Ω fun t y => f t y - g t y := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, (closure_minimal (fun p hp => ?_)
    ((isClosed_tsupport _).union (isClosed_tsupport _))).trans (Set.union_subset hf.2.2 hg.2.2)⟩
  by_contra h
  rw [Set.mem_union, not_or] at h
  have h1 := image_eq_zero_of_notMem_tsupport h.1
  have h2 := image_eq_zero_of_notMem_tsupport h.2
  exact hp (by simp only [h1, h2, sub_zero])

/-- A bilinear form on vectors that are changed by multiples of an isotropic vector. -/
private theorem apply_sub_smul {B : SpinorPair →L[ℝ] SpinorPair →L[ℝ] ℝ} {X : SpinorPair}
    (h : B X X = 0) (x y : SpinorPair) (a b : ℝ) :
    B (x - a • X) (y - b • X) = B x y - b * B x X - a * B X y := by
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, h]
  ring

variable (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)

include hn hV

/-- The product of the symbol and the mass term contains no derivatives of the variation, up to a
divergence. -/
theorem two_mul_inner_sum_variationDeriv (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2) (t : ℝ) (y : Y) :
    2 * ⟪∑ k, pathSymbol s (unit k) (variationDeriv he u A V t y (unit k)),
        massTerm (φ t y * imQ (direction he u y)) (V t y)⟫ =
      ∑ k, (pathDeriv e (fun t y => ⟪pathSymbol s (unit k) (V t y),
          massTerm (φ t y * imQ (direction he u y)) (V t y)⟫) t y (unit k) -
        ⟪pathSymbol s (unit k) (V t y), massTerm (spinorDeriv he u A φ t y (unit k) *
          imQ (direction he u y) + φ t y * pathDeriv e (fun _ y => imQ (direction he u y)) t y
            (unit k)) (V t y)⟫) := by
  have h1 := two_mul_inner_pathHessian (A := A) hn hn1 hφ hV s t y
  rw [pathHessian_eq_sum_variationDeriv, inner_add_left, inner_add_left,
    real_inner_self_eq_norm_sq, norm_massTerm, norm_mul, norm_imQ (hn1 y), mul_one] at h1
  linarith [mul_pow ‖φ t y‖ ‖V t y‖ 2]

/-- **The term with the curvature** in the square of the symbol on covariant derivatives. -/
theorem sum_symbolProduct_variationDeriv (hs : s = 1 ∨ s = -1)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2) (t : ℝ) (y : Y) :
    ∑ j, ∑ k, symbolProduct s j k (variationDeriv he u A V t y (unit j))
        (variationDeriv he u A V t y (unit k)) =
      ∑ j, ∑ k, (symbolProduct s j k (pathDeriv e V t y (unit j)) (pathDeriv e V t y (unit k)) +
        1 / 2 * (⟪pathDeriv e A t y (unit j), unit k⟫ *
            symbolProduct s j k (V t y) (spinorRight (imQ (direction he u y)) (V t y)) +
          ⟪A t y, unit k⟫ * symbolProduct s j k (V t y)
            (spinorRight (pathDeriv e (fun _ y => imQ (direction he u y)) t y (unit j)) (V t y)) -
          pathDeriv e (fun t y => ⟪A t y, unit k⟫ * symbolProduct s j k (V t y)
            (spinorRight (imQ (direction he u y)) (V t y))) t y (unit j))) := by
  set N : ℝ → Y → ℍ[ℝ] := fun _ y => imQ (direction he u y) with hN
  have hNs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => N p.1 p.2 :=
    (imQCLM.contMDiff.comp hn).comp contMDiff_snd
  set X := spinorRight (imQ (direction he u y)) (V t y)
  have h1 (j k : Fin 4) : pathDeriv e (fun t y => ⟪A t y, unit k⟫ * symbolProduct s j k (V t y)
      (spinorRight (imQ (direction he u y)) (V t y))) t y (unit j) =
        ⟪pathDeriv e A t y (unit j), unit k⟫ * symbolProduct s j k (V t y) X +
        ⟪A t y, unit k⟫ * (2 * symbolProduct s j k (pathDeriv e V t y (unit j)) X +
          symbolProduct s j k (V t y) (spinorRight (pathDeriv e N t y (unit j)) (V t y))) := by
    have hJ := isSmoothFunctionFamily_bilin spinorRight hNs hV
    have h2 := pathDeriv_comp (e := e) (t := t) (y := y)
      (g := (innerSL ℝ (E := ℍ[ℝ])).flip (unit k))
      (hA.mdifferentiableAt (by simp)) (ContinuousLinearMap.differentiableAt _) (unit j)
    rw [ContinuousLinearMap.fderiv] at h2
    have h3 := pathDeriv_bilin (e := e) (t := t) (y := y) spinorRight
      (hNs.mdifferentiableAt (by simp)) (hV.mdifferentiableAt (by simp)) (unit j)
    have h4 := pathDeriv_bilin (e := e) (t := t) (y := y) (symbolProduct s j k)
      (f := V) (g := fun t y => spinorRight (N t y) (V t y))
      (hV.mdifferentiableAt (by simp)) (hJ.mdifferentiableAt (by simp)) (unit j)
    have h5 := pathDeriv_bilin (e := e) (t := t) (y := y) (.mul ℝ ℝ)
      (f := fun t y => (innerSL ℝ (E := ℍ[ℝ])).flip (unit k) (A t y))
      (g := fun t y => symbolProduct s j k (V t y) (spinorRight (N t y) (V t y)))
      ((IsSmoothFunctionFamily.clm_comp (u := A) hA _).mdifferentiableAt (by simp))
      ((isSmoothFunctionFamily_bilin (symbolProduct s j k) hV hJ).mdifferentiableAt (by simp))
      (unit j)
    have h6 : symbolProduct s j k (V t y) (spinorRight (N t y) (pathDeriv e V t y (unit j))) =
        symbolProduct s j k (pathDeriv e V t y (unit j)) X := symbolProduct_spinorRight _ _ _ hs j k
    have h7 : spinorRight (N t y) (V t y) = X := rfl
    refine h5.trans ?_
    rw [h2, h4, h3, map_add (symbolProduct s j k (V t y)), h6, h7]
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    ring
  have h2 (j k : Fin 4) : symbolProduct s j k (variationDeriv he u A V t y (unit j))
      (variationDeriv he u A V t y (unit k)) =
        symbolProduct s j k (pathDeriv e V t y (unit j)) (pathDeriv e V t y (unit k)) -
          1 / 2 * ⟪A t y, unit k⟫ * symbolProduct s j k (pathDeriv e V t y (unit j)) X -
          1 / 2 * ⟪A t y, unit j⟫ * symbolProduct s j k X (pathDeriv e V t y (unit k)) :=
    apply_sub_smul (by linarith [symbolProduct_swap hs j k X X]) _ _ _ _
  have h3 : ∑ j, ∑ k, ⟪A t y, unit j⟫ * symbolProduct s j k X (pathDeriv e V t y (unit k)) =
      ∑ j, ∑ k, ⟪A t y, unit k⟫ * symbolProduct s j k (pathDeriv e V t y (unit j)) X := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [symbolProduct_comm]
  have h4 {a b : Fin 4 → Fin 4 → ℝ} (h : ∑ j, ∑ k, a j k = ∑ j, ∑ k, b j k) :
      ∑ j, ∑ k, 1 / 2 * (b j k - a j k) = 0 := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, h, sub_self, mul_zero]
  rw [← add_zero (∑ j, ∑ k, (_ + _)), ← h4 h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, h2]
  ring

omit hV in
/-- The covariant derivatives of a test field. -/
theorem IsTestField.variationDeriv {Ω : Set (ℝ × Y)} (hV : IsTestField Ω V)
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2) (h : ℍ[ℝ]) :
    IsTestField Ω fun t y => variationDeriv he u A V t y h := by
  have h1 : IsSmoothFunctionFamily fun t y => ((1 / 2 : ℝ) • innerSL ℝ h) (A t y) :=
    IsSmoothFunctionFamily.clm_comp (u := A) hA _
  have h2 := hV.bilin spinorRight.flip (g := fun t y =>
    ((1 / 2 : ℝ) • innerSL ℝ h) (A t y) • imQ (direction he u y))
    (h1.smul (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))
  convert (hV.pathDeriv he h).sub h2 using 3 with t y
  simp [VortexSurface.variationDeriv, real_inner_comm h]

end SeibergWitten.VortexSurface
