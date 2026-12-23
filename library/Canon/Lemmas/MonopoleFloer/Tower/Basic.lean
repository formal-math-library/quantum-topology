/-
Monopole Floer theory with a single reducible zero of the gradient.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Dirac
import Canon.MonopoleFloer.Count

/-!
# A single reducible zero

For small perturbations on a rational homology sphere of positive scalar curvature the only zero of
the gradient, up to gauge, is a flat connection without spinor.  The critical points on the blow-up
are then the eigenvectors of the Dirac operator of this connection.  Trajectories join them inside
the boundary, where they are the solutions of a linear equation up to positive factors.

## Main definitions

* `MonopoleFloer.HasOneZero he u q a`: the only zero of the gradient is `(a, 0)`, up to gauge.
* `MonopoleFloer.DiracBasis he u q a`: eigenvectors of the Dirac operator at `a`.
* `MonopoleFloer.DiracBasis.flow`, `MonopoleFloer.DiracBasis.path`: solutions of the linear equation
  and the paths over them in the boundary of the blow-up.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory
open SeibergWitten (direction spinorSMul)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (q : Field Y → Field Y) (a : Y → Fin 3 → ℝ)

/-- The flat connection `a` without spinor is the only zero of the gradient up to gauge, the
perturbation `q` vanishes at the reducible pairs, and the Dirac operator at `a` has no kernel and
simple eigenvalues. -/
structure HasOneZero : Prop where
  contMDiff_field : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))
  field_ne_zero : ∀ x, u x ≠ 0
  isTame : IsTame he u q
  map_reducible : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → q (b, 0) = 0
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a
  starCurvature_eq_zero : starCurvature he u a = 0
  exists_eq_sub : ∀ b, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b → starCurvature he u b = 0 →
    ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ b = fun y k => a y k - 2 * frameDeriv e k f y
  hasSimpleSpectrum : HasSimpleSpectrum he u q a
  spinor_eq_zero : ∀ x, IsSmoothField x → gradient he u q x = 0 → x.2 = 0

/-- Unit eigenvectors of the Dirac operator at the reducible pair `(a, 0)`, one in each eigenspace,
numbered by the integers in the order of their eigenvalues.  The positive eigenvalues have the
numbers `0, 1, …`. -/
structure DiracBasis where
  /-- The eigenvalues. -/
  value : ℤ → ℝ
  /-- The eigenvectors. -/
  vector : ℤ → Y → ℍ[ℝ]
  strictMono_value : StrictMono value
  value_pos : ∀ n, 0 ≤ n → 0 < value n
  value_neg : ∀ n < 0, value n < 0
  contMDiff_vector : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (vector n)
  integral_norm_sq : ∀ n, ∫ y, ‖vector n y‖ ^ 2 ∂frameVolume e = 1
  reducibleDirac_vector : ∀ n, reducibleDirac he u q a (vector n) = value n • vector n
  exists_eq : ∀ (μ : ℝ) (φ : Y → ℍ[ℝ]), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ → φ ≠ 0 →
    reducibleDirac he u q a φ = μ • φ →
    ∃ (n : ℤ) (z : ℂ), μ = value n ∧ φ = fun y => spinorSMul (direction he u y) z (vector n y)
  eq_zero : ∀ φ : Y → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ →
    (∀ (n : ℤ) (z : ℂ),
      ∫ y, ⟪spinorSMul (direction he u y) z (vector n y), φ y⟫ ∂frameVolume e = 0) → φ = 0

namespace DiracBasis

variable {he u q a} (F : DiracBasis he u q a)

/-- The solution `∑ exp (-μₙ t) zₙ ψₙ` of the equation `φ' = -D φ`, for finitely many eigenvectors
`ψₙ` with the eigenvalues `μₙ`. -/
def flow (z : ℤ →₀ ℂ) (t : ℝ) : Y → ℍ[ℝ] := fun y =>
  z.sum fun n w => Real.exp (-(F.value n * t)) • spinorSMul (direction he u y) w (F.vector n y)

/-- The path of reducible points over `a` whose spinors are the positive multiples of norm one of
the solution `F.flow z`. -/
def path (z : ℤ →₀ ℂ) (t : ℝ) : BlownUp Y :=
  ⟨a, 0, (√(∫ y, ‖F.flow z t y‖ ^ 2 ∂frameVolume e))⁻¹ • F.flow z t⟩

end DiracBasis

end MonopoleFloer
