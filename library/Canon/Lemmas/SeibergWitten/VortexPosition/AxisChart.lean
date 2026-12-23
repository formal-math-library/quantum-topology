/-
Coordinates along holomorphic curves, and normal fields that solve the linearised equation.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.AxisChart
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Wirtinger

/-!
# Coordinates along holomorphic curves

Near each of its points an embedded holomorphic curve in the product of the line with a
three-manifold is `ℂ × {0}` in coordinates in which the almost complex structure is standard along
it. A normal field of the curve is a complex function in such coordinates, and the linearised
equation of holomorphic curves is a Cauchy-Riemann equation with a term of order zero.

## Main definitions

* `SeibergWitten.VortexPosition.IsAxisChart`: these coordinates.
* `SeibergWitten.VortexPosition.TendstoAxisChart`: their convergence.
* `SeibergWitten.VortexPosition.IsNormalFunction`: solutions of the linearised equation in them.
* `SeibergWitten.VortexPosition.IsNormalSolution`: solutions along a surface.
* `SeibergWitten.VortexPosition.simplePart 𝒞`: the simple points of a current.
-/

open Complex EmbeddedContact Manifold Metric FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open Set
open SeibergWitten.VortexSurface (leftMul)
open StableMappingClass.Moduli (wirtingerBar)
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- Coordinates along the surface `Z` for a field that does not move. -/
abbrev IsAxisChart (v : Y → Fin 3 → ℝ) : ℝ → Set (ℝ × Y) → (ℂ × ℂ → ℝ × Y) →
    (ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) → Prop :=
  MovingPath.IsAxisChart he fun _ => v

/-- The coordinates `Ψ n` along the surfaces `Z n` tend to the coordinates `Ψ'` along `Z'`. -/
abbrev TendstoAxisChart (v : Y → Fin 3 → ℝ) : (ℕ → Set (ℝ × Y)) → Set (ℝ × Y) →
    (ℕ → ℂ × ℂ → ℝ × Y) → (ℂ × ℂ → ℝ × Y) → Prop :=
  MovingPath.TendstoAxisChart he (fun _ _ => v) fun _ => v

/-- In the coordinates `Ψ` the vector field `V` is the function `g` along `ℂ × {0}`, up to tangent
vectors, and `g` solves the linearised equation of complex curves for the structure `J`. -/
structure IsNormalFunction (Ψ : ℂ × ℂ → ℝ × Y) (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ)
    (V : ℝ × Y → ℍ[ℝ]) (g : ℂ → ℂ) : Prop where
  contDiffOn : ContDiffOn ℝ ∞ g (ball 0 1)
  wirtingerBar_eq (ζ : ℂ) (hζ : ζ ∈ ball 0 1) :
    wirtingerBar g ζ = I / 2 * (fderiv ℝ J (ζ, 0) (0, g ζ) (1, 0)).2
  exists_eq (ζ : ℂ) (hζ : ζ ∈ ball 0 1) :
    ∃ a, boxQuaternion he Ψ (ζ, 0) (a, g ζ) = V (Ψ (ζ, 0))

/-- The vector field `V` along the holomorphic curve `Z` solves the linearised equation of
holomorphic curves, near each point. -/
def IsNormalSolution (v : Y → Fin 3 → ℝ) (Z : Set (ℝ × Y)) (V : ℝ × Y → ℍ[ℝ]) : Prop :=
  ∀ p ∈ Z, ∃ K Ψ J g, Ψ 0 = p ∧ IsAxisChart he v K Z Ψ J ∧ IsNormalFunction he Ψ J V g

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- The points where the current `𝒞` has the multiplicity one. -/
def simplePart (𝒞 : Set (ℝ × Y) →₀ ℕ) : Set (ℝ × Y) := {p | currentWeight 𝒞 p = 1}

variable {he} {v : Y → Fin 3 → ℝ} {K : ℝ} {Z : Set (ℝ × Y)} {Ψ : ℂ × ℂ → ℝ × Y}
  {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}

/-- Multiplication by `v` in terms of tangent vectors. -/
theorem boxDeriv_eq_leftMul {Φ : ℂ × ℂ → ℝ × Y} {p x y : ℂ × ℂ}
    (h : boxQuaternion he Φ p y = imQ (v (Φ p).2) * boxQuaternion he Φ p x) :
    boxDeriv Φ p y = leftMul he v (Φ p).2 (boxDeriv Φ p x) := by
  let B : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := he.toBasisAt (mem_univ (Φ p).2)
  set c : Fin 3 → ℝ := fun k => boxComponent he Φ p (some k) x
  have h1 (x : ℂ × ℂ) : (boxQuaternion he Φ p x).re = boxComponent he Φ p none x ∧
      (boxQuaternion he Φ p x).imI = boxComponent he Φ p (some 0) x ∧
      (boxQuaternion he Φ p x).imJ = boxComponent he Φ p (some 1) x ∧
      (boxQuaternion he Φ p x).imK = boxComponent he Φ p (some 2) x := by
    simp [boxQuaternion, Fintype.sum_option, pathUnit, Fin.sum_univ_three, imQ_re, imQ_imI,
      imQ_imJ, imQ_imK]
  obtain ⟨a0, a1, a2, a3⟩ := h1 x
  obtain ⟨b0, b1, b2, b3⟩ := h1 y
  rw [h] at b0 b1 b2 b3
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    a0, a1, a2, a3, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at b0 b1 b2 b3
  refine Prod.ext (b0.symm.trans ?_) (B.equivFun.injective (Eq.trans (funext fun k => ?_)
    (B.equivFun.apply_symm_apply ((boxDeriv Φ p x).1 • v (Φ p).2 + v (Φ p).2 ⨯₃ c)).symm))
  · change _ = -(v (Φ p).2 ⬝ᵥ c)
    simp [c, dotProduct, Fin.sum_univ_three]
    ring
  · change boxComponent he Φ p (some k) y = boxComponent he Φ p none x * v (Φ p).2 k +
      (v (Φ p).2 ⨯₃ c) k
    fin_cases k
    · exact b1.symm.trans (by simp [c, cross_apply]; ring)
    · exact b2.symm.trans (by simp [c, cross_apply]; ring)
    · exact b3.symm.trans (by simp [c, cross_apply]; ring)

/-- Coordinates along a surface are a box for left multiplication by `v`. -/
theorem IsAxisChart.isBox (h : IsAxisChart he v K Z Ψ J) : IsBox (leftMul he v) (ball 0 2) Ψ J where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  injective_boxDeriv := h.toIsFieldChart.isBox.injective_boxDeriv
  contDiffOn := h.contDiffOn
  boxDeriv_apply p hp x := boxDeriv_eq_leftMul (h.boxQuaternion_apply p hp x)

/-- Boxes along a surface. -/
theorem IsAxisChart.of_isBox (h : IsBox (leftMul he v) (ball 0 2) Ψ J) (hJ : IsAlongAxis J K)
    (hZ : ∀ p ∈ ball (0 : ℂ × ℂ) 2, Ψ p ∈ Z ↔ p.2 = 0)
    (h1 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ x, ‖x‖ ≤ K * ‖boxQuaternion he Ψ p x‖)
    (h2 : ∀ p ∈ ball (0 : ℂ × ℂ) 2, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (boxQuaternion he Ψ) p‖ ≤ K) :
    IsAxisChart he v K Z Ψ J where
  contMDiffOn := h.contMDiffOn
  injOn := h.injOn
  contDiffOn := h.contDiffOn
  isNearlyStandard := hJ.isNearlyStandard
  boxQuaternion_apply _ hp := boxQuaternion_apply h hp
  norm_le := h1
  norm_iteratedFDeriv_le := h2
  apply_eq := hJ.apply_eq
  norm_iteratedFDeriv_structure_le := hJ.norm_iteratedFDeriv_le
  mem_iff := hZ

end SeibergWitten.VortexPosition
