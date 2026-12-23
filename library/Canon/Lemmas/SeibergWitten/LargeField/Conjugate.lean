/-
Vacua and solutions for conjugate fields.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateGradient
import Canon.Lemmas.SeibergWitten.LargeField.Parts
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum

/-!
# Vacua and solutions for conjugate fields

Let a map `g` to the unit quaternions conjugate the direction of `u` into that of `X`.  The
conjugate pair of a vacuum or of a solution for `u` is one for `X`, and its part `α` is that for `u`,
multiplied by `g`.

## Main results

* `SeibergWitten.LargeField.norm_alphaPath_conjugateField`: the length of `α`.
* `SeibergWitten.LargeField.IsVacuum.conjugateField`: vacua.
* `SeibergWitten.LargeField.isPath_conjugateField`: solutions.
-/

open Manifold MonopoleFloer Quaternion Set
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.LargeField

/-- The part `α` for the conjugate direction. -/
theorem alphaPart_conjVec {G : ℍ[ℝ]} (hG : normSq G = 1) (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    alphaPart v (conjVec G n) (φ * G) = alphaPart v n φ * G := by
  rw [alphaPart, alphaPart, mul_assoc, mul_imQ_conjVec hG, smul_mul_assoc, sub_mul, mul_assoc φ,
    mul_assoc, mul_assoc]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u X : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {g : Y → ℍ[ℝ]}
  {x : MonopoleFloer.Field Y} {r : ℝ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g) (hg1 : ∀ y, normSq (g y) = 1)
  (h : ∀ y, imQ (direction he X y) = star (g y) * imQ (direction he u y) * g y)

include hg1 h in
/-- The part `α` of the conjugate pair. -/
theorem alphaPath_conjugateField (y : Y) :
    alphaPath he X v (fun _ => conjugateField he u g x) 0 y =
      alphaPath he u v (fun _ => x) 0 y * g y := by
  rw [alphaPath, direction_eq_conjVec h]
  exact alphaPart_conjVec (hg1 y) _ _ _

include hg1 h in
/-- The length of the part `α` of the conjugate pair. -/
theorem norm_alphaPath_conjugateField (y : Y) :
    ‖alphaPath he X v (fun _ => conjugateField he u g x) 0 y‖ =
      ‖alphaPath he u v (fun _ => x) 0 y‖ := by
  have h1 : ‖g y‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, hg1, one_pow]
  rw [alphaPath_conjugateField hg1 h, norm_mul, h1, mul_one]

include hn hu hg hg1 h in
/-- **The conjugate pair of a vacuum** is a vacuum. -/
theorem IsVacuum.conjugateField {S : Set Y} (hS : IsClosed S) (hx : IsVacuum he u v S x) :
    IsVacuum he X v S (conjugateField he u g x) where
  contMDiffOn_form := hx.contMDiffOn_form.add (contMDiff_conjugationForm hn hg).contMDiffOn
  contMDiffOn_spinor :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn hx.contMDiffOn_spinor
      |>.clm_apply hg.contMDiffOn
  norm_eq_one y hy := by
    have h1 : ‖g y‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, ← normSq_eq_norm_mul_self, hg1, one_pow]
    exact (norm_mul _ _).trans (by rw [h1, mul_one, hx.norm_eq_one y hy])
  imQ_mul y hy := by
    rw [direction_eq_conjVec h]
    refine Eq.trans ?_ (mul_imQ_conjVec (hg1 y) _ _).symm
    rw [← hx.imQ_mul y hy, mul_assoc]
    rfl
  dirac_eq_zero y hy := by
    rw [dirac_conjugateField hn hu hg hg1 h ((hx.contMDiffOn_spinor.contMDiffAt
      (hS.isOpen_compl.mem_nhds hy)).mdifferentiableAt (by simp)), hx.dirac_eq_zero y hy, zero_mul]

include hn hu hg hg1 h in
/-- The equations at the conjugate pair. -/
theorem gradient_perturbation_conjugateField (hx : IsSmoothField x) :
    gradient he X (perturbation v b r) (conjugateField he u g x) =
      conjugateVariation g (gradient he u (perturbation v b r) x) :=
  gradient_conjugateField hn hu hg hg1 h hx (Prod.ext rfl (funext fun _ => (zero_mul _).symm))

include hn hu hg hg1 h in
/-- **The conjugate pair of a solution** is a solution. -/
theorem isPath_conjugateField (hr : 0 < r) (hx : IsPath he u v b r fun _ => x) :
    IsPath he X v b r fun _ => conjugateField he u g x := by
  rw [isPath_const_iff_gradient hr] at hx ⊢
  refine ⟨hx.1.conjugateField hn hg, ?_⟩
  have h1 : (((conjugateField he u g x).1, √r • (conjugateField he u g x).2) :
      MonopoleFloer.Field Y) = conjugateField he u g (x.1, √r • x.2) :=
    Prod.ext rfl (funext fun y => (smul_mul_assoc (√r) (x.2 y) (g y)).symm)
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => √r • x.2 y :=
    (√r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.1.2
  rw [h1, gradient_perturbation_conjugateField hn hu hg hg1 h (x := (x.1, √r • x.2)) ⟨hx.1.1, h2⟩,
    hx.2]
  exact Prod.ext rfl (funext fun y => zero_mul _)

end SeibergWitten.LargeField
