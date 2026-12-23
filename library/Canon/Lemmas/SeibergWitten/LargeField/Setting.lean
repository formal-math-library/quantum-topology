/-
The Seiberg-Witten equations of a three-manifold with a large perturbation along a unit field.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.MonopoleFloer.PathNorm
import Canon.Lemmas.SeibergWitten.Dirac

/-!
# Large perturbations along a unit field

Let `Y` be a three-manifold with an orthonormal frame `e` and a field `u` without zeros, `n` its
direction, and let `v` be a unit field. We perturb the Seiberg-Witten equations by `r v`, for large
`r`, and write the spinor as `√r φ`. At every point `φ` is the sum of a part `α` with `v α = α n`
and a part `β` with `v β = -β n`.

The equations are those of a path in temporal gauge. A solution on `Y` is a constant path.

## Main definitions

* `SeibergWitten.LargeField.alphaPart`, `SeibergWitten.LargeField.betaPart`: the parts `α`, `β`.
* `SeibergWitten.LargeField.IsPath`: the equations.

## Main results

* `SeibergWitten.LargeField.isPath_const_iff_gradient`: the solutions on `Y` are the zeros of the
  gradient of the perturbed functional.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold MonopoleFloer

noncomputable section

namespace SeibergWitten.LargeField

section Algebra

variable {v n : Fin 3 → ℝ} {φ : ℍ[ℝ]}

/-- The vector of a spinor: its component `k` is the scalar product of `e k φ` and `φ n`. -/
def spinorVector (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) (k : Fin 3) : ℝ :=
  ⟪imQ (Pi.single k 1) * φ, φ * imQ n⟫

/-- The part `α` of a spinor, with `v α = α n`. -/
def alphaPart (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (φ - imQ v * φ * imQ n)

/-- The part `β` of a spinor, with `v β = -β n`. -/
def betaPart (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) : ℍ[ℝ] := (1 / 2 : ℝ) • (φ + imQ v * φ * imQ n)

theorem alphaPart_add_betaPart (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    alphaPart v n φ + betaPart v n φ = φ := by
  rw [alphaPart, betaPart, ← smul_add, sub_add_add_cancel, ← two_smul ℝ, smul_smul]
  norm_num

theorem alphaPart_sub_betaPart (v n : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    alphaPart v n φ - betaPart v n φ = -(imQ v * φ * imQ n) := by
  rw [alphaPart, betaPart, ← smul_sub]
  module

theorem imQ_mul_alphaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    imQ v * alphaPart v n φ = alphaPart v n φ * imQ n := by
  rw [alphaPart, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc,
    imQ_mul_self_of_dotProduct_self hv, mul_assoc (imQ v * φ), imQ_mul_self_of_dotProduct_self hn]
  congr 1
  noncomm_ring

theorem imQ_mul_betaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    imQ v * betaPart v n φ = -(betaPart v n φ * imQ n) := by
  rw [betaPart, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, ← mul_assoc, ← mul_assoc,
    imQ_mul_self_of_dotProduct_self hv, mul_assoc (imQ v * φ), imQ_mul_self_of_dotProduct_self hn,
    ← smul_neg]
  congr 1
  noncomm_ring

theorem norm_imQ (hv : v ⬝ᵥ v = 1) : ‖imQ v‖ = 1 := by
  have h : ‖imQ v‖ * ‖imQ v‖ = 1 := by
    rw [← norm_mul, imQ_mul_self_of_dotProduct_self hv, norm_neg, norm_one]
  nlinarith [norm_nonneg (imQ v)]

theorem inner_alphaPart_betaPart (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ⟪alphaPart v n φ, betaPart v n φ⟫ = 0 := by
  have h : ‖imQ v * φ * imQ n‖ = ‖φ‖ := by
    rw [norm_mul, norm_mul, norm_imQ hv, norm_imQ hn, one_mul, mul_one]
  rw [alphaPart, betaPart, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h,
    real_inner_comm]
  ring

theorem norm_sq_eq (hv : v ⬝ᵥ v = 1) (hn : n ⬝ᵥ n = 1) :
    ‖φ‖ ^ 2 = ‖alphaPart v n φ‖ ^ 2 + ‖betaPart v n φ‖ ^ 2 := by
  conv_lhs => rw [← alphaPart_add_betaPart v n φ]
  rw [norm_add_sq_real, inner_alphaPart_betaPart hv hn]
  ring

theorem inner_mul_imQ (n : Fin 3 → ℝ) (a b : ℍ[ℝ]) : ⟪a * imQ n, b⟫ = -⟪a, b * imQ n⟫ := by
  simp only [Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, star_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  ring

theorem sum_spinorVector_mul_eq (n w : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    ∑ k, spinorVector n φ k * w k = ⟪imQ w * φ, φ * imQ n⟫ := by
  have h : imQ w = ∑ k, w k • imQ (Pi.single k 1) := by
    rw [Fin.sum_univ_three]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h, Finset.sum_mul, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, real_inner_smul_left, mul_comm]
  rfl

/-- The component of the vector of a spinor along `v` is `|α|² - |β|²`. -/
theorem sum_spinorVector_mul (n v : Fin 3 → ℝ) (φ : ℍ[ℝ]) :
    ∑ k, spinorVector n φ k * v k = ‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2 := by
  have h : ⟪alphaPart v n φ - betaPart v n φ, alphaPart v n φ + betaPart v n φ⟫ =
      ‖alphaPart v n φ‖ ^ 2 - ‖betaPart v n φ‖ ^ 2 := by
    rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm]
    ring
  rw [← h, alphaPart_sub_betaPart, alphaPart_add_betaPart, inner_neg_left, inner_mul_imQ, neg_neg,
    sum_spinorVector_mul_eq]

/-- The vector of a spinor is twice the quadratic map of Seiberg-Witten theory. -/
theorem two_mul_quadratic_im (n : Fin 3 → ℝ) (φ : ℍ[ℝ]) (k : Fin 3) :
    2 * (quadratic n φ (Pi.single k 1)).im = spinorVector n φ k := by
  have h : (spinorInner n (clifford (Pi.single k 1) φ) φ).im = -spinorVector n φ k := by
    rw [spinorVector, ← inner_neg_right]
    change ⟪imQ (Pi.single k 1) * φ, spinorSMul n Complex.I φ⟫ = _
    simp [spinorSMul]
  have h' : (quadratic n φ (Pi.single k 1)).im =
      -(1 / 2) * (spinorInner n (clifford (Pi.single k 1) φ) φ).im := by
    simp [quadratic]
  rw [h', h]
  ring

theorem spinorVector_smul (n : Fin 3 → ℝ) (c : ℝ) (φ : ℍ[ℝ]) (k : Fin 3) :
    spinorVector n (c • φ) k = c ^ 2 * spinorVector n φ k := by
  rw [spinorVector, mul_smul_comm, smul_mul_assoc, real_inner_smul_left, real_inner_smul_right,
    spinorVector]
  ring

end Algebra

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (v b : Y → Fin 3 → ℝ) (r : ℝ)

/-- The Seiberg-Witten equations in temporal gauge for the perturbation `r v - b`, on pairs of a
one-form and a spinor `φ`. The spinor of the theory is `√r φ`. -/
structure IsPath (z : ℝ → MonopoleFloer.Field Y) : Prop where
  smooth : IsSmoothFamily z
  deriv_form (t : ℝ) (y : Y) (k : Fin 3) : deriv (fun s => (z s).1 y k) t =
    -starCurvature he u (z t).1 y k +
      r * (spinorVector (direction he u y) ((z t).2 y) k - v y k) + b y k
  deriv_spinor (t : ℝ) (y : Y) : deriv (fun s => (z s).2 y) t =
    dirac he u y ((z t).1 y) ((z t).2 y) fun i => frameDeriv e i (z t).2 y

/-- The gradient of the perturbation `r v - b` of the functional. -/
def perturbation (v b : Y → Fin 3 → ℝ) (r : ℝ) (_ : MonopoleFloer.Field Y) :
    MonopoleFloer.Field Y :=
  (fun y k => r * v y k - b y k, 0)

variable {he u v b r}

/-- The equations of a constant path. -/
theorem isPath_const_iff {x : MonopoleFloer.Field Y} :
    IsPath he u v b r (fun _ => x) ↔ IsSmoothField x ∧ (∀ y k, starCurvature he u x.1 y k =
      r * (spinorVector (direction he u y) (x.2 y) k - v y k) + b y k) ∧
      ∀ y, dirac he u y (x.1 y) (x.2 y) (fun i => frameDeriv e i x.2 y) = 0 := by
  constructor
  · intro h
    refine ⟨?_, fun y k => ?_, fun y => ?_⟩
    · have hy : ContMDiff (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun y : Y => ((0 : ℝ), y) :=
        contMDiff_const.prodMk contMDiff_id
      exact ⟨h.smooth.1.comp hy, h.smooth.2.comp hy⟩
    · have := h.deriv_form 0 y k
      rw [deriv_const] at this
      linarith
    · have := h.deriv_spinor 0 y
      rw [deriv_const] at this
      exact this.symm
  · rintro ⟨h, h₁, h₂⟩
    refine ⟨⟨h.1.comp contMDiff_snd, h.2.comp contMDiff_snd⟩, fun t y k => ?_, fun t y => ?_⟩
    · rw [deriv_const, h₁]
      ring
    · rw [deriv_const, h₂]

/-- **The solutions on `Y`** are the zeros of the gradient of the perturbed functional. -/
theorem isPath_const_iff_gradient (hr : 0 < r) {x : MonopoleFloer.Field Y} :
    IsPath he u v b r (fun _ => x) ↔
      IsSmoothField x ∧ gradient he u (perturbation v b r) (x.1, √r • x.2) = 0 := by
  rw [isPath_const_iff]
  refine and_congr_right fun hx => ?_
  have h₁ (y : Y) (k : Fin 3) : (gradient he u (perturbation v b r) (x.1, √r • x.2)).1 y k =
      starCurvature he u x.1 y k -
        (r * (spinorVector (direction he u y) (x.2 y) k - v y k) + b y k) := by
    change starCurvature he u x.1 y k - 2 * (quadratic (direction he u y) (√r • x.2 y)
      (Pi.single k 1)).im + (r * v y k - b y k) = _
    rw [two_mul_quadratic_im, spinorVector_smul, Real.sq_sqrt hr.le]
    ring
  have h₂ (y : Y) : (gradient he u (perturbation v b r) (x.1, √r • x.2)).2 y =
      -(√r • dirac he u y (x.1 y) (x.2 y) fun i => frameDeriv e i x.2 y) := by
    have hd (i : Fin 3) : frameDeriv e i (√r • x.2) y = √r • frameDeriv e i x.2 y :=
      frameDeriv_const_smul i _ (hx.2.mdifferentiableAt (by simp))
    change diracOperator he u x.1 (√r • x.2) y + 0 = _
    rw [add_zero, diracOperator, ← dirac_smul]
    simp only [hd]
    rfl
  have hr' : √r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  constructor
  · rintro ⟨h, h'⟩
    refine Prod.ext (funext fun y => funext fun k => ?_) (funext fun y => ?_)
    · rw [h₁, h, sub_self]
      rfl
    · rw [h₂, h', smul_zero, neg_zero]
      rfl
  · intro h
    refine ⟨fun y k => ?_, fun y => ?_⟩
    · have := h₁ y k
      rw [h] at this
      exact (sub_eq_zero.mp this.symm)
    · have := h₂ y
      rw [h] at this
      exact (smul_eq_zero.mp (neg_eq_zero.mp this.symm)).resolve_left hr'

end SeibergWitten.LargeField
