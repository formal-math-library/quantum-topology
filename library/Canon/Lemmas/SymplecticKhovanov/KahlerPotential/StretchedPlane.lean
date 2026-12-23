/-
A compatible almost complex structure for a potential of the complex plane `ℂ²` that is not flat.
-/
import Canon.Lemmas.Symplectic.TamePlane
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Pullback

/-!
# Compatible structures depend on the potential

The potential `|z₀|² / 4 + |z₁|²` of `ℂ²` has the form `ω₀ + 4 ω₁`.  For `κ = √(1 + 4 a²)` the
structure `v ↦ (i κ v₀ + 4 a v̄₁, i κ v₁ + a v̄₀)` is compatible with this form, and with the flat
one only for `a = 0`.

## Main definitions

* `KahlerPotential.stretchedPotential`: the potential.
* `KahlerPotential.stretchedStructure a`: the structure.

## Main results

* `KahlerPotential.isAlmostComplexPath_stretched`: with a bump function for `a` it is a smooth path.
* `KahlerPotential.kahlerForm_stretchedStructure` and
  `KahlerPotential.kahlerForm_stretchedStructure_pos`: it is compatible with the form.
-/

open EmbeddedKahler EmbeddedKahler.Models HeegaardFloer Manifold Set
open scoped ContDiff

noncomputable section

namespace KahlerPotential

/-- The map `(v₀, v₁) ↦ (v₀, 2 v₁)` of `ℂ²`. -/
def stretch : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 ![v 0, 2 * v 1]
      map_add' := fun v w => by
        ext j
        fin_cases j <;> simp [mul_add]
      map_smul' := fun c v => by
        ext j
        fin_cases j <;> simp [mul_left_comm] }

/-- The potential `|z₀|² / 4 + |z₁|²` of `ℂ²`. -/
def stretchedPotential (y : EuclideanSpace ℂ (Fin 2)) : ℝ :=
  ‖stretch y‖ ^ 2 / 4

theorem kahlerForm_stretchedPotential (y v w : EuclideanSpace ℂ (Fin 2)) :
    kahlerForm stretchedPotential y v w =
      ((starRingEnd ℂ) (v 0) * w 0 + 4 * ((starRingEnd ℂ) (v 1) * w 1)).im := by
  have h := kahlerForm_comp (Φ := fun z => ‖z‖ ^ 2 / 4) (f := stretch)
    ((contDiff_norm_sq ℂ).div_const 4) (stretch.restrictScalars ℝ).contDiff stretch.differentiable
    y v w
  rw [kahlerForm_flat, stretch.fderiv] at h
  refine h.trans ?_
  simp only [symplecticForm, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, stretch]
  simp
  ring

/-- The almost complex structure `v ↦ (i κ v₀ + 4 a v̄₁, i κ v₁ + a v̄₀)` of `ℂ²`, for
`κ = √(1 + 4 a²)`. -/
def stretchedStructure (a : ℝ) : (Fin 2 → ℂ) →L[ℝ] (Fin 2 → ℂ) :=
  √(1 + 4 * a ^ 2) • (Complex.I • ContinuousLinearMap.id ℂ (Fin 2 → ℂ)).restrictScalars ℝ +
    a • ContinuousLinearMap.pi ![(4 : ℝ) • (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.proj 1),
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (.proj 0)]

theorem stretchedStructure_apply_zero (a : ℝ) (v : Fin 2 → ℂ) : stretchedStructure a v 0 =
    √(1 + 4 * a ^ 2) * (Complex.I * v 0) + 4 * a * (starRingEnd ℂ) (v 1) := by
  simp [stretchedStructure]
  ring

theorem stretchedStructure_apply_one (a : ℝ) (v : Fin 2 → ℂ) : stretchedStructure a v 1 =
    √(1 + 4 * a ^ 2) * (Complex.I * v 1) + a * (starRingEnd ℂ) (v 0) := by
  simp [stretchedStructure]

theorem sq_sqrt_stretched (a : ℝ) : (√(1 + 4 * a ^ 2) : ℂ) ^ 2 = 1 + 4 * a ^ 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  push_cast
  ring

theorem stretchedStructure_sq (a : ℝ) (v : Fin 2 → ℂ) :
    stretchedStructure a (stretchedStructure a v) = -v := by
  have h := sq_sqrt_stretched a
  funext j
  fin_cases j
  · simp only [Fin.zero_eta, stretchedStructure_apply_zero, stretchedStructure_apply_one, map_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, Pi.neg_apply]
    linear_combination v 0 * √(1 + 4 * a ^ 2) ^ 2 * Complex.I_sq - v 0 * h
  · simp only [Fin.mk_one, stretchedStructure_apply_zero, stretchedStructure_apply_one, map_add,
      map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, Pi.neg_apply, map_ofNat]
    linear_combination v 1 * √(1 + 4 * a ^ 2) ^ 2 * Complex.I_sq - v 1 * h

theorem stretchedStructure_zero (v : Fin 2 → ℂ) : stretchedStructure 0 v = Complex.I • v := by
  funext j
  fin_cases j <;> simp [stretchedStructure_apply_zero, stretchedStructure_apply_one]

/-- With a bump function for `a` it is a smooth path. -/
theorem isAlmostComplexPath_stretched :
    IsAlmostComplexPath 𝓘(ℝ, Fin 2 → ℂ) (X := Fin 2 → ℂ)
      fun _ p => stretchedStructure (spaceBump p) := by
  refine ⟨fun _ _ p v => stretchedStructure_sq (spaceBump p) v, ContMDiff.contMDiffOn fun a => ?_⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) => a.2.proj) :=
    (Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, Fin 2 → ℂ))).comp contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin 2 → ℂ).tangent) 𝓘(ℝ, Fin 2 → ℂ) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin 2 → ℂ) (Fin 2 → ℂ) => (a.2.2 : Fin 2 → ℂ)) :=
    (contMDiff_snd_tangentBundle_modelSpace (Fin 2 → ℂ) 𝓘(ℝ, Fin 2 → ℂ)).comp contMDiff_snd
  have hf : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
      stretchedStructure (spaceBump q.1) q.2 := by
    have hb : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => spaceBump q.1 :=
      spaceBump.contDiff.comp contDiff_fst
    have hk : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) => √(1 + 4 * spaceBump q.1 ^ 2) :=
      (contDiff_const.add (contDiff_const.mul (hb.pow 2))).sqrt fun q => by positivity
    have hb' := Complex.ofRealCLM.contDiff.comp hb
    have hk' := Complex.ofRealCLM.contDiff.comp hk
    have hc (j : Fin 2) : ContDiff ℝ ∞ fun q : (Fin 2 → ℂ) × (Fin 2 → ℂ) =>
        (starRingEnd ℂ) (q.2 j) := Complex.conjCLE.contDiff.comp (by fun_prop)
    refine contDiff_pi.2 fun j => ?_
    fin_cases j
    · simp only [Fin.zero_eta, stretchedStructure_apply_zero]
      exact (hk'.mul (contDiff_const.mul (by fun_prop))).add ((contDiff_const.mul hb').mul (hc 1))
    · simp only [Fin.mk_one, stretchedStructure_apply_one]
      exact (hk'.mul (contDiff_const.mul (by fun_prop))).add (hb'.mul (hc 0))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨h1.contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact (hf.contMDiff.comp (h1.prodMk_space h3)).contMDiffAt

/-- The structure preserves the form of the potential. -/
theorem kahlerForm_stretchedStructure (a : ℝ) (y : EuclideanSpace ℂ (Fin 2)) (v w : Fin 2 → ℂ) :
    kahlerForm stretchedPotential y (flatEmb 2 (stretchedStructure a v))
        (flatEmb 2 (stretchedStructure a w)) =
      kahlerForm stretchedPotential y (flatEmb 2 v) (flatEmb 2 w) := by
  have h : √(1 + 4 * a ^ 2) ^ 2 = 1 + 4 * a ^ 2 := Real.sq_sqrt (by positivity)
  simp only [kahlerForm_stretchedPotential, flatEmb_apply, stretchedStructure_apply_zero,
    stretchedStructure_apply_one]
  generalize √(1 + 4 * a ^ 2) = κ at h ⊢
  simp
  linear_combination ((v 0).re * (w 0).im - (v 0).im * (w 0).re +
    4 * ((v 1).re * (w 1).im - (v 1).im * (w 1).re)) * h

/-- The structure is positive for the form of the potential. -/
theorem kahlerForm_stretchedStructure_pos (a : ℝ) (y : EuclideanSpace ℂ (Fin 2)) {v : Fin 2 → ℂ}
    (hv : v ≠ 0) :
    0 < kahlerForm stretchedPotential y (flatEmb 2 v) (flatEmb 2 (stretchedStructure a v)) := by
  have hN : 0 < ‖v 0‖ ^ 2 + 4 * ‖v 1‖ ^ 2 := by
    by_contra h
    refine hv (funext fun j => norm_eq_zero.1 ?_)
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]
  have h : |2 * a| < √(1 + 4 * a ^ 2) := Real.lt_sqrt_of_sq_lt (by rw [sq_abs]; linarith)
  have h' : |4 * ((v 0).re * (v 1).im + (v 0).im * (v 1).re)| ≤ ‖v 0‖ ^ 2 + 4 * ‖v 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply, abs_le]
    constructor <;> nlinarith [sq_nonneg ((v 0).re - 2 * (v 1).im),
      sq_nonneg ((v 0).re + 2 * (v 1).im), sq_nonneg ((v 0).im - 2 * (v 1).re),
      sq_nonneg ((v 0).im + 2 * (v 1).re)]
  have h1 : |2 * a * (4 * ((v 0).re * (v 1).im + (v 0).im * (v 1).re))| <
      √(1 + 4 * a ^ 2) * (‖v 0‖ ^ 2 + 4 * ‖v 1‖ ^ 2) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h' (abs_nonneg _)).trans_lt (mul_lt_mul_of_pos_right h hN)
  refine (sub_pos.2 ((le_abs_self _).trans_lt h1)).trans_eq ?_
  simp only [kahlerForm_stretchedPotential, flatEmb_apply, stretchedStructure_apply_zero,
    stretchedStructure_apply_one]
  generalize √(1 + 4 * a ^ 2) = κ
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  ring

end KahlerPotential
