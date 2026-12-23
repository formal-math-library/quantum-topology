/-
The identity behind Hamilton's gradient estimate for the heat equation along a Ricci flow.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.Laplacian
import Canon.Lemmas.Riemannian.Entropy.CoordinateIdentity

/-!
# The gradient of a solution of the heat equation along a Ricci flow

For a positive solution of `∂f = Δf` along a Ricci flow the quantity
`Q = t |df|²/f + f log f` satisfies `(∂ - Δ) Q = -(2 t / f) |Hess f - df ⊗ df / f|²`, so it is a
subsolution of the heat equation for `t ≥ 0`, with no condition on the curvature (Hamilton).

* `Riemannian.Coord.IsFlowOn.exists_hasDerivWithinAt_gradientQuantity`: the identity, as an
  inequality.
-/

open scoped ContDiff Topology
open Filter Set

namespace Riemannian.Coord

open Entropy (tensorInner_add_left tensorInner_comm tensorInner_const_mul_left)

variable {n : ℕ}

/-- Hamilton's quantity `a |df|²/f + f log f` of a positive function. -/
noncomputable def gradientQuantity (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (a : ℝ)
    (f : Space n → ℝ) : Space n → ℝ :=
  fun z => a * (gradInner g f f z * (f z)⁻¹) + f z * Real.log (f z)

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f : Space n → ℝ}

/-- The inner product of the differentials of `|df|²` and `f` is twice the value of the Hessian
on the gradient. -/
theorem gradInner_gradInner_self (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    gradInner g (gradInner g f f) f y =
      2 * tensorInner g (hess g f) (fun a b z => pd a f z * pd b f z) y := by
  simp only [gradInner]
  rw [show tensorInner g (hess g f) (fun a b z => pd a f z * pd b f z) y =
      ∑ i, ∑ j, ginv g i j y *
        ((∑ a, ∑ b, ginv g a b y * (hess g f i a y * pd b f y)) * pd j f y) by
    simp only [tensorInner, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (γ := Fin n) (f := fun j x => ∑ l, _)]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
      Finset.sum_congr rfl fun b _ => by ring]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pd_gradInner_self hg hf hy i]
  ring

/-- `|S - c T|² = |S|² - 2 c ⟨S, T⟩ + c² |T|²`. -/
theorem tensorInner_sub_const_mul (hg : IsMetricOn g U) (S T : Fin n → Fin n → Space n → ℝ)
    (c : ℝ) : tensorInner g (fun i j z => S i j z - c * T i j z)
        (fun i j z => S i j z - c * T i j z) y =
      tensorInner g S S y - 2 * c * tensorInner g S T y + c ^ 2 * tensorInner g T T y := by
  have e : (fun i j z => S i j z - c * T i j z) = fun i j z => S i j z + (-c) * T i j z := by
    funext i j z; ring
  rw [e, tensorInner_add_left (fun i j z => S i j z) (fun i j z => (-c) * T i j z),
    tensorInner_const_mul_left,
    tensorInner_comm hg S (fun i j z => S i j z + (-c) * T i j z),
    tensorInner_comm hg T (fun i j z => S i j z + (-c) * T i j z),
    tensorInner_add_left (fun i j z => S i j z) (fun i j z => (-c) * T i j z),
    tensorInner_add_left (fun i j z => S i j z) (fun i j z => (-c) * T i j z),
    tensorInner_const_mul_left, tensorInner_const_mul_left, tensorInner_comm hg T S]
  ring

/-- The square of `df ⊗ df` is the square of `|df|²`. -/
theorem tensorInner_pd_pd (f : Space n → ℝ) :
    tensorInner g (fun a b z => pd a f z * pd b f z) (fun a b z => pd a f z * pd b f z) y =
      gradInner g f f y ^ 2 := by
  simp only [tensorInner, gradInner, pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

/-- The Laplacian of Hamilton's quantity. -/
theorem lap_gradientQuantity (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U)
    (hpos : ∀ z ∈ U, 0 < f z) (hy : y ∈ U) (a : ℝ) :
    lap g (gradientQuantity g a f) y =
      a * (lap g (gradInner g f f) y / f y - gradInner g f f y * lap g f y / f y ^ 2
        + 2 * gradInner g f f y ^ 2 / f y ^ 3
        - 4 * tensorInner g (hess g f) (fun i j z => pd i f z * pd j f z) y / f y ^ 2)
      + ((Real.log (f y) + 1) * lap g f y + gradInner g f f y / f y) := by
  have hne : f y ≠ 0 := (hpos y hy).ne'
  have hG := contDiffOn_gradInner hg hf hf
  have hinv : ContDiffOn ℝ ∞ ((fun s : ℝ => s⁻¹) ∘ f) U := hf.inv fun z hz => (hpos z hz).ne'
  have hml : ContDiffOn ℝ ∞ ((fun s : ℝ => s * Real.log s) ∘ f) U :=
    hf.mul (hf.log fun z hz => (hpos z hz).ne')
  have hGi : ContDiffOn ℝ ∞ (gradInner g f f * ((fun s : ℝ => s⁻¹) ∘ f)) U := hG.mul hinv
  have haGi : ContDiffOn ℝ ∞ (a • (gradInner g f f * ((fun s : ℝ => s⁻¹) ∘ f))) U :=
    hGi.const_smul a
  have e : gradientQuantity g a f =
      a • (gradInner g f f * ((fun s : ℝ => s⁻¹) ∘ f)) + (fun s : ℝ => s * Real.log s) ∘ f := by
    funext z
    simp [gradientQuantity]
  have hd := differentiableAt_of_contDiffOn hg.isOpen hf hy
  have h1 : ∀ᶠ s in 𝓝 (f y), HasDerivAt (fun s : ℝ => s⁻¹) (-(s ^ 2)⁻¹) s :=
    (eventually_ne_nhds hne).mono fun s hs => hasDerivAt_inv hs
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ 2)⁻¹) (2 / f y ^ 3) (f y) := by
    refine (((hasDerivAt_pow 2 (f y)).fun_inv (pow_ne_zero 2 hne)).fun_neg).congr_deriv ?_
    field_simp
    ring
  have h3 : ∀ᶠ s in 𝓝 (f y), HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log s + 1) s :=
    (eventually_ne_nhds hne).mono fun s hs => ((hasDerivAt_id s).fun_mul (Real.hasDerivAt_log hs)).congr_deriv (by simp [hs])
  have h4 : HasDerivAt (fun s : ℝ => Real.log s + 1) (f y)⁻¹ (f y) :=
    (Real.hasDerivAt_log hne).add_const 1
  rw [e, lap_add hg.isOpen haGi hml hy, lap_const_smul hg.isOpen hGi hy,
    lap_mul hg hG hinv hy, lap_comp hg.isOpen hf hy h1 h2, lap_comp hg.isOpen hf hy h3 h4,
    gradInner_comp_right hd h1.self_of_nhds, gradInner_gradInner_self hg hf hy]
  simp only [Function.comp_apply]
  field_simp
  ring

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {F : ℝ → Space n → ℝ}
  {t : ℝ}

/-- **Hamilton's identity**, as an inequality: along a flow in coordinates the quantity of a
positive solution of the heat equation is a subsolution for `t ≥ a`. -/
theorem IsFlowOn.exists_hasDerivWithinAt_gradientQuantity (hG : IsFlowOn G I U)
    (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U))
    (hpos : ∀ z ∈ U, 0 < F t z)
    (heq : ∀ z ∈ U, HasDerivWithinAt (fun s => F s z) (lap (G t) (F t) z) I t)
    (ht : t ∈ I) {a : ℝ} (hat : a ≤ t) (hy : y ∈ U) :
    ∃ d, HasDerivWithinAt (fun s => gradientQuantity (G s) (s - a) (F s) y) d I t ∧
      d ≤ lap (G t) (gradientQuantity (G t) (t - a) (F t)) y := by
  have hg := hG.isMetricOn t
  have hf : ContDiffOn ℝ ∞ (F t) U := contDiffOn_slice hF ht
  set f := F t
  set P := tensorInner (G t) (ric (G t)) (fun i j z => pd i f z * pd j f z) y
  set X := gradInner (G t) f (lap (G t) f) y
  have hfy : 0 < f y := hpos y hy
  have hG' : HasDerivWithinAt (fun s => gradInner (G s) (F s) (F s) y) (2 * P + 2 * X) I t := by
    refine (hG.hasDerivWithinAt_gradInner hI hI' hF hF ht hy heq heq).congr_deriv ?_
    rw [gradInner_comm hg (lap (G t) f) f]
    ring
  have hf' := heq y hy
  have hq := ((((hasDerivWithinAt_id t I).sub_const a).fun_mul
    (hG'.fun_mul (hf'.fun_inv hfy.ne'))).fun_add (hf'.fun_mul (hf'.log hfy.ne')))
  refine ⟨_, hq, ?_⟩
  rw [lap_gradientQuantity hg hf hpos hy, bochner hg hf hy]
  have hS := tensorInner_self_nonneg hg hy
    (fun i j z => hess (G t) f i j z - (f y)⁻¹ * (pd i f z * pd j f z))
  rw [tensorInner_sub_const_mul hg, tensorInner_pd_pd] at hS
  have hS' : 0 ≤ 2 * (t - a) / f y * (tensorInner (G t) (hess (G t) f) (hess (G t) f) y -
      2 * (f y)⁻¹ * tensorInner (G t) (hess (G t) f) (fun i j z => pd i f z * pd j f z) y +
      (f y)⁻¹ ^ 2 * gradInner (G t) f f y ^ 2) :=
    mul_nonneg (div_nonneg (by linarith) hfy.le) hS
  rw [← sub_nonneg]
  refine le_of_le_of_eq hS' ?_
  have hne : F t y ≠ 0 := hfy.ne'
  simp only [id_eq, X, P, f]
  field_simp
  ring

end Riemannian.Coord
