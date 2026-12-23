/-
Rules for the Laplacian on the space of pairs of complex numbers.
-/
import Canon.Lemmas.SeibergWitten.MovingField.Basic
import Canon.Lemmas.StatementNotions.ChernForm.TwistedDifferential.Basic

/-!
# Rules for the Laplacian

The Laplacian on `ℂ × ℂ` is the sum of the second derivatives along the four axes. We compute it for
sums, products and functions of functions, and note that it is not positive at a maximum.

## Main results

* `SeibergWitten.MovingField.flatLaplacian_bilin`: products.
* `SeibergWitten.MovingField.flatLaplacian_comp`: functions of a function.
* `SeibergWitten.MovingField.flatLaplacian_nonpos_of_isLocalMax`: the Laplacian at a maximum.
-/

open Complex Filter Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.MovingField

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {p : ℂ × ℂ}

theorem hasFDerivAt_fderiv_apply {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) (y : ℂ × ℂ) :
    HasFDerivAt (fun q => fderiv ℝ f q y) ((fderiv ℝ (fderiv ℝ f) p).flip y) p := by
  simpa using ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const y p)

theorem fderiv_fderiv_apply {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) (x y : ℂ × ℂ) :
    fderiv ℝ (fun q => fderiv ℝ f q y) p x = fderiv ℝ (fderiv ℝ f) p x y := by
  rw [(hasFDerivAt_fderiv_apply hf y).fderiv, ContinuousLinearMap.flip_apply]

theorem eventually_differentiableAt {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ f q := by
  filter_upwards [hf.eventually (by simp)] with q hq using hq.differentiableAt two_ne_zero

theorem flatLaplacian_congr {f g : ℂ × ℂ → E} (h : f =ᶠ[𝓝 p] g) :
    flatLaplacian f p = flatLaplacian g p := by
  rw [flatLaplacian, flatLaplacian, h.fderiv.fderiv_eq]

theorem flatLaplacian_const (c : E) : flatLaplacian (fun _ => c) p = 0 := by
  simp [flatLaplacian]

theorem flatLaplacian_add {f g : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    flatLaplacian (fun q => f q + g q) p = flatLaplacian f p + flatLaplacian g p := by
  have h1 : fderiv ℝ (fun q => f q + g q) =ᶠ[𝓝 p] fun q => fderiv ℝ f q + fderiv ℝ g q := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with q hq hq'
      using fderiv_fun_add hq hq'
  have h2 {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simp only [flatLaplacian, h1.fderiv_eq, fderiv_fun_add (h2 hf) (h2 hg), add_apply,
    Finset.sum_add_distrib]

theorem flatLaplacian_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ × ℂ → E}
    (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) p) :
    flatLaplacian (fun q => ∑ i ∈ s, f i q) p = ∑ i ∈ s, flatLaplacian (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [flatLaplacian_const]
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [flatLaplacian_add (hf i (Finset.mem_insert_self i s)) (ContDiffAt.sum fun j hj =>
      hf j (Finset.mem_insert_of_mem hj)), ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **The Laplacian of a product**. -/
theorem flatLaplacian_bilin (B : E →L[ℝ] F →L[ℝ] G) {f : ℂ × ℂ → E} {g : ℂ × ℂ → F}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    flatLaplacian (fun q => B (f q) (g q)) p =
      B (f p) (flatLaplacian g p) + B (flatLaplacian f p) (g p) +
        (2 : ℝ) • ∑ i, B (fderiv ℝ f p (axis i)) (fderiv ℝ g p (axis i)) := by
  have h0 : ContDiffAt ℝ 2 (fun q => B (f q) (g q)) p :=
    B.isBoundedBilinearMap.contDiff.contDiffAt.comp p (hf.prodMk hg)
  have h1 (y : ℂ × ℂ) : (fun q => fderiv ℝ (fun q => B (f q) (g q)) q y) =ᶠ[𝓝 p]
      fun q => B (f q) (fderiv ℝ g q y) + B (fderiv ℝ f q y) (g q) := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hg] with q hq hq'
    rw [(B.hasFDerivAt_of_bilinear hq.hasFDerivAt hq'.hasFDerivAt).fderiv]
    simp
  have hf' := (hf.differentiableAt two_ne_zero).hasFDerivAt
  have hg' := (hg.differentiableAt two_ne_zero).hasFDerivAt
  have h2 (y : ℂ × ℂ) : fderiv ℝ (fderiv ℝ fun q => B (f q) (g q)) p y y =
      B (f p) (fderiv ℝ (fderiv ℝ g) p y y) + B (fderiv ℝ (fderiv ℝ f) p y y) (g p) +
        (2 : ℝ) • B (fderiv ℝ f p y) (fderiv ℝ g p y) := by
    rw [← fderiv_fderiv_apply h0, (h1 y).fderiv_eq,
      ((B.hasFDerivAt_of_bilinear hf' (hasFDerivAt_fderiv_apply hg y)).fun_add
        (B.hasFDerivAt_of_bilinear (hasFDerivAt_fderiv_apply hf y) hg')).fderiv]
    simp only [ContinuousLinearMap.flip_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.compL_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.precompL_apply, two_smul]
    abel
  simp only [flatLaplacian, h2, Finset.sum_add_distrib, map_sum, sum_apply, Finset.smul_sum]

theorem flatLaplacian_clm_apply (L : E →L[ℝ] F) {f : ℂ × ℂ → E} (hf : ContDiffAt ℝ 2 f p) :
    flatLaplacian (fun q => L (f q)) p = L (flatLaplacian f p) := by
  simpa [flatLaplacian_const] using
    flatLaplacian_bilin (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) (contDiffAt_const (c := L)) hf

variable {f g : ℂ × ℂ → ℝ}

theorem flatLaplacian_const_mul (hf : ContDiffAt ℝ 2 f p) (a : ℝ) :
    flatLaplacian (fun q => a * f q) p = a * flatLaplacian f p := by
  have h := flatLaplacian_bilin (ContinuousLinearMap.mul ℝ ℝ) (contDiffAt_const (c := a)) hf
  simpa [flatLaplacian_const] using h

theorem flatLaplacian_mul (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    flatLaplacian (fun q => f q * g q) p = f p * flatLaplacian g p + flatLaplacian f p * g p +
      2 * ∑ i, fderiv ℝ f p (axis i) * fderiv ℝ g p (axis i) := by
  simpa using flatLaplacian_bilin (ContinuousLinearMap.mul ℝ ℝ) hf hg

/-- **The Laplacian of a function of a function**. -/
theorem flatLaplacian_comp {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ 2 φ (f p)) (hf : ContDiffAt ℝ 2 f p) :
    flatLaplacian (fun q => φ (f q)) p = deriv φ (f p) * flatLaplacian f p +
      deriv (deriv φ) (f p) * ∑ i, fderiv ℝ f p (axis i) ^ 2 := by
  have hf' := (hf.differentiableAt two_ne_zero).hasFDerivAt
  have h0 : ContDiffAt ℝ 2 (fun q => φ (f q)) p := hφ.comp p hf
  have hφ' : DifferentiableAt ℝ (deriv φ) (f p) := by
    have h1 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (h1.clm_apply (differentiableAt_const (1 : ℝ)) :)
  have h1 (y : ℂ × ℂ) : (fun q => fderiv ℝ (fun q => φ (f q)) q y) =ᶠ[𝓝 p]
      fun q => deriv φ (f q) * fderiv ℝ f q y := by
    filter_upwards [eventually_differentiableAt hf, hf.continuousAt.eventually
      (hφ.eventually (by simp))] with q hq hq'
    have h : HasFDerivAt (fun q => φ (f q)) _ q :=
      (hq'.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt q hq.hasFDerivAt
    rw [h.fderiv]
    simp
  have h2 (y : ℂ × ℂ) : fderiv ℝ (fderiv ℝ fun q => φ (f q)) p y y =
      deriv φ (f p) * fderiv ℝ (fderiv ℝ f) p y y + deriv (deriv φ) (f p) * fderiv ℝ f p y ^ 2 := by
    have h : HasFDerivAt (fun q => deriv φ (f q) * fderiv ℝ f q y) _ p :=
      (hφ'.hasDerivAt.comp_hasFDerivAt p hf').mul (hasFDerivAt_fderiv_apply hf y)
    rw [← fderiv_fderiv_apply h0, (h1 y).fderiv_eq, h.fderiv]
    simp
    ring
  simp only [flatLaplacian, h2, Finset.sum_add_distrib, Finset.mul_sum]

/-- **At a maximum** the Laplacian is not positive. -/
theorem flatLaplacian_nonpos_of_isLocalMax (hf : ContDiffAt ℝ 2 f p) (h : IsLocalMax f p) :
    flatLaplacian f p ≤ 0 :=
  Finset.sum_nonpos fun _ _ => StatementNotions.fderiv_fderiv_nonpos_of_isLocalMax hf h _

end SeibergWitten.MovingField
