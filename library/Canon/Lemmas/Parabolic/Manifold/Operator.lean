/-
Linear elliptic operators of second order on a manifold, given in the preferred charts.
-/
import Canon.Lemmas.Parabolic.Ambient
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Elliptic families of operators in charts

A family of linear second-order operators on a manifold modelled on `ℝⁿ` is elliptic when, in
each preferred chart, it is `∑ a_ij ∂_ij + ∑ b_i ∂_i + c` with coefficients smooth in time and
space and `a` symmetric and positive definite.  Its value on a function of the form `φ ∘ ι`, for
a map `ι` into a space of tuples, is expanded by the chain rule; the coefficients of the expansion
are values of the operator on the components of `ι` and their products.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

/-- The model space of the charts. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- The value at `y` of the operator with coefficients `a`, `b`, `c` on `v`, a function of the
coordinates. -/
def coordOp (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ) (v : Model n → ℝ) (y : Model n) : ℝ :=
  (∑ i, ∑ j, a i j *
    fderiv ℝ (fderiv ℝ v) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    (∑ i, b i * fderiv ℝ v y (EuclideanSpace.single i 1)) + c * v y

/-- The family `L` is a linear parabolic operator over the times `[0, τ]`: in each preferred chart
its coefficients are smooth and its principal part is symmetric positive definite. -/
structure IsEllipticFamily (n : ℕ) [ChartedSpace (Model n) M] (τ : ℝ)
    (L : ℝ → (M → ℝ) → M → ℝ) : Prop where
  exists_coeff : ∀ x : M, ∃ (a : Fin n → Fin n → ℝ × Model n → ℝ) (b : Fin n → ℝ × Model n → ℝ)
      (c : ℝ × Model n → ℝ),
    (∀ i j, ContDiffOn ℝ ∞ (a i j) (Icc 0 τ ×ˢ (chartAt (Model n) x).target)) ∧
    (∀ i, ContDiffOn ℝ ∞ (b i) (Icc 0 τ ×ˢ (chartAt (Model n) x).target)) ∧
    ContDiffOn ℝ ∞ c (Icc 0 τ ×ˢ (chartAt (Model n) x).target) ∧
    (∀ t ∈ Icc 0 τ, ∀ y ∈ (chartAt (Model n) x).target, (∀ i j, a i j (t, y) = a j i (t, y)) ∧
      (∀ ξ : Fin n → ℝ, ξ ≠ 0 → 0 < ∑ i, ∑ j, a i j (t, y) * ξ i * ξ j) ∧
      ∀ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
        L t u ((chartAt (Model n) x).symm y) =
          coordOp (fun i j => a i j (t, y)) (fun i => b i (t, y)) (c (t, y))
            (u ∘ (chartAt (Model n) x).symm) y)

/-- A smooth function read in a chart is smooth. -/
theorem contDiffOn_comp_chart_symm [IsManifold (𝓡 n) ∞ M] {u : M → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u) {e : OpenPartialHomeomorph M (Model n)}
    (he : e ∈ atlas (Model n) M) : ContDiffOn ℝ ∞ (u ∘ e.symm) e.target :=
  (hu.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas he))).contDiffOn

/-- The operator on a constant. -/
theorem coordOp_const (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c k : ℝ) (y : Model n) :
    coordOp a b c (fun _ => k) y = c * k := by
  simp [coordOp, fderiv_fun_const]

/-- The second derivative of a product. -/
theorem fderiv_fderiv_mul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f g : V → ℝ}
    {y : V} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) (v w : V) :
    fderiv ℝ (fderiv ℝ fun z => f z * g z) y v w =
      f y * fderiv ℝ (fderiv ℝ g) y v w + g y * fderiv ℝ (fderiv ℝ f) y v w +
        fderiv ℝ f y v * fderiv ℝ g y w + fderiv ℝ g y v * fderiv ℝ f y w := by
  have hev : fderiv ℝ (fun z => f z * g z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ g z + g z • fderiv ℝ f z := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with z hfz hgz
    exact fderiv_fun_mul (hfz.differentiableAt two_ne_zero) (hgz.differentiableAt two_ne_zero)
  have hf1 := hf.differentiableAt two_ne_zero
  have hg1 := hg.differentiableAt two_ne_zero
  have hf2 := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hg2 := (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [hev.fderiv_eq,
    ((hf1.hasFDerivAt.fun_smul hg2.hasFDerivAt).fun_add
      (hg1.hasFDerivAt.fun_smul hf2.hasFDerivAt)).fderiv]
  simp
  ring

/-- The symbol from the operator: its value on a product. -/
theorem coordOp_mul {a : Fin n → Fin n → ℝ} (ha : ∀ i j, a i j = a j i) (b : Fin n → ℝ) (c : ℝ)
    {f g : Model n → ℝ} {y : Model n} (hf : ContDiffAt ℝ 2 f y) (hg : ContDiffAt ℝ 2 g y) :
    coordOp a b c (fun z => f z * g z) y - f y * coordOp a b c g y - g y * coordOp a b c f y +
        c * (f y * g y) =
      2 * ∑ i, ∑ j, a i j * (fderiv ℝ f y (EuclideanSpace.single i 1) *
        fderiv ℝ g y (EuclideanSpace.single j 1)) := by
  have hsym : ∑ i, ∑ j, a i j * (fderiv ℝ g y (EuclideanSpace.single i 1) *
      fderiv ℝ f y (EuclideanSpace.single j 1)) =
      ∑ i, ∑ j, a i j * (fderiv ℝ f y (EuclideanSpace.single i 1) *
        fderiv ℝ g y (EuclideanSpace.single j 1)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [ha j i]; ring
  simp only [coordOp, fderiv_fderiv_mul hf hg,
    fderiv_fun_mul (hf.differentiableAt two_ne_zero) (hg.differentiableAt two_ne_zero),
    add_apply, smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (f y), mul_left_comm _ (g y), ← Finset.mul_sum, two_mul]
  linear_combination hsym

variable {N : ℕ}

/-- The second derivative of a composition. -/
theorem fderiv_fderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {φ : (Fin N → ℝ) → ℝ} {j : V → Fin N → ℝ} {y : V} (hφ : ContDiffAt ℝ 2 φ (j y))
    (hj : ContDiffAt ℝ 2 j y) (v w : V) :
    fderiv ℝ (fderiv ℝ (φ ∘ j)) y v w =
      fderiv ℝ (fderiv ℝ φ) (j y) (fderiv ℝ j y v) (fderiv ℝ j y w) +
        fderiv ℝ φ (j y) (fderiv ℝ (fderiv ℝ j) y v w) := by
  have hev : fderiv ℝ (φ ∘ j) =ᶠ[𝓝 y] fun z => (fderiv ℝ φ (j z)).comp (fderiv ℝ j z) := by
    filter_upwards [hj.eventually (by simp),
      hj.continuousAt.eventually (hφ.eventually (by simp))] with z hz hzφ
    exact fderiv_comp z (hzφ.differentiableAt two_ne_zero) (hz.differentiableAt two_ne_zero)
  have hj1 := hj.differentiableAt two_ne_zero
  have hj2 := (hj.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hφ2 := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hc : HasFDerivAt (fun z => fderiv ℝ φ (j z))
      ((fderiv ℝ (fderiv ℝ φ) (j y)).comp (fderiv ℝ j y)) y :=
    HasFDerivAt.comp (g := fderiv ℝ φ) y hφ2.hasFDerivAt hj1.hasFDerivAt
  rw [hev.fderiv_eq, (hc.clm_comp hj2.hasFDerivAt).fderiv]
  simp
  ring

/-- A linear form on tuples in terms of its values on the standard basis. -/
theorem apply_eq_sum_single (ℓ : (Fin N → ℝ) →L[ℝ] ℝ) (v : Fin N → ℝ) :
    ℓ v = ∑ k, v k * ℓ (Pi.single k 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_eq_mul, ← map_smul]
  congr 1
  rw [← Pi.single_smul]
  simp

/-- A component of a derivative. -/
theorem fderiv_apply_component {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {j : V → Fin N → ℝ} {y : V} (hj : DifferentiableAt ℝ j y) (v : V) (k : Fin N) :
    fderiv ℝ j y v k = fderiv ℝ (fun z => j z k) y v := by
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).hasFDerivAt).comp y
    hj.hasFDerivAt
  exact (DFunLike.congr_fun h.fderiv v).symm

/-- **Expansion of the operator on a composition.** -/
theorem coordOp_comp (a : Fin n → Fin n → ℝ) (b : Fin n → ℝ) (c : ℝ) {φ : (Fin N → ℝ) → ℝ}
    {j : Model n → Fin N → ℝ} {y : Model n} (hφ : ContDiffAt ℝ 2 φ (j y))
    (hj : ContDiffAt ℝ 2 j y) :
    coordOp a b c (φ ∘ j) y =
      (∑ k, ∑ l, (∑ i, ∑ i', a i i' * (fderiv ℝ (fun z => j z k) y (EuclideanSpace.single i 1) *
          fderiv ℝ (fun z => j z l) y (EuclideanSpace.single i' 1))) *
          fderiv ℝ (fderiv ℝ φ) (j y) (Pi.single k 1) (Pi.single l 1)) +
      (∑ k, (coordOp a b c (fun z => j z k) y - c * j y k) * fderiv ℝ φ (j y) (Pi.single k 1)) +
        c * φ (j y) := by
  have hj1 := hj.differentiableAt two_ne_zero
  have hj2 := (hj.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hjk : ∀ v w k, fderiv ℝ (fderiv ℝ fun z => j z k) y v w =
      fderiv ℝ (fderiv ℝ j) y v w k := by
    intro v w k
    have hev : fderiv ℝ (fun z => j z k) =ᶠ[𝓝 y]
        fun z => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k).comp
          (fderiv ℝ j z) := by
      filter_upwards [hj.eventually (by simp)] with z hz
      ext u
      exact (fderiv_apply_component (hz.differentiableAt two_ne_zero) u k).symm
    rw [hev.fderiv_eq, ((hasFDerivAt_const (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin N => ℝ) k) y).clm_comp hj2.hasFDerivAt).fderiv]
    simp
  have h1 : ∀ v, fderiv ℝ (φ ∘ j) y v =
      ∑ k, fderiv ℝ (fun z => j z k) y v * fderiv ℝ φ (j y) (Pi.single k 1) := by
    intro v
    rw [fderiv_comp y (hφ.differentiableAt two_ne_zero) hj1, ContinuousLinearMap.comp_apply,
      apply_eq_sum_single]
    simp_rw [fderiv_apply_component hj1]
  have h2 : ∀ v w, fderiv ℝ (fderiv ℝ (φ ∘ j)) y v w =
      (∑ k, ∑ l, fderiv ℝ (fun z => j z k) y v * fderiv ℝ (fun z => j z l) y w *
          fderiv ℝ (fderiv ℝ φ) (j y) (Pi.single k 1) (Pi.single l 1)) +
        ∑ k, fderiv ℝ (fderiv ℝ fun z => j z k) y v w * fderiv ℝ φ (j y) (Pi.single k 1) := by
    intro v w
    rw [fderiv_fderiv_comp hφ hj, apply_eq_sum_single (fderiv ℝ φ (j y))]
    simp_rw [hjk]
    congr 1
    have hflip : fderiv ℝ (fderiv ℝ φ) (j y) (fderiv ℝ j y v) (fderiv ℝ j y w) =
        ((fderiv ℝ (fderiv ℝ φ) (j y)).flip (fderiv ℝ j y w)) (fderiv ℝ j y v) := rfl
    rw [hflip, apply_eq_sum_single]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.flip_apply, apply_eq_sum_single, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [fderiv_apply_component hj1, fderiv_apply_component hj1]
    ring
  simp only [coordOp, h1, h2, Function.comp_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_mul, add_sub_cancel_right, add_mul]
  have e2 : ∀ (F : Fin n → Fin n → Fin N → ℝ),
      ∑ i, ∑ i', ∑ k, F i i' k = ∑ k, ∑ i, ∑ i', F i i' k := by
    intro F
    rw [Finset.sum_comm_cycle]
  have e1 : ∀ (F : Fin n → Fin n → Fin N → Fin N → ℝ),
      ∑ i, ∑ i', ∑ k, ∑ l, F i i' k l = ∑ k, ∑ l, ∑ i, ∑ i', F i i' k l := fun F => by
    rw [e2 fun i i' k => ∑ l, F i i' k l]
    exact Finset.sum_congr rfl fun k _ => e2 fun i i' l => F i i' k l
  rw [e1, e2, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin N)))
    (f := fun i k => b i * _)]
  simp only [mul_assoc, add_assoc]

end Parabolic
