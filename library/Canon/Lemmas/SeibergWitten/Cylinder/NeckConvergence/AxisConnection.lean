/-
Covariant derivatives of complex functions on three-space along the axes.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.NeckConvergence.SlabBernstein

/-!
# A connection on the trivial line bundle of three-space

For real functions `A · k` the derivative of a complex function `u` along the `k`-th axis is
corrected to `∂ u - i A u`.  The second derivatives commute up to the curl of `A`.  So half the
Laplacian of `|u|²` is the square of the covariant derivative plus the pairing with the covariant
Laplacian, and the same identity for the derivatives of `u` gives a lower bound of the Laplacian
of that square when the Laplacian of `u` is a real multiple of `u`.

## Main definitions and results

* `SeibergWitten.Cylinder.covAxis`, `SeibergWitten.Cylinder.axisCurl`,
  `SeibergWitten.Cylinder.covLap`, `SeibergWitten.Cylinder.covSq`.
* `SeibergWitten.Cylinder.sum_axisDeriv_normSq`: the Laplacian of `|u|²`.
* `SeibergWitten.Cylinder.covSq_laplacian_ge`: that of the square of the derivative.
-/

open scoped Topology ContDiff ComplexConjugate
open Set Filter Complex

noncomputable section

namespace SeibergWitten.Cylinder

/-- It commutes with linear maps. -/
theorem axisDeriv_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (P : W →L[ℝ] V) {f : (Fin 3 → ℝ) → W}
    (hf : Differentiable ℝ f) (k : Fin 3) :
    axisDeriv k (fun y => P (f y)) = fun y => P (axisDeriv k f y) := by
  funext y
  rw [axisDeriv, fderiv_fun_comp y P.differentiableAt (hf y), P.fderiv]
  rfl

variable {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {u v : (Fin 3 → ℝ) → ℂ}

/-- The covariant derivative along the `k`-th axis. -/
def covAxis (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (k : Fin 3) (u : (Fin 3 → ℝ) → ℂ) (y : Fin 3 → ℝ) : ℂ :=
  axisDeriv k u y - I * A y k * u y

/-- The curl of the connection. -/
def axisCurl (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (l k : Fin 3) (y : Fin 3 → ℝ) : ℝ :=
  axisDeriv l (fun z => A z k) y - axisDeriv k (fun z => A z l) y

/-- The covariant Laplacian. -/
def covLap (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℂ) (y : Fin 3 → ℝ) : ℂ :=
  ∑ k, covAxis A k (covAxis A k u) y

/-- The square of the covariant derivative. -/
def covSq (A : (Fin 3 → ℝ) → Fin 3 → ℝ) (u : (Fin 3 → ℝ) → ℂ) (y : Fin 3 → ℝ) : ℝ :=
  ∑ k, normSq (covAxis A k u y)

/-- The square is not negative. -/
theorem covSq_nonneg (y : Fin 3 → ℝ) : 0 ≤ covSq A u y :=
  Finset.sum_nonneg fun _ _ => normSq_nonneg _

/-- It bounds every derivative. -/
theorem norm_covAxis_le (k : Fin 3) (y : Fin 3 → ℝ) :
    ‖covAxis A k u y‖ ≤ Real.sqrt (covSq A u y) := by
  rw [Complex.norm_def]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (fun j _ => normSq_nonneg (covAxis A j u y)) (Finset.mem_univ k))

variable (hA : ContDiff ℝ ∞ A)
include hA

/-- A component of the connection is smooth. -/
theorem contDiff_component (k : Fin 3) : ContDiff ℝ ∞ fun y => A y k :=
  (contDiff_apply ℝ ℝ k).comp hA

/-- The curl is smooth. -/
theorem contDiff_axisCurl (l k : Fin 3) : ContDiff ℝ ∞ (axisCurl A l k) :=
  (contDiff_axisDeriv (contDiff_component hA k) (by simp) l).sub
    (contDiff_axisDeriv (contDiff_component hA l) (by simp) k)

/-- The covariant derivative is smooth. -/
theorem contDiff_covAxis (hu : ContDiff ℝ ∞ u) (k : Fin 3) : ContDiff ℝ ∞ (covAxis A k u) :=
  (contDiff_axisDeriv hu (by simp) k).sub
    ((contDiff_const.mul (ofRealCLM.contDiff.comp (contDiff_component hA k))).mul hu)

/-- So is the square. -/
theorem contDiff_covSq (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (covSq A u) := by
  refine ContDiff.sum fun k _ => ?_
  have h := contDiff_covAxis hA hu k
  exact ((reCLM.contDiff.comp h).mul (reCLM.contDiff.comp h)).add
    ((imCLM.contDiff.comp h).mul (imCLM.contDiff.comp h))

omit hA in
/-- It depends on the function near the point only. -/
theorem covAxis_congr {y : Fin 3 → ℝ} (h : u =ᶠ[𝓝 y] v) (k : Fin 3) :
    covAxis A k u y = covAxis A k v y := by
  rw [covAxis, covAxis, axisDeriv_congr h, h.self_of_nhds]

omit hA in
/-- Of a sum. -/
theorem covAxis_add (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) (k : Fin 3) :
    covAxis A k (fun y => u y + v y) = fun y => covAxis A k u y + covAxis A k v y := by
  funext y
  simp only [covAxis, axisDeriv_add hu hv]
  ring

omit hA in
/-- Of a product with a function. -/
theorem covAxis_mul {c : (Fin 3 → ℝ) → ℂ} (hc : Differentiable ℝ c) (hu : Differentiable ℝ u)
    (k : Fin 3) :
    covAxis A k (fun y => c y * u y) = fun y => axisDeriv k c y * u y + c y * covAxis A k u y := by
  funext y
  simp only [covAxis, axisDeriv_mul hc hu]
  ring

/-- The commutator is the curl. -/
theorem covAxis_comm (hu : ContDiff ℝ ∞ u) (l k : Fin 3) :
    covAxis A l (covAxis A k u) =
      fun y => covAxis A k (covAxis A l u) y + -(I * axisCurl A l k y) * u y := by
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hAd : ∀ j, Differentiable ℝ fun y => A y j := fun j =>
    (contDiff_component hA j).differentiable (by simp)
  have hAc : ∀ j, Differentiable ℝ fun y => (A y j : ℂ) := fun j =>
    ofRealCLM.differentiable.comp (hAd j)
  have hdA : ∀ i j, axisDeriv i (fun y => (A y j : ℂ)) =
      fun y => ((axisDeriv i (fun z => A z j) y : ℝ) : ℂ) := fun i j =>
    axisDeriv_clm ofRealCLM (hAd j) i
  have hexp : ∀ i j, axisDeriv i (covAxis A j u) = fun y => axisDeriv i (axisDeriv j u) y +
      -I * (((axisDeriv i (fun z => A z j) y : ℝ) : ℂ) * u y + A y j * axisDeriv i u y) := by
    intro i j
    rw [show covAxis A j u = fun y => axisDeriv j u y + -I * ((A y j : ℂ) * u y) from
      funext fun y => by rw [covAxis]; ring,
      axisDeriv_add ((contDiff_axisDeriv (m := 1) hu2 (by norm_num) j).differentiable (by norm_num))
        (((hAc j).fun_mul hud).const_mul _) i,
      axisDeriv_mul (differentiable_const _) ((hAc j).fun_mul hud) i, axisDeriv_mul (hAc j) hud i,
      axisDeriv_const, hdA]
    funext y
    ring
  funext y
  show axisDeriv l (covAxis A k u) y - _ = axisDeriv k (covAxis A l u) y - _ + _
  rw [hexp, hexp, covAxis, covAxis]
  beta_reduce
  rw [axisDeriv_comm hu2 l k y]
  simp only [axisCurl, Complex.ofReal_sub]
  ring

/-- The Laplacian of a derivative. -/
theorem covLap_covAxis (hu : ContDiff ℝ ∞ u) (k : Fin 3) (y : Fin 3 → ℝ) :
    covLap A (covAxis A k u) y = covAxis A k (covLap A u) y +
      ∑ l, (-2 * (I * axisCurl A l k y) * covAxis A l u y +
        -(I * axisDeriv l (axisCurl A l k) y) * u y) := by
  have h1 := fun j => contDiff_covAxis hA hu j
  have hd : ∀ {f : (Fin 3 → ℝ) → ℂ}, ContDiff ℝ ∞ f → Differentiable ℝ f :=
    fun h => h.differentiable (by simp)
  have hFd : ∀ l, Differentiable ℝ fun z => -(I * (axisCurl A l k z : ℂ)) := fun l =>
    ((ofRealCLM.differentiable.comp ((contDiff_axisCurl hA l k).differentiable (by simp))
      ).const_mul I).neg
  have hF : ∀ l, axisDeriv l (fun z => -(I * (axisCurl A l k z : ℂ))) y =
      -(I * axisDeriv l (axisCurl A l k) y) := fun l => by
    have hc := congrFun (axisDeriv_clm ofRealCLM
      ((contDiff_axisCurl hA l k).differentiable (by simp)) l) y
    rw [show (fun z => -(I * (axisCurl A l k z : ℂ))) = fun z => -I * ofRealCLM (axisCurl A l k z)
      from funext fun z => by simp,
      axisDeriv_mul (differentiable_const _)
        (show Differentiable ℝ fun z => ofRealCLM (axisCurl A l k z) from
          ofRealCLM.differentiable.comp ((contDiff_axisCurl hA l k).differentiable (by simp))) l,
      axisDeriv_const]
    dsimp only
    rw [hc]
    simp
  have hterm : ∀ l, covAxis A l (covAxis A l (covAxis A k u)) y =
      covAxis A k (covAxis A l (covAxis A l u)) y +
        (-2 * (I * axisCurl A l k y) * covAxis A l u y +
          -(I * axisDeriv l (axisCurl A l k) y) * u y) := fun l => by
    rw [covAxis_comm hA hu l k, covAxis_add (hd (contDiff_covAxis hA (h1 l) k))
      ((hFd l).fun_mul (hd hu)) l, covAxis_mul (hFd l) (hd hu) l]
    simp only [covAxis_comm hA (h1 l) l k, hF]
    ring
  have hsum : covAxis A k (covLap A u) y = ∑ l, covAxis A k (covAxis A l (covAxis A l u)) y := by
    have h2 := fun l => hd (contDiff_covAxis hA (h1 l) l)
    rw [show covLap A u = fun z => covAxis A 0 (covAxis A 0 u) z + covAxis A 1 (covAxis A 1 u) z +
      covAxis A 2 (covAxis A 2 u) z from funext fun z => by simp [covLap, Fin.sum_univ_three],
      covAxis_add ((h2 0).fun_add (h2 1)) (h2 2) k, covAxis_add (h2 0) (h2 1) k,
      Fin.sum_univ_three]
  rw [covLap, Finset.sum_congr rfl fun l _ => hterm l, Finset.sum_add_distrib, hsum]

omit hA in
/-- The derivative of the squared norm. -/
theorem axisDeriv_normSq (hu : Differentiable ℝ u) (k : Fin 3) :
    axisDeriv k (fun y => normSq (u y)) = fun y => 2 * (conj (u y) * covAxis A k u y).re := by
  have hr : Differentiable ℝ fun y => (u y).re := reCLM.differentiable.comp hu
  have hi : Differentiable ℝ fun y => (u y).im := imCLM.differentiable.comp hu
  rw [show (fun y => normSq (u y)) = fun y => (u y).re * (u y).re + (u y).im * (u y).im from
    funext fun y => normSq_apply _, axisDeriv_add (hr.fun_mul hr) (hi.fun_mul hi),
    axisDeriv_mul hr hr, axisDeriv_mul hi hi,
    show axisDeriv k (fun y => (u y).re) = _ from axisDeriv_clm reCLM hu k,
    show axisDeriv k (fun y => (u y).im) = _ from axisDeriv_clm imCLM hu k]
  funext y
  simp [covAxis]
  ring

/-- The second derivative of the squared norm. -/
theorem axisDeriv2_normSq (hu : ContDiff ℝ ∞ u) (k : Fin 3) :
    axisDeriv k (axisDeriv k fun y => normSq (u y)) = fun y =>
      2 * (normSq (covAxis A k u y) + (conj (u y) * covAxis A k (covAxis A k u) y).re) := by
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hvd : Differentiable ℝ (covAxis A k u) :=
    (contDiff_covAxis hA hu k).differentiable (by simp)
  have hcd : Differentiable ℝ fun y => conj (u y) := Complex.conjCLE.differentiable.comp hud
  have hmd := hcd.fun_mul hvd
  rw [axisDeriv_normSq (A := A) hud k,
    axisDeriv_mul (differentiable_const _) (show Differentiable ℝ
      fun y => (conj (u y) * covAxis A k u y).re from reCLM.differentiable.comp hmd) k,
    axisDeriv_const, show axisDeriv k (fun y => (conj (u y) * covAxis A k u y).re) = _ from
      axisDeriv_clm reCLM hmd k, axisDeriv_mul hcd hvd k,
    show axisDeriv k (fun y => conj (u y)) = _ from
      axisDeriv_clm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hud k]
  funext y
  simp [covAxis, normSq_apply]
  ring

/-- **The Laplacian of the squared norm.** -/
theorem sum_axisDeriv_normSq (hu : ContDiff ℝ ∞ u) (y : Fin 3 → ℝ) :
    ∑ k, axisDeriv k (axisDeriv k fun z => normSq (u z)) y =
      2 * (covSq A u y + (conj (u y) * covLap A u y).re) := by
  simp only [axisDeriv2_normSq hA hu, covSq, covLap, Finset.mul_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]

/-- The Laplacian of the square of the derivative. -/
theorem sum_axisDeriv_covSq (hu : ContDiff ℝ ∞ u) (y : Fin 3 → ℝ) :
    ∑ l, axisDeriv l (axisDeriv l (covSq A u)) y = 2 * ∑ k, (covSq A (covAxis A k u) y +
      (conj (covAxis A k u y) * covLap A (covAxis A k u) y).re) := by
  have hn : ∀ k, ContDiff ℝ ∞ fun z => normSq (covAxis A k u z) := fun k => by
    have h := contDiff_covAxis hA hu k
    exact ((reCLM.contDiff.comp h).mul (reCLM.contDiff.comp h)).add
      ((imCLM.contDiff.comp h).mul (imCLM.contDiff.comp h))
  have hnd := fun k => (hn k).differentiable (by simp)
  have hnd' := fun l k => (contDiff_axisDeriv (m := ∞) (hn k) (by simp) l).differentiable (by simp)
  have hG : covSq A u = fun z => normSq (covAxis A 0 u z) + normSq (covAxis A 1 u z) +
      normSq (covAxis A 2 u z) := funext fun z => by simp [covSq, Fin.sum_univ_three]
  have hl : ∀ l, axisDeriv l (axisDeriv l (covSq A u)) y =
      ∑ k, axisDeriv l (axisDeriv l fun z => normSq (covAxis A k u z)) y := fun l => by
    rw [hG, axisDeriv_add ((hnd 0).fun_add (hnd 1)) (hnd 2) l, axisDeriv_add (hnd 0) (hnd 1) l,
      axisDeriv_add ((hnd' l 0).fun_add (hnd' l 1)) (hnd' l 2) l,
      axisDeriv_add (hnd' l 0) (hnd' l 1) l, Fin.sum_univ_three]
  rw [Finset.sum_congr rfl fun l _ => hl l, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => sum_axisDeriv_normSq hA (contDiff_covAxis hA hu k) y

/-- The derivative of the square is bounded by it and the second derivatives. -/
theorem axisDeriv_covSq_sq_le (hu : ContDiff ℝ ∞ u) (l : Fin 3) (y : Fin 3 → ℝ) :
    axisDeriv l (covSq A u) y ^ 2 ≤ 4 * covSq A u y * ∑ k, covSq A (covAxis A k u) y := by
  have hn : ∀ k, Differentiable ℝ fun z => normSq (covAxis A k u z) := fun k => by
    have h := (contDiff_covAxis hA hu k).differentiable (by simp)
    simp only [normSq_apply]
    exact ((reCLM.differentiable.comp h).fun_mul (reCLM.differentiable.comp h)).fun_add
      ((imCLM.differentiable.comp h).fun_mul (imCLM.differentiable.comp h))
  have hd : axisDeriv l (covSq A u) y =
      ∑ k, 2 * (conj (covAxis A k u y) * covAxis A l (covAxis A k u) y).re := by
    rw [show covSq A u = fun z => normSq (covAxis A 0 u z) + normSq (covAxis A 1 u z) +
      normSq (covAxis A 2 u z) from funext fun z => by simp [covSq, Fin.sum_univ_three],
      axisDeriv_add ((hn 0).fun_add (hn 1)) (hn 2) l, axisDeriv_add (hn 0) (hn 1) l,
      Fin.sum_univ_three]
    simp only [axisDeriv_normSq (A := A) ((contDiff_covAxis hA hu _).differentiable (by simp))]
  have hle : |axisDeriv l (covSq A u) y| ≤
      2 * ∑ k, ‖covAxis A k u y‖ * ‖covAxis A l (covAxis A k u) y‖ := by
    rw [hd, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ?_) two_pos.le
    rw [norm_mul, Complex.norm_conj]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => ‖covAxis A k u y‖)
    fun k => ‖covAxis A l (covAxis A k u) y‖
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [sq_abs, mul_pow] at h1
  have h2 : ∑ k, ‖covAxis A l (covAxis A k u) y‖ ^ 2 ≤ ∑ k, covSq A (covAxis A k u) y :=
    Finset.sum_le_sum fun k _ => by
      rw [← normSq_eq_norm_sq]
      exact Finset.single_le_sum (fun j _ => normSq_nonneg (covAxis A j (covAxis A k u) y))
        (Finset.mem_univ l)
  have h3 : ∑ k, ‖covAxis A k u y‖ ^ 2 = covSq A u y :=
    Finset.sum_congr rfl fun k _ => (normSq_eq_norm_sq _).symm
  rw [h3] at hcs
  nlinarith [mul_le_mul_of_nonneg_left h2 (covSq_nonneg (A := A) (u := u) y)]

/-- **The Laplacian of the square of the derivative**, when that of `u` is a real multiple of
`u`. -/
theorem covSq_laplacian_ge (hu : ContDiff ℝ ∞ u) {p : (Fin 3 → ℝ) → ℝ} (hp : ContDiff ℝ ∞ p)
    {y : Fin 3 → ℝ} (heq : covLap A u =ᶠ[𝓝 y] fun z => (p z : ℂ) * u z) {P D : ℝ}
    (hpb : |p y| ≤ P) (hFb : ∀ l k, |axisCurl A l k y| ≤ P)
    (hpd : ∀ k, |axisDeriv k p y| ≤ D) (hFd : ∀ l k, |axisDeriv l (axisCurl A l k) y| ≤ D) :
    2 * (∑ k, covSq A (covAxis A k u) y - 21 * P * covSq A u y -
        12 * D * ‖u y‖ * Real.sqrt (covSq A u y)) ≤
      ∑ l, axisDeriv l (axisDeriv l (covSq A u)) y := by
  have hP : 0 ≤ P := (abs_nonneg _).trans hpb
  have hD : 0 ≤ D := (abs_nonneg _).trans (hpd 0)
  set s := Real.sqrt (covSq A u y)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s * s = covSq A u y := Real.mul_self_sqrt (covSq_nonneg y)
  have hk : ∀ k, -(7 * P * (s * s) + 4 * D * ‖u y‖ * s) ≤
      (conj (covAxis A k u y) * covLap A (covAxis A k u) y).re := fun k => by
    have hsm : covAxis A k (covLap A u) y =
        ((axisDeriv k p y : ℝ) : ℂ) * u y + (p y : ℂ) * covAxis A k u y := by
      rw [covAxis_congr heq,
        covAxis_mul (c := fun z => (p z : ℂ))
          (ofRealCLM.differentiable.comp (hp.differentiable (by simp)))
          (hu.differentiable (by simp)) k]
      exact congrArg (fun c : ℂ => c * u y + (p y : ℂ) * covAxis A k u y)
        (congrFun (axisDeriv_clm ofRealCLM (hp.differentiable (by simp)) k) y)
    have hb : ‖covLap A (covAxis A k u) y‖ ≤ 4 * D * ‖u y‖ + 7 * P * s := by
      rw [covLap_covAxis hA hu k y, hsm]
      have ha := fun j => norm_covAxis_le (A := A) (u := u) j y
      have hl : ∀ l : Fin 3, ‖-2 * (I * axisCurl A l k y) * covAxis A l u y +
          -(I * axisDeriv l (axisCurl A l k) y) * u y‖ ≤ 2 * P * s + D * ‖u y‖ := fun l => by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [neg_mul, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_I, one_mul,
            Complex.norm_real, Real.norm_eq_abs, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hFb l k) (ha l) (norm_nonneg _) hP) two_pos.le
        · simp only [neg_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
            Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hFd l k) (norm_nonneg _)
      have h0 : ‖((axisDeriv k p y : ℝ) : ℂ) * u y + (p y : ℂ) * covAxis A k u y‖ ≤
          D * ‖u y‖ + P * s := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hpd k) (norm_nonneg _)
        · rw [norm_mul, Complex.norm_real]
          exact mul_le_mul hpb (ha k) (norm_nonneg _) hP
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add h0 ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hl l))).trans ?_
      simp
      linarith
    have h := (Complex.abs_re_le_norm
      (conj (covAxis A k u y) * covLap A (covAxis A k u) y))
    rw [norm_mul, Complex.norm_conj] at h
    have h' := mul_le_mul (norm_covAxis_le (A := A) (u := u) k y) hb (norm_nonneg _) hs
    linarith [(abs_le.1 (h.trans h')).1]
  rw [sum_axisDeriv_covSq hA hu y, Finset.sum_add_distrib]
  have hsum : ∑ _k : Fin 3, -(7 * P * (s * s) + 4 * D * ‖u y‖ * s) ≤
      ∑ k, (conj (covAxis A k u y) * covLap A (covAxis A k u) y).re :=
    Finset.sum_le_sum fun k _ => hk k
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  push_cast at hsum
  rw [← hs2]
  linarith

end SeibergWitten.Cylinder
