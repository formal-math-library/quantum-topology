/-
The second covariant derivative of a nonnegative two-tensor at a null vector.
-/
import Canon.Lemmas.Riemannian.Coordinate.CovariantThree
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree

/-!
# The minimum principle for two-tensors, pointwise

* `Riemannian.Coord.lap_flatExtension_form`: the Laplacian of `S(w, w)`, `w` the flat extension of
  a null vector `v`, is `(g^il ∇_i ∇_l S)(v, v)`.
* `Riemannian.Coord.sum_lap2_nonneg_of_null`: if a symmetric two-tensor `S` is nonnegative near
  `y` and `S(v, v) = 0` at `y`, then `(g^il ∇_i ∇_l S)(v, v) ≥ 0` there.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The linear extension of `v` whose covariant derivative vanishes at `y`. -/
noncomputable def flatExtension (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (v : Fin n → ℝ) (j : Fin n) (z : Space n) : ℝ :=
  v j + ∑ a, (-∑ b, gamma g j a b y * v b) * (z a - y a)

/-- The extension has the prescribed value at the point. -/
theorem flatExtension_self (v : Fin n → ℝ) (j : Fin n) : flatExtension g y v j y = v j := by
  simp [flatExtension]

/-- The extension is smooth. -/
theorem contDiff_flatExtension (v : Fin n → ℝ) (j : Fin n) :
    ContDiff ℝ ∞ (flatExtension g y v j) :=
  contDiff_const.add (ContDiff.sum fun a _ => contDiff_const.mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a).contDiff.sub contDiff_const))

/-- The partial derivatives of the extension are constants. -/
theorem pd_flatExtension (v : Fin n → ℝ) (l j : Fin n) :
    pd l (flatExtension g y v j) = fun _ => -∑ b, gamma g j l b y * v b := by
  funext z
  have hp : ∀ a, HasFDerivAt (fun w : Space n => w a - y a)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a) z := fun a =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a).hasFDerivAt.sub_const (y a)
  have h : HasFDerivAt (flatExtension g y v j)
      (∑ a, (-∑ b, gamma g j a b y * v b) • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a) z :=
    (HasFDerivAt.fun_sum fun a _ => (hp a).const_mul _).const_add (v j)
  rw [pd, h.fderiv]
  simp [vec]

/-- The Laplacian of the values of a symmetric tensor on the flat extension of a null vector is
the Laplacian of the tensor on that vector. -/
theorem lap_flatExtension_form (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : Fin n → Fin n → Space n → ℝ} (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U)
    (hsym : ∀ z ∈ U, ∀ a b, S a b z = S b a z)
    {v : Fin n → ℝ} (hnull : ∀ a, ∑ b, S a b y * v b = 0) :
    lap g (fun z => ∑ a, ∑ b, flatExtension g y v a z * flatExtension g y v b z * S a b z) y =
      ∑ j, ∑ k, v j * v k *
        (∑ i, ∑ l, ginv g i l y * cov3 g (cov2 g S) i l j k y) := by
  set w := flatExtension g y v with hw
  set c : Fin n → Fin n → ℝ := fun l j => -∑ b, gamma g j l b y * v b with hc
  have hwc : ∀ l j, pd l (w j) = fun _ => c l j := fun l j => pd_flatExtension v l j
  have hw0 : ∀ j, w j y = v j := fun j => flatExtension_self v j
  have hws : ∀ j, ContDiffOn ℝ ∞ (w j) U := fun j => (contDiff_flatExtension v j).contDiffOn
  set f : Space n → ℝ := fun z => ∑ a, ∑ b, w a z * w b z * S a b z with hf
  have hfs : ContDiffOn ℝ ∞ f U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ((hws a).mul (hws b)).mul (hS a b)
  have hd : ∀ {h : Space n → ℝ}, ContDiffOn ℝ ∞ h U → ∀ z ∈ U, DifferentiableAt ℝ h z :=
    fun hh z hz => differentiableAt_of_contDiffOn hg.isOpen hh hz
  -- the first derivative
  have h1 : ∀ l, ∀ z ∈ U, pd l f z = ∑ a, ∑ b, ((c l a * w b z + w a z * c l b) * S a b z
      + w a z * w b z * pd l (S a b) z) := fun l z hz => by
    rw [hf, pd_sum (F := fun a z => ∑ b, w a z * w b z * S a b z) _ fun a _ =>
      DifferentiableAt.fun_sum fun b _ =>
        ((hd (hws a) z hz).mul (hd (hws b) z hz)).mul (hd (hS a b) z hz)]
    refine sum_congr rfl fun a _ => ?_
    rw [pd_sum (F := fun b z => w a z * w b z * S a b z) _ fun b _ =>
      ((hd (hws a) z hz).mul (hd (hws b) z hz)).mul (hd (hS a b) z hz)]
    refine sum_congr rfl fun b _ => ?_
    rw [pd_mul ((hd (hws a) z hz).fun_mul (hd (hws b) z hz)) (hd (hS a b) z hz),
      pd_mul (hd (hws a) z hz) (hd (hws b) z hz), hwc, hwc]
  -- the second derivative at the point
  have h2 : ∀ i l, pd i (pd l f) y = ∑ a, ∑ b, ((c l a * c i b + c i a * c l b) * S a b y
      + (c l a * v b + v a * c l b) * pd i (S a b) y + (c i a * v b + v a * c i b) * pd l (S a b) y
      + v a * v b * pd i (pd l (S a b)) y) := fun i l => by
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (h1 l)) i]
    have hd1 : ∀ a, DifferentiableAt ℝ (w a) y := fun a => hd (hws a) y hy
    have hdS : ∀ a b, DifferentiableAt ℝ (S a b) y := fun a b => hd (hS a b) y hy
    have hdP : ∀ a b, DifferentiableAt ℝ (pd l (S a b)) y := fun a b =>
      hd (contDiffOn_pd hg.isOpen (hS a b) l) y hy
    have hdc : ∀ a b, DifferentiableAt ℝ (fun z => c l a * w b z + w a z * c l b) y := fun a b =>
      ((hd1 b).const_mul _).add ((hd1 a).mul_const _)
    rw [pd_sum (F := fun a z => ∑ b, ((c l a * w b z + w a z * c l b) * S a b z
      + w a z * w b z * pd l (S a b) z)) _ fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hdc a b).mul (hdS a b)).add (((hd1 a).mul (hd1 b)).mul (hdP a b))]
    refine sum_congr rfl fun a _ => ?_
    rw [pd_sum (F := fun b z => (c l a * w b z + w a z * c l b) * S a b z
      + w a z * w b z * pd l (S a b) z) _ fun b _ =>
        ((hdc a b).mul (hdS a b)).add (((hd1 a).mul (hd1 b)).mul (hdP a b))]
    refine sum_congr rfl fun b _ => ?_
    rw [pd_add ((hdc a b).fun_mul (hdS a b)) (((hd1 a).fun_mul (hd1 b)).fun_mul (hdP a b)),
      pd_mul (hdc a b) (hdS a b), pd_mul ((hd1 a).fun_mul (hd1 b)) (hdP a b),
      pd_mul (hd1 a) (hd1 b), pd_add ((hd1 b).const_mul _) ((hd1 a).mul_const _),
      pd_const_mul (hd1 b), pd_mul (hd1 a) (differentiableAt_const _), pd_const, hwc, hwc]
    simp only [hw0]
    ring
  -- contractions with the null vector
  have hnull' : ∀ a, ∑ b, S b a y * v b = 0 := fun a => by simpa [hsym y hy _ a] using hnull a
  have hs1 : ∀ l, ∑ a, ∑ b, (c l a * v b + v a * c l b) * S a b y = 0 := fun l => by
    have e1 : ∑ a, ∑ b, c l a * v b * S a b y = 0 := by
      refine sum_eq_zero fun a _ => ?_
      simp only [mul_assoc, mul_comm (v _), ← mul_sum, hnull, mul_zero]
    have e2 : ∑ a, ∑ b, v a * c l b * S a b y = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun b _ => ?_
      calc ∑ a, v a * c l b * S a b y = c l b * ∑ a, S a b y * v a := by
            rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
        _ = 0 := by rw [hnull', mul_zero]
    simp only [add_mul, sum_add_distrib, e1, e2, add_zero]
  have hfirst : ∀ m, pd m f y = ∑ a, ∑ b, v a * v b * pd m (S a b) y := fun m => by
    simp only [h1 m y hy, hw0, sum_add_distrib, hs1, zero_add]
  -- the two sides agree
  have key : ∀ i l, hess g f i l y = ∑ j, ∑ k, v j * v k * cov3 g (cov2 g S) i l j k y := by
    intro i l
    -- a contraction with the symbols gives the derivative of the extension
    have eΓ : ∀ (a : Fin n) (X : Fin n → Fin n → ℝ),
        ∑ j, ∑ k, v j * v k * (∑ m, gamma g m a j y * X m k) =
          -∑ m, ∑ k, c a m * v k * X m k := fun a X => by
      simp only [hc, mul_sum, sum_mul, neg_mul, sum_neg_distrib, neg_neg]
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      refine sum_congr rfl fun m _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => by ring
    have eΓ' : ∀ (a : Fin n) (X : Fin n → Fin n → ℝ),
        ∑ j, ∑ k, v j * v k * (∑ m, gamma g m a k y * X j m) =
          -∑ j, ∑ m, v j * c a m * X j m := fun a X => by
      simp only [hc, mul_sum, sum_mul, neg_mul, mul_neg, sum_neg_distrib, neg_neg]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
    have hpC : ∀ j k, pd i (cov2 g S l j k) y = pd i (pd l (S j k)) y
        - (∑ m, pd i (gamma g m l j) y * S m k y + ∑ m, gamma g m l j y * pd i (S m k) y)
        - (∑ m, pd i (gamma g m l k) y * S j m y + ∑ m, gamma g m l k y * pd i (S j m) y) := by
      intro j k
      have h0 := hd (contDiffOn_pd hg.isOpen (hS j k) l) y hy
      have h3 : DifferentiableAt ℝ (fun z => ∑ m, gamma g m l j z * S m k z) y :=
        DifferentiableAt.fun_sum fun m _ =>
          (hd (contDiffOn_gamma hg m l j) y hy).mul (hd (hS m k) y hy)
      have h4 : DifferentiableAt ℝ (fun z => ∑ m, gamma g m l k z * S j m z) y :=
        DifferentiableAt.fun_sum fun m _ =>
          (hd (contDiffOn_gamma hg m l k) y hy).mul (hd (hS j m) y hy)
      rw [← pd_sum_gamma_mul hg hy (fun m => hd (hS m k) y hy) i l j,
        ← pd_sum_gamma_mul hg hy (fun m => hd (hS j m) y hy) i l k]
      show pd i (fun z => pd l (S j k) z - ∑ m, gamma g m l j z * S m k z
        - ∑ m, gamma g m l k z * S j m z) y = _
      rw [pd_sub (h0.fun_sub h3) h4, pd_sub h0 h3]
    have z1 : ∀ (X : Fin n → Fin n → ℝ),
        ∑ j, ∑ k, v j * v k * (∑ m, X m j * S m k y) = 0 := fun X => by
      refine sum_eq_zero fun j _ => ?_
      calc ∑ k, v j * v k * (∑ m, X m j * S m k y)
          = ∑ m, v j * X m j * ∑ k, S m k y * v k := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
        _ = 0 := by simp [hnull]
    have z2 : ∀ (X : Fin n → Fin n → ℝ),
        ∑ j, ∑ k, v j * v k * (∑ m, X m k * S j m y) = 0 := fun X => by
      rw [sum_comm]
      refine sum_eq_zero fun k _ => ?_
      calc ∑ j, v j * v k * (∑ m, X m k * S j m y)
          = ∑ m, v k * X m k * ∑ j, S j m y * v j := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hnull']
    have z3 : ∀ (C : Fin n → ℝ), ∑ j, ∑ k, v j * v k * (∑ m, C m * cov2 g S m j k y) =
        ∑ m, C m * pd m f y := fun C => by
      have e : ∀ m, ∑ j, ∑ k, v j * v k * cov2 g S m j k y = pd m f y := fun m => by
        simp only [hfirst, cov2, mul_sub, sum_sub_distrib]
        rw [z1 fun p j => gamma g p m j y, z2 fun p k => gamma g p m k y]
        ring
      simp only [← e, mul_sum]
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
    have hcΓ : ∀ b p, ∑ k, gamma g p b k y * v k = -c b p := fun b p => by simp [hc]
    have z4 : ∀ (a b : Fin n), ∑ m, ∑ k, c a m * v k * (∑ p, gamma g p b k y * S m p y) =
        -∑ m, ∑ p, c a m * c b p * S m p y := fun a b => by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun m _ => ?_
      calc ∑ k, c a m * v k * (∑ p, gamma g p b k y * S m p y)
          = ∑ p, c a m * S m p y * ∑ k, gamma g p b k y * v k := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
        _ = _ := by
            rw [← sum_neg_distrib]
            exact sum_congr rfl fun p _ => by rw [hcΓ]; ring
    have z5 : ∀ (a b : Fin n), ∑ j, ∑ m, v j * c a m * (∑ p, gamma g p b j y * S p m y) =
        -∑ p, ∑ m, c b p * c a m * S p m y := fun a b => by
      rw [sum_comm, ← sum_neg_distrib]
      conv_rhs =>
        simp only [← sum_neg_distrib]
        rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      calc ∑ j, v j * c a m * (∑ p, gamma g p b j y * S p m y)
          = ∑ p, c a m * S p m y * ∑ j, gamma g p b j y * v j := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
        _ = _ := by exact sum_congr rfl fun p _ => by rw [hcΓ]; ring
    have z6 : ∀ (a b : Fin n), ∑ m, ∑ k, c a m * v k * (∑ p, gamma g p b m y * S p k y) = 0 :=
      fun a b => by
      refine sum_eq_zero fun m _ => ?_
      calc ∑ k, c a m * v k * (∑ p, gamma g p b m y * S p k y)
          = ∑ p, c a m * gamma g p b m y * ∑ k, S p k y * v k := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun k _ => by ring
        _ = 0 := by simp [hnull]
    have z7 : ∀ (a b : Fin n), ∑ j, ∑ m, v j * c a m * (∑ p, gamma g p b m y * S j p y) = 0 :=
      fun a b => by
      rw [sum_comm]
      refine sum_eq_zero fun m _ => ?_
      calc ∑ j, v j * c a m * (∑ p, gamma g p b m y * S j p y)
          = ∑ p, c a m * gamma g p b m y * ∑ j, S j p y * v j := by
            simp only [mul_sum]
            rw [sum_comm]
            exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
        _ = 0 := by simp [hnull']
    have hRHS : ∑ j, ∑ k, v j * v k * cov3 g (cov2 g S) i l j k y =
        ∑ j, ∑ k, v j * v k * pd i (pd l (S j k)) y
          + (∑ m, ∑ k, c l m * v k * pd i (S m k) y + ∑ j, ∑ m, v j * c l m * pd i (S j m) y)
          - ∑ m, gamma g m i l y * pd m f y
          + (∑ m, ∑ k, c i m * v k * pd l (S m k) y + ∑ m, ∑ p, c i m * c l p * S m p y)
          + (∑ j, ∑ m, v j * c i m * pd l (S j m) y + ∑ p, ∑ m, c l p * c i m * S p m y) := by
      simp only [cov3, mul_sub, sum_sub_distrib, z3 fun m => gamma g m i l y,
        eΓ i fun m k => cov2 g S l m k y, eΓ' i fun j m => cov2 g S l j m y]
      simp only [hpC, cov2, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
        z1 fun m j => pd i (gamma g m l j) y, z2 fun m k => pd i (gamma g m l k) y,
        eΓ l fun m k => pd i (S m k) y, eΓ' l fun j m => pd i (S j m) y, z4, z5, z6, z7]
      ring
    have hLHS : hess g f i l y =
        ∑ j, ∑ k, v j * v k * pd i (pd l (S j k)) y
          + (∑ m, ∑ k, c l m * v k * pd i (S m k) y + ∑ j, ∑ m, v j * c l m * pd i (S j m) y)
          - ∑ m, gamma g m i l y * pd m f y
          + (∑ m, ∑ k, c i m * v k * pd l (S m k) y + ∑ m, ∑ p, c i m * c l p * S m p y)
          + (∑ j, ∑ m, v j * c i m * pd l (S j m) y + ∑ p, ∑ m, c l p * c i m * S p m y) := by
      rw [hess, cov1, h2]
      simp only [add_mul, sum_add_distrib]
      ring
    rw [hLHS, hRHS]
  change lap g f y = ∑ j, ∑ k, v j * v k *
    (∑ i, ∑ l, ginv g i l y * cov3 g (cov2 g S) i l j k y)
  simp only [lap, key, mul_sum]
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring

/-- **The Laplacian of a nonnegative tensor is nonnegative on a null vector.** -/
theorem sum_lap2_nonneg_of_null (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : Fin n → Fin n → Space n → ℝ} (hS : ∀ a b, ContDiffOn ℝ ∞ (S a b) U)
    (hsym : ∀ z ∈ U, ∀ a b, S a b z = S b a z)
    (hpos : ∀ᶠ z in 𝓝 y, ∀ w : Fin n → ℝ, 0 ≤ ∑ a, ∑ b, w a * w b * S a b z)
    {v : Fin n → ℝ} (hv : ∑ a, ∑ b, v a * v b * S a b y = 0)
    (hnull : ∀ a, ∑ b, S a b y * v b = 0) :
    0 ≤ ∑ j, ∑ k, v j * v k *
      (∑ i, ∑ l, ginv g i l y * cov3 g (cov2 g S) i l j k y) := by
  rw [← lap_flatExtension_form hg hy hS hsym hnull]
  have hf : ContDiffOn ℝ ∞
      (fun z => ∑ a, ∑ b, flatExtension g y v a z * flatExtension g y v b z * S a b z) U :=
    ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ =>
      ((contDiff_flatExtension v a).contDiffOn.mul (contDiff_flatExtension v b).contDiffOn).mul
        (hS a b)
  refine lap_nonneg_of_isLocalMin hg hy
    ((hf.contDiffAt (hg.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)) ?_
  filter_upwards [hpos] with z hz
  simp only [flatExtension_self, hv]
  exact hz fun a => flatExtension g y v a z

end Coord

end Riemannian
