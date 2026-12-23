/-
The Laplacian of a Rayleigh quotient at an eigenvector.
-/
import Canon.Lemmas.Riemannian.Coordinate.MetricCompatibility
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Coordinate.RicciVariation

/-!
# Testing a two-tensor on a vector extended with vanishing covariant derivative

Let `v` be an eigenvector at `y₀` of a symmetric two-tensor `S` with respect to the metric `g`.
Extend it linearly in the coordinates with `∇V = 0` at `y₀`.  Then the Laplacian of the quotient
`S(V, V) / g(V, V)` at `y₀` is `(ΔS)(v, v) / g(v, v)`: this carries the maximum principle for
eigenvalues back to scalar functions.

* `Riemannian.Coord.form`: the value of a square array on two vectors.
* `Riemannian.Coord.parallelExt`: the extension of the vector.
* `Riemannian.Coord.lap_quotient_parallelExt`: the Laplacian of the quotient.
-/

open scoped ContDiff Topology
open Filter Set

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The value `∑ A_ij u^i w^j` of a square array on two vectors. -/
def form (A : Fin n → Fin n → ℝ) (u w : Fin n → ℝ) : ℝ := ∑ i, ∑ j, A i j * (u i * w j)

/-- The form is linear in the array. -/
theorem form_sum {ι : Type*} [Fintype ι] (G : ι → ℝ) (A : ι → Fin n → Fin n → ℝ)
    (u w : Fin n → ℝ) : form (fun i j => ∑ k, G k * A k i j) u w = ∑ k, G k * form (A k) u w := by
  simp only [form, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => by ring

/-- The form is odd in the first vector. -/
theorem form_neg_left (A : Fin n → Fin n → ℝ) (u w : Fin n → ℝ) :
    form A (fun i => -u i) w = -form A u w := by
  simp [form, Finset.sum_neg_distrib]

/-- The form is odd in the second vector. -/
theorem form_neg_right (A : Fin n → Fin n → ℝ) (u w : Fin n → ℝ) :
    form A u (fun i => -w i) = -form A u w := by
  simp [form, Finset.sum_neg_distrib]

/-- The form vanishes when the array annihilates the second vector. -/
theorem form_eq_zero_right {A : Fin n → Fin n → ℝ} {v : Fin n → ℝ}
    (h : ∀ i, ∑ j, A i j * v j = 0) (u : Fin n → ℝ) : form A u v = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← mul_zero (u i), ← h i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The form vanishes when the array annihilates the first vector. -/
theorem form_eq_zero_left {A : Fin n → Fin n → ℝ} {v : Fin n → ℝ}
    (h : ∀ j, ∑ i, A i j * v i = 0) (w : Fin n → ℝ) : form A v w = 0 := by
  rw [form, Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (w j), ← h j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The vector `Γ(∂_a, u)` at `z`. -/
noncomputable def gammaVec (a : Fin n) (u : Fin n → ℝ) (z : Space n) (i : Fin n) : ℝ :=
  ∑ j, gamma g i a j z * u j

/-- The linear extension of `v` from `y₀` with vanishing covariant derivative there. -/
noncomputable def parallelExt (y₀ : Space n) (v : Fin n → ℝ) (z : Space n) (i : Fin n) : ℝ :=
  v i - ∑ a, gammaVec g a v y₀ i * (z a - y₀ a)

variable {g} {U : Set (Space n)} {y : Space n} {S : Fin n → Fin n → Space n → ℝ} {v : Fin n → ℝ}

/-- The extension takes the given value. -/
theorem parallelExt_self (y : Space n) (v : Fin n → ℝ) : parallelExt g y v y = v := by
  funext i
  simp [parallelExt]

/-- The extension is smooth. -/
theorem contDiff_parallelExt (y : Space n) (v : Fin n → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ fun z => parallelExt g y v z i :=
  contDiff_const.sub <| ContDiff.sum fun _ _ =>
    contDiff_const.mul ((contDiff_piLp_apply 2).sub contDiff_const)

/-- The partial derivatives of the extension. -/
theorem pd_parallelExt (y z : Space n) (v : Fin n → ℝ) (b i : Fin n) :
    pd b (fun z => parallelExt g y v z i) z = -gammaVec g b v y i := by
  have hd : HasFDerivAt (fun z => parallelExt g y v z i)
      (-∑ a, gammaVec g a v y i • (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a)) z :=
    (HasFDerivAt.fun_sum fun a _ => ((((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) a).hasFDerivAt
      (x := z))).sub_const (y a)).const_mul (gammaVec g a v y i)).const_sub (v i)
  rw [pd, hd.fderiv]
  simp [vec]

/-- The derivative of the value of a smooth array on two smooth vector fields. -/
theorem pd_form {A : Space n → Fin n → Fin n → ℝ} {u w : Space n → Fin n → ℝ} {z : Space n}
    (hA : ∀ i j, DifferentiableAt ℝ (fun z => A z i j) z)
    (hu : ∀ i, DifferentiableAt ℝ (fun z => u z i) z)
    (hw : ∀ i, DifferentiableAt ℝ (fun z => w z i) z) (a : Fin n) :
    pd a (fun z => form (A z) (u z) (w z)) z =
      form (fun i j => pd a (fun z => A z i j) z) (u z) (w z) +
      form (A z) (fun i => pd a (fun z => u z i) z) (w z) +
      form (A z) (u z) (fun i => pd a (fun z => w z i) z) := by
  simp only [form]
  rw [pd_sum (F := fun i z => ∑ j, A z i j * (u z i * w z j)) _ fun i _ =>
    DifferentiableAt.fun_sum fun j _ => (hA i j).mul ((hu i).mul (hw j)),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_sum (F := fun j z => A z i j * (u z i * w z j)) _ fun j _ =>
    (hA i j).mul ((hu i).mul (hw j)), ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : DifferentiableAt ℝ (fun z => u z i * w z j) z := (hu i).mul (hw j)
  rw [pd_mul (hA i j) hm, pd_mul (hu i) (hw j)]
  ring

/-- The covariant derivative of a two-tensor on two constant vectors. -/
theorem form_cov2 (S : Fin n → Fin n → Space n → ℝ) (b : Fin n) (u w : Fin n → ℝ)
    (z : Space n) :
    form (fun i j => cov2 g S b i j z) u w = form (fun i j => pd b (S i j) z) u w -
      form (fun i j => S i j z) (gammaVec g b u z) w -
      form (fun i j => S i j z) u (gammaVec g b w z) := by
  simp only [form, cov2, gammaVec, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
    Finset.mul_sum]
  congr 1
  · congr 1
    conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun m _ => by ring
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

/-- The value of a smooth two-tensor on the extension is smooth. -/
theorem contDiffOn_form_parallelExt (hS : ∀ i j, ContDiffOn ℝ ∞ (S i j) U) (y : Space n)
    (v : Fin n → ℝ) :
    ContDiffOn ℝ ∞ (fun z => form (fun i j => S i j z) (parallelExt g y v z)
      (parallelExt g y v z)) U :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    (hS i j).mul ((contDiff_parallelExt y v i).contDiffOn.mul
      (contDiff_parallelExt y v j).contDiffOn)

/-- At the base point the derivative of the value on the extension is the covariant derivative. -/
theorem pd_form_parallelExt (hU : IsOpen U) (hS : ∀ i j, ContDiffOn ℝ ∞ (S i j) U) (hy : y ∈ U)
    (v : Fin n → ℝ) (b : Fin n) :
    pd b (fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z)) y =
      form (fun i j => cov2 g S b i j y) v v := by
  have hV : ∀ i, DifferentiableAt ℝ (fun z => parallelExt g y v z i) y := fun i =>
    (contDiff_parallelExt y v i).differentiable (by simp) y
  rw [pd_form (A := fun z i j => S i j z) (fun i j => differentiableAt_of_contDiffOn hU (hS i j) hy)
    hV hV, parallelExt_self, form_cov2]
  simp only [pd_parallelExt, form_neg_left, form_neg_right]
  ring

/-- At the base point the Hessian of the value of `S` on the extension of `v` is the second
covariant derivative of `S` on `v`, if `S` annihilates `v` there. -/
theorem hess_form_parallelExt (hg : IsMetricOn g U) (hS : ∀ i j, ContDiffOn ℝ ∞ (S i j) U)
    (hy : y ∈ U) (hr : ∀ i, ∑ j, S i j y * v j = 0) (hl : ∀ j, ∑ i, S i j y * v i = 0)
    (a b : Fin n) :
    hess g (fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z)) a b y =
      form (fun i j => cov3 g (cov2 g S) a b i j y) v v := by
  have hU := hg.isOpen
  have hV : ∀ i z, DifferentiableAt ℝ (fun z => parallelExt g y v z i) z := fun i z =>
    (contDiff_parallelExt y v i).differentiable (by simp) z
  have hd : ∀ i j, ∀ z ∈ U, DifferentiableAt ℝ (S i j) z := fun i j z hz =>
    differentiableAt_of_contDiffOn hU (hS i j) hz
  have hdd : ∀ i j, DifferentiableAt ℝ (pd b (S i j)) y := fun i j =>
    differentiableAt_of_contDiffOn hU (contDiffOn_pd hU (hS i j) b) hy
  have hG : ∀ i, DifferentiableAt ℝ (fun z => gammaVec g b v z i) y := fun i =>
    DifferentiableAt.fun_sum fun j _ =>
      (differentiableAt_of_contDiffOn hU (contDiffOn_gamma hg i b j) hy).mul_const _
  -- the first derivative near the base point
  have e : pd b (fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z))
      =ᶠ[𝓝 y] fun z => form (fun i j => pd b (S i j) z) (parallelExt g y v z) (parallelExt g y v z)
        + form (fun i j => S i j z) (fun i => -gammaVec g b v y i) (parallelExt g y v z)
        + form (fun i j => S i j z) (parallelExt g y v z) (fun i => -gammaVec g b v y i) := by
    filter_upwards [hU.mem_nhds hy] with z hz
    rw [pd_form (A := fun z i j => S i j z) (fun i j => hd i j z hz) (fun i => hV i z)
      (fun i => hV i z)]
    simp only [pd_parallelExt]
  have hform : ∀ {A : Space n → Fin n → Fin n → ℝ} {u w : Space n → Fin n → ℝ},
      (∀ i j, DifferentiableAt ℝ (fun z => A z i j) y) →
      (∀ i, DifferentiableAt ℝ (fun z => u z i) y) →
      (∀ i, DifferentiableAt ℝ (fun z => w z i) y) →
      DifferentiableAt ℝ (fun z => form (A z) (u z) (w z)) y := fun hA hu hw =>
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hA i j).mul ((hu i).mul (hw j))
  have h1 : pd a (pd b fun z =>
        form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z)) y =
      form (fun i j => pd a (pd b (S i j)) y) v v
        - form (fun i j => pd b (S i j) y) (gammaVec g a v y) v
        - form (fun i j => pd b (S i j) y) v (gammaVec g a v y)
        - form (fun i j => pd a (S i j) y) (gammaVec g b v y) v
        - form (fun i j => pd a (S i j) y) v (gammaVec g b v y)
        + form (fun i j => S i j y) (gammaVec g b v y) (gammaVec g a v y)
        + form (fun i j => S i j y) (gammaVec g a v y) (gammaVec g b v y) := by
    have f1 := hform hdd (fun i => hV i y) (fun i => hV i y)
    have f2 := hform (A := fun z i j => S i j z) (u := fun _ i => -gammaVec g b v y i)
      (fun i j => hd i j y hy) (fun i => differentiableAt_const _) (fun i => hV i y)
    have f3 := hform (A := fun z i j => S i j z) (w := fun _ i => -gammaVec g b v y i)
      (fun i j => hd i j y hy) (fun i => hV i y) (fun i => differentiableAt_const _)
    rw [pd_congr e, pd_add (f1.fun_add f2) f3, pd_add f1 f2,
      pd_form (A := fun z i j => pd b (S i j) z) hdd (fun i => hV i y) (fun i => hV i y),
      pd_form (A := fun z i j => S i j z) (u := fun _ i => -gammaVec g b v y i)
        (fun i j => hd i j y hy) (fun i => differentiableAt_const _) (fun i => hV i y),
      pd_form (A := fun z i j => S i j z) (w := fun _ i => -gammaVec g b v y i)
        (fun i j => hd i j y hy) (fun i => hV i y) (fun i => differentiableAt_const _)]
    simp only [parallelExt_self, pd_parallelExt, pd_const, form_neg_left, form_neg_right]
    have z0 : ∀ u w : Fin n → ℝ, form (fun i j => S i j y) (fun _ => 0) w = 0 ∧
        form (fun i j => S i j y) u (fun _ => 0) = 0 := fun u w => by simp [form]
    simp only [(z0 v v).1, (z0 v v).2]
    ring
  -- the covariant derivative on constant vectors
  have hc : DifferentiableAt ℝ (fun z => form (fun i j => pd b (S i j) z) v v) y :=
    hform hdd (fun i => differentiableAt_const _) (fun i => differentiableAt_const _)
  have h2 : form (fun i j => pd a (cov2 g S b i j) y) v v =
      form (fun i j => pd a (pd b (S i j)) y) v v
        - form (fun i j => pd a (S i j) y) (gammaVec g b v y) v
        - form (fun i j => pd a (S i j) y) v (gammaVec g b v y) := by
    have hcov : ∀ i j, DifferentiableAt ℝ (cov2 g S b i j) y := fun i j =>
      ((hdd i j).sub (DifferentiableAt.fun_sum fun k _ => (differentiableAt_of_contDiffOn hU
        (contDiffOn_gamma hg k b i) hy).mul (hd k j y hy))).sub
        (DifferentiableAt.fun_sum fun k _ => (differentiableAt_of_contDiffOn hU
        (contDiffOn_gamma hg k b j) hy).mul (hd i k y hy))
    have := pd_form (A := fun z i j => cov2 g S b i j z) (u := fun _ => v) (w := fun _ => v)
      hcov (fun i => differentiableAt_const _) (fun i => differentiableAt_const _) a
    simp only [pd_const] at this
    have z0 : ∀ A : Fin n → Fin n → ℝ, ∀ u, form A (fun _ => 0) u = 0 ∧ form A u (fun _ => 0) = 0 :=
      fun A u => by simp [form]
    simp only [(z0 _ v).1, (z0 _ v).2, add_zero] at this
    have f2 := hform (A := fun z i j => S i j z) (u := fun z => gammaVec g b v z) (w := fun _ => v)
      (fun i j => hd i j y hy) hG (fun i => differentiableAt_const _)
    have f3 := hform (A := fun z i j => S i j z) (u := fun _ => v) (w := fun z => gammaVec g b v z)
      (fun i j => hd i j y hy) (fun i => differentiableAt_const _) hG
    rw [← this, funext (form_cov2 S b v v),
      pd_sub (hc.fun_sub f2) f3, pd_sub hc f2,
      pd_form (A := fun z i j => S i j z) (u := fun z => gammaVec g b v z) (w := fun _ => v)
        (fun i j => hd i j y hy) hG (fun i => differentiableAt_const _),
      pd_form (A := fun z i j => S i j z) (u := fun _ => v) (w := fun z => gammaVec g b v z)
        (fun i j => hd i j y hy) (fun i => differentiableAt_const _) hG,
      pd_form (A := fun z i j => pd b (S i j) z) (u := fun _ => v) (w := fun _ => v)
        hdd (fun i => differentiableAt_const _) (fun i => differentiableAt_const _)]
    simp only [pd_const, (z0 _ v).1, (z0 _ v).2, (z0 _ (gammaVec g b v y)).1,
      (z0 _ (gammaVec g b v y)).2, form_eq_zero_right hr, form_eq_zero_left hl, add_zero]
  have h3 : form (fun i j => cov3 g (cov2 g S) a b i j y) v v =
      form (fun i j => pd a (cov2 g S b i j) y) v v -
        ∑ m, gamma g m a b y * form (fun i j => cov2 g S m i j y) v v -
        form (fun i j => cov2 g S b i j y) (gammaVec g a v y) v -
        form (fun i j => cov2 g S b i j y) v (gammaVec g a v y) := by
    simp only [form, cov3, gammaVec, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul,
      Finset.mul_sum]
    congr 1
    · congr 1
      · congr 1
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
      · conv_rhs => rw [Finset.sum_comm]; enter [2, j]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun m _ => by ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h2, form_cov2 S b, form_cov2 S b, hess, cov1, h1]
  simp only [pd_form_parallelExt hU hS hy, form_eq_zero_right hr, form_eq_zero_left hl]
  ring

/-- The second covariant derivative of the metric vanishes. -/
theorem cov3_cov2_gram (hg : IsMetricOn g U) (hy : y ∈ U) (a b i j : Fin n) :
    cov3 g (cov2 g (fun i j z => gram g z i j)) a b i j y = 0 := by
  have e : cov2 g (fun i j z => gram g z i j) b i j =ᶠ[𝓝 y] fun _ => 0 :=
    eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => cov2_gram hg hz b i j
  simp [cov3, pd_congr e, pd_const, cov2_gram hg hy]

/-- The second covariant derivative is linear. -/
theorem cov3_cov2_sub_const_mul (hg : IsMetricOn g U) {T : Fin n → Fin n → Space n → ℝ}
    (hS : ∀ i j, ContDiffOn ℝ ∞ (S i j) U) (hT : ∀ i j, ContDiffOn ℝ ∞ (T i j) U) (c : ℝ)
    (hy : y ∈ U) (a b i j : Fin n) :
    cov3 g (cov2 g (fun i j z => S i j z - c * T i j z)) a b i j y =
      cov3 g (cov2 g S) a b i j y - c * cov3 g (cov2 g T) a b i j y := by
  have hU := hg.isOpen
  have hp : ∀ m, ∀ z ∈ U, ∀ p q, pd m (fun z => S p q z - c * T p q z) z =
      pd m (S p q) z - c * pd m (T p q) z := fun m z hz p q => by
    rw [pd_sub (differentiableAt_of_contDiffOn hU (hS p q) hz)
      ((differentiableAt_of_contDiffOn hU (hT p q) hz).const_mul c),
      pd_const_mul (differentiableAt_of_contDiffOn hU (hT p q) hz)]
  have h2 : ∀ m p q, ∀ z ∈ U, cov2 g (fun i j z => S i j z - c * T i j z) m p q z =
      cov2 g S m p q z - c * cov2 g T m p q z := fun m p q z hz => by
    simp only [cov2, hp m z hz, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  have hc : ∀ {R : Fin n → Fin n → Space n → ℝ}, (∀ i j, ContDiffOn ℝ ∞ (R i j) U) →
      DifferentiableAt ℝ (cov2 g R b i j) y := fun hR => differentiableAt_of_contDiffOn hU
    (((contDiffOn_pd hU (hR i j) b).sub (ContDiffOn.sum fun k _ =>
      (contDiffOn_gamma hg k b i).mul (hR k j))).sub (ContDiffOn.sum fun k _ =>
      (contDiffOn_gamma hg k b j).mul (hR i k))) hy
  have e : cov2 g (fun i j z => S i j z - c * T i j z) b i j =ᶠ[𝓝 y]
      fun z => cov2 g S b i j z - c * cov2 g T b i j z :=
    eventually_of_mem (hU.mem_nhds hy) fun z hz => h2 b i j z hz
  simp only [cov3, pd_congr e, pd_sub (hc hS) ((hc hT).const_mul c), pd_const_mul (hc hT),
    h2 _ _ _ y hy, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  ring_nf

/-- **The Laplacian of the Rayleigh quotient at an eigenvector.**  If `S v = c g v` at `y`, then
near `y` the quotient of `S` by `g` on the extension of `v` is smooth, and at `y` it is `c` and
its Laplacian is `(ΔS)(v, v) / g(v, v)`. -/
theorem lap_quotient_parallelExt (hg : IsMetricOn g U) (hS : ∀ i j, ContDiffOn ℝ ∞ (S i j) U)
    (hy : y ∈ U) {c : ℝ} (hr : ∀ i, ∑ j, S i j y * v j = c * ∑ j, gram g y i j * v j)
    (hl : ∀ j, ∑ i, S i j y * v i = c * ∑ i, gram g y i j * v i)
    (hv : 0 < form (fun i j => gram g y i j) v v) :
    ∃ U' ⊆ U, IsOpen U' ∧ y ∈ U' ∧
      (∀ z ∈ U', 0 < form (fun i j => gram g z i j) (parallelExt g y v z) (parallelExt g y v z)) ∧
      ContDiffOn ℝ ∞ (fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z)
        / form (fun i j => gram g z i j) (parallelExt g y v z) (parallelExt g y v z)) U' ∧
      form (fun i j => S i j y) v v / form (fun i j => gram g y i j) v v = c ∧
      lap g (fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z)
        / form (fun i j => gram g z i j) (parallelExt g y v z) (parallelExt g y v z)) y =
        form (fun i j => lap2 g S i j y) v v / form (fun i j => gram g y i j) v v := by
  set Q := fun z => form (fun i j => S i j z) (parallelExt g y v z) (parallelExt g y v z) with hQ
  set D := fun z => form (fun i j => gram g z i j) (parallelExt g y v z) (parallelExt g y v z)
    with hD
  have hgr := contDiffOn_gram hg
  have hQs : ContDiffOn ℝ ∞ Q U := contDiffOn_form_parallelExt hS y v
  have hDs : ContDiffOn ℝ ∞ D U :=
    contDiffOn_form_parallelExt (S := fun i j z => gram g z i j) hgr y v
  set U' := U ∩ D ⁻¹' Ioi 0 with hU'
  have hU'o : IsOpen U' := hDs.continuousOn.isOpen_inter_preimage hg.isOpen isOpen_Ioi
  have hDy : D y = form (fun i j => gram g y i j) v v := by simp [D, parallelExt_self]
  have hy' : y ∈ U' := ⟨hy, by rw [mem_preimage, hDy]; exact hv⟩
  have hFs : ContDiffOn ℝ ∞ (fun z => Q z / D z) U' :=
    (hQs.mono inter_subset_left).div (hDs.mono inter_subset_left) fun z hz => ne_of_gt hz.2
  have hQy : Q y = c * D y := by
    simp only [Q, D, parallelExt_self, form, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc ∑ j, S i j y * (v i * v j) = v i * ∑ j, S i j y * v j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [hr i, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨U', inter_subset_left, hU'o, hy', fun z hz => hz.2, hFs, ?_, ?_⟩
  · have : Q y = form (fun i j => S i j y) v v := by simp [Q, parallelExt_self]
    rw [← this, hQy, hDy, mul_div_cancel_right₀ _ hv.ne']
  set T := fun i j z => S i j z - c * gram g z i j with hT
  have hTs : ∀ i j, ContDiffOn ℝ ∞ (T i j) U := fun i j =>
    (hS i j).sub (contDiffOn_const.mul (hgr i j))
  have hzr : ∀ i, ∑ j, T i j y * v j = 0 := fun i => by
    simp only [T, sub_mul, Finset.sum_sub_distrib, hr i, Finset.mul_sum, mul_assoc, sub_self]
  have hzl : ∀ j, ∑ i, T i j y * v i = 0 := fun j => by
    simp only [T, sub_mul, Finset.sum_sub_distrib, hl j, Finset.mul_sum, mul_assoc, sub_self]
  set F := (fun z => Q z / D z) - fun _ => c
  have hFc : ContDiffOn ℝ ∞ F U' := hFs.sub contDiffOn_const
  have hprod : (fun z => form (fun i j => T i j z) (parallelExt g y v z) (parallelExt g y v z))
      =ᶠ[𝓝 y] D * F := by
    filter_upwards [hU'o.mem_nhds hy'] with z hz
    have : D z * (Q z / D z - c) = Q z - c * D z := by
      rw [mul_sub, mul_div_cancel₀ _ (ne_of_gt hz.2)]
      ring
    rw [Pi.mul_apply, show F z = Q z / D z - c from rfl, this]
    simp only [T, Q, D, form, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
  have hF0 : F y = 0 := by
    simp only [F, Pi.sub_apply, hQy, mul_div_cancel_right₀ _ (hDy ▸ hv.ne'), sub_self]
  have hD1 : ∀ m, pd m D y = 0 := fun m => by
    rw [pd_form_parallelExt (S := fun i j z => gram g z i j) hg.isOpen hgr hy]
    simp [cov2_gram hg hy, form]
  have hess_F : ∀ a b, hess g (fun z => Q z / D z) a b y =
      form (fun i j => cov3 g (cov2 g S) a b i j y) v v / D y := by
    intro a b
    have h := hess_form_parallelExt hg hTs hy hzr hzl a b
    have hc : ∀ i j, cov3 g (cov2 g T) a b i j y = cov3 g (cov2 g S) a b i j y := fun i j => by
      show cov3 g (cov2 g (fun i j z => S i j z - c * gram g z i j)) a b i j y = _
      rw [cov3_cov2_sub_const_mul hg (T := fun i j z => gram g z i j) hS hgr c hy,
        cov3_cov2_gram hg hy, mul_zero, sub_zero]
    simp only [hc] at h
    rw [← h]
    have hcongr : hess g (fun z => form (fun i j => T i j z) (parallelExt g y v z)
        (parallelExt g y v z)) a b y = hess g (D * F) a b y := by
      simp only [hess, cov1, pd_congr hprod]
      rw [pd_congr (hprod.eventuallyEq_nhds.mono fun z hz => pd_congr hz b) a]
    have hFh : hess g F a b y = hess g (fun z => Q z / D z) a b y := by
      have hd : ∀ (m : Fin n), ∀ z ∈ U', pd m F z = pd m (fun z => Q z / D z) z := fun m z hz => by
        rw [pd_pi_sub (differentiableAt_of_contDiffOn hU'o hFs hz) (differentiableAt_const c),
          pd_const, sub_zero]
      simp only [hess, cov1, hd _ y hy',
        pd_congr (eventually_of_mem (hU'o.mem_nhds hy') (hd b)) a]
    rw [hcongr, hess_mul hU'o (hDs.mono inter_subset_left) hFc hy', hFh, hF0, hD1, hD1]
    field_simp [(hDy ▸ hv.ne' : D y ≠ 0)]
    ring
  have hl2 : form (fun i j => lap2 g S i j y) v v =
      ∑ a, ∑ b, ginv g a b y * form (fun i j => cov3 g (cov2 g S) a b i j y) v v := by
    have := form_sum (fun p : Fin n × Fin n => ginv g p.1 p.2 y)
      (fun p i j => cov3 g (cov2 g S) p.1 p.2 i j y) v v
    simpa only [lap2, Fintype.sum_prod_type] using this
  rw [lap, hl2, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by rw [hess_F, hDy, mul_div_assoc]

end Coord

end Riemannian
