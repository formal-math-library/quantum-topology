/-
The cubic density of a product of two maps into the units of a normed algebra.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.NoncommRing

/-!
# The cubic density of a product

For a map `f` into the units of a normed algebra with inverse `f'` put `a_v = f' ∂_v f`. For a
functional `T` with `T (a b) = T (b a)` the cubic density in the directions `u, s, t` is
`T (a_u [a_s, a_t])`. For a product `f = A γ` in which `A` does not depend on the direction `t` it
differs from `T (c [b_u, b_s])`, where `b_v = ∂_v γ γ'` and `c = b_t`, by the sum of three
derivatives: the formula of Polyakov and Wiegmann, for one simplex of parameters.

## Main results

* `Ptolemy.Cubic.density_mul`: the formula.
-/

noncomputable section

open scoped ContDiff

namespace Ptolemy.Cubic

variable {𝔸 V E : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The left logarithmic derivative `f' ∂_v f`. -/
def leftD (f f' : E → 𝔸) (v : E) (x : E) : 𝔸 :=
  f' x * fderiv ℝ f x v

/-- The right logarithmic derivative `∂_v f f'`. -/
def rightD (f f' : E → 𝔸) (v : E) (x : E) : 𝔸 :=
  fderiv ℝ f x v * f' x

/-- The cubic density in three directions. -/
def density (T : 𝔸 →L[ℝ] V) (f f' : E → 𝔸) (u s t : E) (x : E) : V :=
  T (leftD f f' u x * (leftD f f' s x * leftD f f' t x - leftD f f' t x * leftD f f' s x))

/-- Two smooth maps, inverse to each other at every point. -/
structure IsInversePair (f f' : E → 𝔸) : Prop where
  contDiff : ContDiff ℝ 2 f
  contDiff_inv : ContDiff ℝ 2 f'
  mul_inv : ∀ x, f x * f' x = 1
  inv_mul : ∀ x, f' x * f x = 1

variable {f f' A A' γ γ' : E → 𝔸}

lemma fderiv_mul_apply {g g' : E → 𝔸} {x : E} (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ g' x) (v : E) :
    fderiv ℝ (fun y => g y * g' y) x v = g x * fderiv ℝ g' x v + fderiv ℝ g x v * g' x := by
  rw [fderiv_fun_mul' hg hg']
  rfl

lemma IsInversePair.differentiableAt (h : IsInversePair f f') (x : E) :
    DifferentiableAt ℝ f x :=
  (h.contDiff.differentiable (by simp)).differentiableAt

lemma IsInversePair.differentiableAt_inv (h : IsInversePair f f') (x : E) :
    DifferentiableAt ℝ f' x :=
  (h.contDiff_inv.differentiable (by simp)).differentiableAt

lemma IsInversePair.fderiv_inv (h : IsInversePair f f') (x v : E) :
    fderiv ℝ f' x v = -(f' x * fderiv ℝ f x v * f' x) := by
  have h0 : fderiv ℝ (fun y => f y * f' y) x v = 0 := by simp [h.mul_inv]
  rw [fderiv_mul_apply (h.differentiableAt x) (h.differentiableAt_inv x)] at h0
  calc fderiv ℝ f' x v = f' x * f x * fderiv ℝ f' x v := by rw [h.inv_mul, one_mul]
    _ = _ := by rw [mul_assoc, eq_neg_of_add_eq_zero_left h0, mul_neg, mul_assoc]

lemma IsInversePair.mul (hA : IsInversePair A A') (hγ : IsInversePair γ γ') :
    IsInversePair (fun x => A x * γ x) fun x => γ' x * A' x where
  contDiff := hA.contDiff.mul hγ.contDiff
  contDiff_inv := hγ.contDiff_inv.mul hA.contDiff_inv
  mul_inv x := by rw [mul_assoc, ← mul_assoc (γ x), hγ.mul_inv, one_mul, hA.mul_inv]
  inv_mul x := by rw [mul_assoc, ← mul_assoc (A' x), hA.inv_mul, one_mul, hγ.inv_mul]

/-- The second derivative of a twice differentiable map, by vectors. -/
lemma differentiableAt_fderiv_apply {g : E → 𝔸} (hg : ContDiff ℝ 2 g) (v x : E) :
    DifferentiableAt ℝ (fun y => fderiv ℝ g y v) x :=
  (((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt).clm_apply
    (differentiableAt_const _)

/-- Second derivatives commute. -/
lemma fderiv_fderiv_comm {g : E → 𝔸} (hg : ContDiff ℝ 2 g) (u v x : E) :
    fderiv ℝ (fun y => fderiv ℝ g y v) x u = fderiv ℝ (fun y => fderiv ℝ g y u) x v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simp only [fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) u v

lemma IsInversePair.differentiableAt_rightD (h : IsInversePair f f') (v x : E) :
    DifferentiableAt ℝ (rightD f f' v) x :=
  (differentiableAt_fderiv_apply h.contDiff v x).mul (h.differentiableAt_inv x)

lemma IsInversePair.differentiableAt_leftD (h : IsInversePair f f') (v x : E) :
    DifferentiableAt ℝ (leftD f f' v) x :=
  (h.differentiableAt_inv x).mul (differentiableAt_fderiv_apply h.contDiff v x)

/-- The equation of Maurer and Cartan for the right logarithmic derivative. -/
lemma IsInversePair.fderiv_rightD (h : IsInversePair f f') (u v x : E) :
    fderiv ℝ (rightD f f' v) x u = fderiv ℝ (rightD f f' u) x v +
      (rightD f f' u x * rightD f f' v x - rightD f f' v x * rightD f f' u x) := by
  unfold rightD
  rw [fderiv_mul_apply (differentiableAt_fderiv_apply h.contDiff v x) (h.differentiableAt_inv x),
    fderiv_mul_apply (differentiableAt_fderiv_apply h.contDiff u x) (h.differentiableAt_inv x),
    h.fderiv_inv, h.fderiv_inv, fderiv_fderiv_comm h.contDiff u v x]
  noncomm_ring

/-- The equation of Maurer and Cartan for the left logarithmic derivative. -/
lemma IsInversePair.fderiv_leftD (h : IsInversePair f f') (u v x : E) :
    fderiv ℝ (leftD f f' v) x u = fderiv ℝ (leftD f f' u) x v -
      (leftD f f' u x * leftD f f' v x - leftD f f' v x * leftD f f' u x) := by
  unfold leftD
  rw [fderiv_mul_apply (h.differentiableAt_inv x) (differentiableAt_fderiv_apply h.contDiff v x),
    fderiv_mul_apply (h.differentiableAt_inv x) (differentiableAt_fderiv_apply h.contDiff u x),
    h.fderiv_inv, h.fderiv_inv, fderiv_fderiv_comm h.contDiff u v x]
  noncomm_ring

/-- A left logarithmic derivative does not vary in a direction in which the map is constant. -/
lemma IsInversePair.fderiv_leftD_eq_zero (h : IsInversePair f f') {t : E}
    (ht : ∀ x, fderiv ℝ f x t = 0) (v x : E) : fderiv ℝ (leftD f f' v) x t = 0 := by
  have hz : leftD f f' t = fun _ => 0 := funext fun y => by simp [leftD, ht]
  rw [h.fderiv_leftD t v x, hz]
  simp

variable (T : 𝔸 →L[ℝ] V)

/-- The derivative of the functional of a product. -/
lemma fderiv_apply_mul {g g' : E → 𝔸} {x : E} (hg : DifferentiableAt ℝ g x)
    (hg' : DifferentiableAt ℝ g' x) (v : E) :
    fderiv ℝ (fun y => T (g y * g' y)) x v =
      T (g x * fderiv ℝ g' x v) + T (fderiv ℝ g x v * g' x) := by
  rw [show (fun y => T (g y * g' y)) = T ∘ fun y => g y * g' y from rfl,
    fderiv_comp x T.differentiableAt (hg.fun_mul hg'), T.fderiv, ContinuousLinearMap.comp_apply,
    ← map_add, ← fderiv_mul_apply hg hg']

/-- **The formula of Polyakov and Wiegmann.** The cubic density of a product `A γ`, for `A`
constant in the direction `t`. -/
theorem density_mul (hA : IsInversePair A A') (hγ : IsInversePair γ γ')
    (hT : ∀ a b, T (a * b) = T (b * a)) (u s t : E) (ht : ∀ x, fderiv ℝ A x t = 0) (x : E) :
    density T (fun y => A y * γ y) (fun y => γ' y * A' y) u s t x =
      fderiv ℝ (fun y => T (rightD γ γ' t y * leftD A A' u y)) x s -
        fderiv ℝ (fun y => T (rightD γ γ' t y * leftD A A' s y)) x u -
        (fderiv ℝ (fun y => T (leftD A A' u y * rightD γ γ' s y)) x t -
          fderiv ℝ (fun y => T (leftD A A' s y * rightD γ γ' u y)) x t) +
        T (rightD γ γ' t x * (rightD γ γ' u x * rightD γ γ' s x -
          rightD γ γ' s x * rightD γ γ' u x)) := by
  set c := rightD γ γ' t x
  set bu := rightD γ γ' u x
  set bs := rightD γ γ' s x
  set au := leftD A A' u x
  set as := leftD A A' s x
  have hleft : ∀ v, leftD (fun y => A y * γ y) (fun y => γ' y * A' y) v x =
      γ' x * (leftD A A' v x + rightD γ γ' v x) * γ x := fun v => by
    rw [leftD, fderiv_mul_apply (hA.differentiableAt x) (hγ.differentiableAt x), leftD, rightD]
    rw [mul_add, mul_add, add_mul, add_comm]
    congr 1
    · simp only [mul_assoc]
    · simp only [mul_assoc]
      rw [← mul_assoc (A' x) (A x), hA.inv_mul, one_mul, hγ.inv_mul, mul_one]
  have hconj : ∀ a b e : 𝔸, T (γ' x * a * γ x * (γ' x * b * γ x * (γ' x * e * γ x))) =
      T (a * (b * e)) := fun a b e => by
    simp only [mul_assoc]
    rw [← mul_assoc (γ x) (γ' x), hγ.mul_inv, one_mul, ← mul_assoc (γ x) (γ' x), hγ.mul_inv,
      one_mul, hT (γ' x)]
    simp only [mul_assoc, hγ.mul_inv, mul_one]
  have hlt : leftD A A' t x = 0 := by simp [leftD, ht]
  have hlhs : density T (fun y => A y * γ y) (fun y => γ' y * A' y) u s t x =
      T ((au + bu) * ((as + bs) * c - c * (as + bs))) := by
    rw [density, hleft u, hleft s, hleft t, hlt, zero_add, mul_sub, map_sub, hconj, hconj,
      ← map_sub, ← mul_sub]
  rw [hlhs, fderiv_apply_mul T (hγ.differentiableAt_rightD t x) (hA.differentiableAt_leftD u x),
    fderiv_apply_mul T (hγ.differentiableAt_rightD t x) (hA.differentiableAt_leftD s x),
    fderiv_apply_mul T (hA.differentiableAt_leftD u x) (hγ.differentiableAt_rightD s x),
    fderiv_apply_mul T (hA.differentiableAt_leftD s x) (hγ.differentiableAt_rightD u x),
    hA.fderiv_leftD_eq_zero ht u, hA.fderiv_leftD_eq_zero ht s, hA.fderiv_leftD u s x,
    hγ.fderiv_rightD t s x, hγ.fderiv_rightD t u x]
  simp only [mul_add, add_mul, mul_sub, map_add, map_sub, zero_mul, map_zero, add_zero]
  have hlast : ∀ a b : 𝔸, T (a * (b * rightD γ γ' t x)) = T (rightD γ γ' t x * (a * b)) :=
    fun a b => by rw [← mul_assoc, hT]
  have hmiddle : ∀ a b : 𝔸, T (a * (rightD γ γ' t x * b)) = T (rightD γ γ' t x * (b * a)) :=
    fun a b => by rw [hT a, mul_assoc]
  simp only [c, bu, bs, au, as, hlast, hmiddle, hT (fderiv ℝ (rightD γ γ' t) x _)]
  abel

end Ptolemy.Cubic
