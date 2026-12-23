/-
Every singular string link has a complete resolution: near each double point the first branch is
pushed off the second one along their common normal, by a bump function of the parameter of the
curve times a bounded odd function of the parameter of the family.
-/
import Canon.Tangle.SingularStringLink
import Canon.Lemmas.Tangle.OfStrands
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.MetricSpace.Thickening

open Set Filter Topology
open scoped ContDiff

namespace TangleB

/-! ### Cross products in `ℝ³` -/

/-- The cross product of two vectors of `ℝ³`. -/
def cross (a b : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (a.2.1 * b.2.2 - a.2.2 * b.2.1, a.2.2 * b.1 - a.1 * b.2.2, a.1 * b.2.1 - a.2.1 * b.1)

/-- The linear functional `x ↦ v · x` on `ℝ³`. -/
def dotL (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
    (v.2.1 • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
      v.2.2 • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The value of the functional `TangleB.dotL v` in coordinates. -/
theorem dotL_apply (v x : ℝ × ℝ × ℝ) :
    dotL v x = v.1 * x.1 + v.2.1 * x.2.1 + v.2.2 * x.2.2 := by
  simp [dotL]
  ring

/-- The triple product is the scalar product of the cross product of the first two vectors with
the third one. -/
theorem tripleProduct_eq_dotL_cross (a b c : ℝ × ℝ × ℝ) :
    tripleProduct a b c = dotL (cross a b) c := by
  simp only [tripleProduct, dotL_apply, cross, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
  simp
  ring

/-- The cross product is orthogonal to its first factor. -/
theorem dotL_cross_left (a b : ℝ × ℝ × ℝ) : dotL (cross a b) a = 0 := by
  simp only [dotL_apply, cross]
  ring

/-- The cross product is orthogonal to its second factor. -/
theorem dotL_cross_right (a b : ℝ × ℝ × ℝ) : dotL (cross a b) b = 0 := by
  simp only [dotL_apply, cross]
  ring

/-- The cross product of two linearly independent vectors does not vanish. -/
theorem cross_ne_zero {a b : ℝ × ℝ × ℝ} (hab : LinearIndependent ℝ ![a, b]) : cross a b ≠ 0 := by
  intro h0
  have h1 := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0
  have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0
  simp only [cross, Prod.fst_zero, Prod.snd_zero] at h1 h2 h3
  rw [LinearIndependent.pair_iff] at hab
  have key : ∀ s t : ℝ, s * a.1 + t * b.1 = 0 → s * a.2.1 + t * b.2.1 = 0 →
      s * a.2.2 + t * b.2.2 = 0 → s = 0 ∧ t = 0 := by
    intro s t e1 e2 e3
    apply hab s t
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simpa using by assumption
  have k1 := key b.1 (-a.1) (by ring) (by linarith) (by linarith)
  have k2 := key b.2.1 (-a.2.1) (by linarith) (by ring) (by linarith)
  have k3 := key b.2.2 (-a.2.2) (by linarith) (by linarith) (by ring)
  have ha : a = 0 :=
    Prod.ext (by simpa using k1.2) (Prod.ext (by simpa using k2.2) (by simpa using k3.2))
  have := hab 1 0 (by simp [ha])
  exact one_ne_zero this.1

/-- The cross product of two linearly independent vectors has positive square. -/
theorem dotL_cross_self_pos {a b : ℝ × ℝ × ℝ} (hab : LinearIndependent ℝ ![a, b]) :
    0 < dotL (cross a b) (cross a b) := by
  have hne := cross_ne_zero hab
  rw [dotL_apply]
  have : (cross a b).1 ≠ 0 ∨ (cross a b).2.1 ≠ 0 ∨ (cross a b).2.2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (Prod.ext hcon.1 (Prod.ext hcon.2.1 hcon.2.2))
  rcases this with h | h | h
  · have := mul_self_pos.mpr h
    nlinarith [mul_self_nonneg (cross a b).2.1, mul_self_nonneg (cross a b).2.2]
  · have := mul_self_pos.mpr h
    nlinarith [mul_self_nonneg (cross a b).1, mul_self_nonneg (cross a b).2.2]
  · have := mul_self_pos.mpr h
    nlinarith [mul_self_nonneg (cross a b).2.1, mul_self_nonneg (cross a b).1]

/-- `(b × (a × b)) · a = |a × b|²`. -/
theorem dotL_cross_cross_left (a b : ℝ × ℝ × ℝ) :
    dotL (cross b (cross a b)) a = dotL (cross a b) (cross a b) := by
  simp only [dotL_apply, cross]
  ring

/-- `((a × b) × a) · b = |a × b|²`. -/
theorem dotL_cross_cross_right (a b : ℝ × ℝ × ℝ) :
    dotL (cross (cross a b) a) b = dotL (cross a b) (cross a b) := by
  simp only [dotL_apply, cross]
  ring

/-- The derivative of the scalar product of a fixed vector with a curve. -/
theorem hasDerivAt_dotL {γ : ℝ → ℝ × ℝ × ℝ} {γ' : ℝ × ℝ × ℝ} {t : ℝ} (v : ℝ × ℝ × ℝ)
    (h : HasDerivAt γ γ' t) : HasDerivAt (fun t => dotL v (γ t)) (dotL v γ') t :=
  (dotL v).hasFDerivAt.comp_hasDerivAt t h

/-! ### Two transversal curves meet once -/

/-- Near a point where it has a derivative, a function differs from its linear approximation by
at most `ε` times the displacement. -/
private theorem eventually_abs_sub_le_of_hasDerivAt {f : ℝ → ℝ} {f' t₀ ε : ℝ}
    (hf : HasDerivAt f f' t₀) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, |f t - f t₀ - (t - t₀) * f'| ≤ ε * |t - t₀| := by
  have h := (hasDerivAt_iff_isLittleO.mp hf).def hε
  filter_upwards [h] with t ht
  simpa [Real.norm_eq_abs] using ht

/-- Let `f t₀ = g s₀` and `f₂ t₀ = g₂ s₀`, where `f` and `g₂` have derivative `D > 0` and `g` and
`f₂` have derivative `0` at these points. Then near `(t₀, s₀)` the equations `f t = g s` and
`f₂ t = g₂ s` hold together only at `(t₀, s₀)`. -/
theorem eventually_eq_of_cross_derivs {f g f₂ g₂ : ℝ → ℝ} {t₀ s₀ D : ℝ} (hD : 0 < D)
    (hf : HasDerivAt f D t₀) (hg : HasDerivAt g 0 s₀) (hf₂ : HasDerivAt f₂ 0 t₀)
    (hg₂ : HasDerivAt g₂ D s₀) (h0 : f t₀ = g s₀) (h0₂ : f₂ t₀ = g₂ s₀) :
    ∀ᶠ x : ℝ × ℝ in 𝓝 (t₀, s₀), f x.1 = g x.2 → f₂ x.1 = g₂ x.2 → x = (t₀, s₀) := by
  have hD4 : 0 < D / 4 := by positivity
  have e1 := (eventually_abs_sub_le_of_hasDerivAt hf hD4).prod_inl_nhds s₀
  have e2 := (eventually_abs_sub_le_of_hasDerivAt hg hD4).prod_inr_nhds t₀
  have e3 := (eventually_abs_sub_le_of_hasDerivAt hf₂ hD4).prod_inl_nhds s₀
  have e4 := (eventually_abs_sub_le_of_hasDerivAt hg₂ hD4).prod_inr_nhds t₀
  filter_upwards [e1, e2, e3, e4] with x h1 h2 h3 h4 hfg hfg₂
  obtain ⟨t, s⟩ := x
  simp only at h1 h2 h3 h4 hfg hfg₂
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4
  have ht : D * |t - t₀| ≤ D / 4 * |t - t₀| + D / 4 * |s - s₀| := by
    rcases abs_cases (t - t₀) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have hs : D * |s - s₀| ≤ D / 4 * |s - s₀| + D / 4 * |t - t₀| := by
    rcases abs_cases (s - s₀) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> nlinarith
  have ht0 : |t - t₀| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [abs_nonneg (s - s₀)]
  have hs0 : |s - s₀| ≤ 0 := by
    by_contra hcon
    push Not at hcon
    nlinarith [abs_nonneg (t - t₀)]
  have ht1 : t = t₀ := by
    have := abs_nonpos_iff.mp ht0
    linarith
  have hs1 : s = s₀ := by
    have := abs_nonpos_iff.mp hs0
    linarith
  rw [ht1, hs1]

/-! ### The push family -/

namespace SingularStringLink

variable {n k : ℕ} {p : Fin n → ℝ} (K : SingularStringLink p k)

/-- The velocity of a branch of a singular string link at a double point. -/
noncomputable def vel (j : Fin k) (b : Bool) : ℝ × ℝ × ℝ :=
  deriv (K.strand (K.branch j b).1) (K.branch j b).2

/-- The common normal of the two branches at a double point. -/
noncomputable def normal (j : Fin k) : ℝ × ℝ × ℝ :=
  cross (K.vel j true) (K.vel j false)

/-- The common normal at a double point does not vanish. -/
theorem normal_ne_zero (j : Fin k) : K.normal j ≠ 0 :=
  cross_ne_zero (K.transversal j)

/-- The common normal at a double point has positive square. -/
theorem dotL_normal_normal_pos (j : Fin k) : 0 < dotL (K.normal j) (K.normal j) :=
  dotL_cross_self_pos (K.transversal j)

/-- The family of curves that pushes, for each double point, the first branch off the second one
along their common normal, by the amount `c * u j / (1 + u j ^ 2)` times a bump function
`φ j` of the parameter of the first branch. -/
noncomputable def push (c : ℝ) (φ : Fin k → ℝ → ℝ) (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    ℝ × ℝ × ℝ :=
  K.strand i t + ∑ j, if (K.branch j true).1 = i then
    (c * (u j / (1 + u j ^ 2)) * φ j t) • K.normal j else 0

/-- The conditions on the radius `ρ`, the size `c` and the bump functions `φ` under which the
family `K.push c φ` unfolds the singular string link `K`. -/
structure IsPushData (ρ c : ℝ) (φ : Fin k → ℝ → ℝ) : Prop where
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  contDiff : ∀ j, ContDiff ℝ ∞ (φ j)
  one : ∀ j, φ j (K.branch j true).2 = 1
  zero : ∀ j t, ρ / 2 ≤ |t - (K.branch j true).2| → φ j t = 0
  abs_le : ∀ j t, |φ j t| ≤ 1
  mem : ∀ j b t, |t - (K.branch j b).2| < ρ → t ∈ Ioo (0 : ℝ) 1
  disjoint : ∀ j b j' b' t, (K.branch j b).1 = (K.branch j' b').1 →
    |t - (K.branch j b).2| < ρ → |t - (K.branch j' b').2| < ρ → j = j' ∧ b = b'
  pos : ∀ j t, |t - (K.branch j true).2| < ρ →
    0 < dotL (cross (K.vel j false) (K.normal j)) (deriv (K.strand (K.branch j true).1) t)
  unique : ∀ j t s (μ : ℝ), |t - (K.branch j true).2| < ρ → |s - (K.branch j false).2| < ρ →
    K.strand (K.branch j true).1 t + μ • K.normal j = K.strand (K.branch j false).1 s →
    t = (K.branch j true).2 ∧ s = (K.branch j false).2
  box : ∀ j t x, |t - (K.branch j true).2| ≤ ρ / 2 →
    dist x (K.strand (K.branch j true).1 t) ≤ c * ∑ j, ‖K.normal j‖ →
    x ∈ TangleB.openBox 1 K.height
  far : ∀ j t (q : Fin n × ℝ) x y, |t - (K.branch j true).2| ≤ ρ / 2 → q.2 ∈ Icc (0 : ℝ) 1 →
    ¬ (q.1 = (K.branch j true).1 ∧ |q.2 - (K.branch j true).2| < ρ) →
    ¬ (q.1 = (K.branch j false).1 ∧ |q.2 - (K.branch j false).2| < ρ) →
    dist x (K.strand (K.branch j true).1 t) ≤ c * ∑ j, ‖K.normal j‖ →
    dist y (K.strand q.1 q.2) ≤ c * ∑ j, ‖K.normal j‖ → x ≠ y

variable {K} {ρ c : ℝ} {φ : Fin k → ℝ → ℝ}

/-- The function `u / (1 + u ^ 2)` is bounded by `1`. -/
private theorem abs_div_one_add_sq_le_one (u : ℝ) : |u / (1 + u ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + u ^ 2), div_le_one (by positivity)]
  rcases abs_cases u with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;>
    nlinarith [sq_nonneg (u - 1), sq_nonneg (u + 1)]

/-- A pushed curve stays within `c * ∑ j, ‖K.normal j‖` of the string. -/
theorem IsPushData.dist_push_le (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (i : Fin n) (t : ℝ) :
    dist (K.push c φ u i t) (K.strand i t) ≤ c * ∑ j, ‖K.normal j‖ := by
  rw [push, dist_eq_norm, add_sub_cancel_left, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  split_ifs
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hD.c_pos]
    have h1 := abs_div_one_add_sq_le_one (u j)
    have h2 := hD.abs_le j t
    have hc := hD.c_pos.le
    have h3 : |u j / (1 + u j ^ 2)| * |φ j t| ≤ 1 := by
      calc |u j / (1 + u j ^ 2)| * |φ j t| ≤ 1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc c * |u j / (1 + u j ^ 2)| * |φ j t| * ‖K.normal j‖
        = c * (|u j / (1 + u j ^ 2)| * |φ j t|) * ‖K.normal j‖ := by ring
      _ ≤ c * 1 * ‖K.normal j‖ := by gcongr
      _ = c * ‖K.normal j‖ := by ring
  · rw [norm_zero]
    exact mul_nonneg hD.c_pos.le (norm_nonneg _)

/-- Near the parameter of the first branch of the `j`-th double point only the `j`-th push
acts. -/
theorem IsPushData.push_eq_of_near (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (j : Fin k) {t : ℝ}
    (ht : |t - (K.branch j true).2| < ρ) :
    K.push c φ u (K.branch j true).1 t =
      K.strand (K.branch j true).1 t + (c * (u j / (1 + u j ^ 2)) * φ j t) • K.normal j := by
  rw [push, Finset.sum_eq_single j, if_pos rfl]
  · intro j' _ hj'
    split_ifs with hi
    · have hz : φ j' t = 0 := by
        apply hD.zero
        by_contra hcon
        push Not at hcon
        exact hj' (hD.disjoint j' true j true t hi (by linarith [hD.ρ_pos]) ht).1
      rw [hz, mul_zero, zero_smul]
    · rfl
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Away from the parameters of the first branches the curves are not moved. -/
theorem IsPushData.push_eq_of_far (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) {i : Fin n} {t : ℝ}
    (ht : ∀ j, (K.branch j true).1 = i → ρ / 2 ≤ |t - (K.branch j true).2|) :
    K.push c φ u i t = K.strand i t := by
  rw [push, Finset.sum_eq_zero, add_zero]
  intro j _
  split_ifs with hi
  · rw [hD.zero j t (ht j hi), mul_zero, zero_smul]
  · rfl

/-- Near the parameter of the second branch of a double point the curves are not moved. -/
theorem IsPushData.push_eq_of_near_false (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (j : Fin k)
    {t : ℝ} (ht : |t - (K.branch j false).2| < ρ) :
    K.push c φ u (K.branch j false).1 t = K.strand (K.branch j false).1 t := by
  apply hD.push_eq_of_far
  intro j' hi
  by_contra hcon
  push Not at hcon
  have := (hD.disjoint j' true j false t hi (by linarith [hD.ρ_pos]) ht).2
  exact Bool.noConfusion this

/-- The initial points are not moved. -/
theorem IsPushData.push_zero (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (i : Fin n) :
    K.push c φ u i 0 = K.strand i 0 := by
  apply hD.push_eq_of_far
  intro j _
  by_contra hcon
  push Not at hcon
  have := (hD.mem j true 0 (by linarith [hD.ρ_pos])).1
  exact lt_irrefl _ this

/-- The final points are not moved. -/
theorem IsPushData.push_one (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (i : Fin n) :
    K.push c φ u i 1 = K.strand i 1 := by
  apply hD.push_eq_of_far
  intro j _
  by_contra hcon
  push Not at hcon
  have := (hD.mem j true 1 (by linarith [hD.ρ_pos])).2
  exact lt_irrefl _ this

/-! ### The push family unfolds the singular string link -/

/-- The push family is jointly smooth. -/
theorem contDiff_push (K : SingularStringLink p k) (c : ℝ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (i : Fin n) :
    ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => K.push c φ x.1 i x.2 := by
  unfold push
  refine ((K.strand_contDiff i).comp contDiff_snd).add (ContDiff.sum fun j _ => ?_)
  split_ifs
  · have hden : ∀ x : (Fin k → ℝ) × ℝ, 1 + x.1 j ^ 2 ≠ 0 := fun x => by positivity
    have h1 : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => x.1 j :=
      (contDiff_apply ℝ ℝ j).comp contDiff_fst
    have h2 : ContDiff ℝ ∞ fun x : (Fin k → ℝ) × ℝ => φ j x.2 := (hφ j).comp contDiff_snd
    exact ((contDiff_const.mul (h1.div (contDiff_const.add (h1.pow 2)) hden)).mul h2).smul
      contDiff_const
  · exact contDiff_const

/-- Each curve of the push family is smooth. -/
theorem contDiff_push_right (K : SingularStringLink p k) (c : ℝ) {φ : Fin k → ℝ → ℝ}
    (hφ : ∀ j, ContDiff ℝ ∞ (φ j)) (u : Fin k → ℝ) (i : Fin n) :
    ContDiff ℝ ∞ (K.push c φ u i) :=
  (contDiff_push K c hφ i).comp (contDiff_prodMk_right u)

/-- At the parameter `0` the push family is the singular string link. -/
theorem push_zero_param (K : SingularStringLink p k) (c : ℝ) (φ : Fin k → ℝ → ℝ) (i : Fin n)
    (t : ℝ) : K.push c φ 0 i t = K.strand i t := by
  simp [push]

/-- The pushed curves are immersed. -/
theorem IsPushData.deriv_push_ne_zero (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : deriv (K.push c φ u i) t ≠ 0 := by
  by_cases hact : ∃ j, (K.branch j true).1 = i ∧ |t - (K.branch j true).2| < ρ
  · obtain ⟨j, rfl, hj⟩ := hact
    have hev : ∀ᶠ t' in 𝓝 t, dotL (cross (K.vel j false) (K.normal j))
        (K.strand (K.branch j true).1 t') =
        dotL (cross (K.vel j false) (K.normal j)) (K.push c φ u (K.branch j true).1 t') := by
      have hopen : {t' : ℝ | |t' - (K.branch j true).2| < ρ} ∈ 𝓝 t :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds hj
      filter_upwards [hopen] with t' ht'
      rw [hD.push_eq_of_near u j ht', map_add, map_smul, dotL_cross_right, smul_zero, add_zero]
    have hdiff : DifferentiableAt ℝ (K.push c φ u (K.branch j true).1) t :=
      (contDiff_push_right K c hD.contDiff u _).differentiable (by simp) t
    have h1 := hasDerivAt_dotL (cross (K.vel j false) (K.normal j)) hdiff.hasDerivAt
    have h2 := hasDerivAt_dotL (cross (K.vel j false) (K.normal j))
      ((K.strand_contDiff (K.branch j true).1).differentiable (by simp) t).hasDerivAt
    have heq := (h1.congr_of_eventuallyEq hev).unique h2
    intro h0
    rw [h0, map_zero] at heq
    have := hD.pos j t hj
    linarith
  · push Not at hact
    have hev : ∀ᶠ t' in 𝓝 t, K.push c φ u i t' = K.strand i t' := by
      have hall : ∀ j, ∀ᶠ t' in 𝓝 t,
          (K.branch j true).1 = i → ρ / 2 ≤ |t' - (K.branch j true).2| := by
        intro j
        by_cases hi : (K.branch j true).1 = i
        · have hlt : ρ / 2 < |t - (K.branch j true).2| := by linarith [hact j hi, hD.ρ_pos]
          have hopen : {t' : ℝ | ρ / 2 < |t' - (K.branch j true).2|} ∈ 𝓝 t :=
            (isOpen_lt continuous_const (by fun_prop)).mem_nhds hlt
          filter_upwards [hopen] with t' ht' _ using le_of_lt ht'
        · exact Filter.Eventually.of_forall fun t' h => absurd h hi
      filter_upwards [Filter.eventually_all.mpr hall] with t' ht'
      exact hD.push_eq_of_far u ht'
    rw [Filter.EventuallyEq.deriv_eq hev]
    exact K.strand_deriv_ne_zero i t ht

/-- The pushed curves stay in the open box. -/
theorem IsPushData.push_mem_openBox (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (i : Fin n)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : K.push c φ u i t ∈ TangleB.openBox 1 K.height := by
  by_cases hact : ∃ j, (K.branch j true).1 = i ∧ |t - (K.branch j true).2| < ρ / 2
  · obtain ⟨j, rfl, hj⟩ := hact
    exact hD.box j t _ hj.le (hD.dist_push_le u _ t)
  · push Not at hact
    rw [hD.push_eq_of_far u hact]
    exact K.strand_mem_openBox i t ht

/-- A point of a pushed curve near the first branch of the `j`-th double point coincides with
another point of the pushed curves only if the `j`-th coordinate of the parameter vanishes and the
two points are the two branches of the double point. -/
theorem IsPushData.eq_of_push_eq_of_near (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (j : Fin k)
    {t : ℝ} (ht : |t - (K.branch j true).2| < ρ / 2) (q' : Fin n × ℝ)
    (hq' : q'.2 ∈ Icc (0 : ℝ) 1)
    (heq : K.push c φ u (K.branch j true).1 t = K.push c φ u q'.1 q'.2) :
    ((K.branch j true).1, t) = q' ∨
      (u j = 0 ∧ ((K.branch j true).1, t) = K.branch j true ∧ q' = K.branch j false) := by
  have hρ := hD.ρ_pos
  have htρ : |t - (K.branch j true).2| < ρ := by linarith
  by_cases h1 : q'.1 = (K.branch j true).1 ∧ |q'.2 - (K.branch j true).2| < ρ
  · obtain ⟨i', t'⟩ := q'
    obtain ⟨hi', ht'⟩ := h1
    simp only at hi' ht' heq
    subst hi'
    left
    have hmono : StrictMonoOn (fun s => dotL (cross (K.vel j false) (K.normal j))
        (K.strand (K.branch j true).1 s))
        (Ioo ((K.branch j true).2 - ρ) ((K.branch j true).2 + ρ)) := by
      apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      · exact ((dotL _).continuous.comp (K.strand_contDiff _).continuous).continuousOn
      · intro s hs
        rw [interior_Ioo] at hs
        have hd := hasDerivAt_dotL (cross (K.vel j false) (K.normal j))
          ((K.strand_contDiff (K.branch j true).1).differentiable (by simp) s).hasDerivAt
        rw [hd.deriv]
        exact hD.pos j s (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have e : dotL (cross (K.vel j false) (K.normal j)) (K.strand (K.branch j true).1 t) =
        dotL (cross (K.vel j false) (K.normal j)) (K.strand (K.branch j true).1 t') := by
      have := congrArg (dotL (cross (K.vel j false) (K.normal j))) heq
      rw [hD.push_eq_of_near u j htρ, hD.push_eq_of_near u j ht', map_add, map_add, map_smul,
        map_smul, dotL_cross_right, smul_zero, smul_zero, add_zero, add_zero] at this
      exact this
    have hmem : ∀ {s : ℝ}, |s - (K.branch j true).2| < ρ →
        s ∈ Ioo ((K.branch j true).2 - ρ) ((K.branch j true).2 + ρ) := fun hs =>
      ⟨by linarith [(abs_lt.mp hs).1], by linarith [(abs_lt.mp hs).2]⟩
    rw [hmono.injOn (hmem htρ) (hmem ht') e]
  · by_cases h2 : q'.1 = (K.branch j false).1 ∧ |q'.2 - (K.branch j false).2| < ρ
    · right
      obtain ⟨i', s⟩ := q'
      obtain ⟨hi', hs⟩ := h2
      simp only at hi' hs heq
      subst hi'
      rw [hD.push_eq_of_near u j htρ, hD.push_eq_of_near_false u j hs] at heq
      obtain ⟨rfl, rfl⟩ := hD.unique j t s _ htρ hs heq
      have hK : K.strand (K.branch j true).1 (K.branch j true).2 =
          K.strand (K.branch j false).1 (K.branch j false).2 :=
        (K.strand_eq_iff (K.branch j true) (K.branch j false)
          (Ioo_subset_Icc_self (K.branch_mem j true))
          (Ioo_subset_Icc_self (K.branch_mem j false))).mpr (Or.inr ⟨j, true, rfl, rfl⟩)
      rw [hK, add_eq_left, hD.one j, mul_one] at heq
      rcases smul_eq_zero.mp heq with h | h
      · have h3 : u j / (1 + u j ^ 2) = 0 := (mul_eq_zero.mp h).resolve_left hD.c_pos.ne'
        have h4 : u j = 0 := (div_eq_zero_iff.mp h3).resolve_right (by positivity)
        exact ⟨h4, rfl, rfl⟩
      · exact absurd h (K.normal_ne_zero j)
    · exfalso
      exact hD.far j t q' _ _ ht.le hq' h1 h2 (hD.dist_push_le u _ t)
        (hD.dist_push_le u q'.1 q'.2) heq

/-- Two points of the pushed curves coincide exactly when they are equal or are the two branches
of a double point whose coordinate of the parameter vanishes. -/
theorem IsPushData.push_eq_iff (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (q q' : Fin n × ℝ)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (hq' : q'.2 ∈ Icc (0 : ℝ) 1) :
    K.push c φ u q.1 q.2 = K.push c φ u q'.1 q'.2 ↔
      q = q' ∨ ∃ j b, u j = 0 ∧ q = K.branch j b ∧ q' = K.branch j !b := by
  have hρ := hD.ρ_pos
  constructor
  · intro heq
    by_cases ha : ∃ j, (K.branch j true).1 = q.1 ∧ |q.2 - (K.branch j true).2| < ρ / 2
    · obtain ⟨j, hj1, hj2⟩ := ha
      obtain ⟨i, t⟩ := q
      simp only at hj1 hj2 hq heq
      subst hj1
      rcases hD.eq_of_push_eq_of_near u j hj2 q' hq' heq with h | ⟨h0, h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, true, h0, h1, h2⟩
    · by_cases hb : ∃ j, (K.branch j true).1 = q'.1 ∧ |q'.2 - (K.branch j true).2| < ρ / 2
      · obtain ⟨j, hj1, hj2⟩ := hb
        obtain ⟨i, t⟩ := q'
        simp only at hj1 hj2 hq' heq
        subst hj1
        rcases hD.eq_of_push_eq_of_near u j hj2 q hq heq.symm with h | ⟨h0, h1, h2⟩
        · exact Or.inl h.symm
        · exact Or.inr ⟨j, false, h0, h2, h1⟩
      · push Not at ha hb
        rw [hD.push_eq_of_far u ha, hD.push_eq_of_far u hb] at heq
        rcases (K.strand_eq_iff q q' hq hq').mp heq with h | ⟨j, b, h1, h2⟩
        · exact Or.inl h
        · exfalso
          cases b
          · have := hb j (by rw [h2]; rfl)
            rw [h2] at this
            simp at this
            linarith
          · have := ha j (by rw [h1])
            rw [h1] at this
            simp at this
            linarith
  · rintro (rfl | ⟨j, b, hu, rfl, rfl⟩)
    · rfl
    · have e1 : K.push c φ u (K.branch j true).1 (K.branch j true).2 =
          K.strand (K.branch j true).1 (K.branch j true).2 := by
        rw [hD.push_eq_of_near u j (by simpa using hρ), hu]
        simp
      have e2 : K.push c φ u (K.branch j false).1 (K.branch j false).2 =
          K.strand (K.branch j false).1 (K.branch j false).2 :=
        hD.push_eq_of_near_false u j (by simpa using hρ)
      have e3 : K.strand (K.branch j true).1 (K.branch j true).2 =
          K.strand (K.branch j false).1 (K.branch j false).2 :=
        (K.strand_eq_iff (K.branch j true) (K.branch j false)
          (Ioo_subset_Icc_self (K.branch_mem j true))
          (Ioo_subset_Icc_self (K.branch_mem j false))).mpr (Or.inr ⟨j, true, rfl, rfl⟩)
      cases b
      · show K.push c φ u (K.branch j false).1 (K.branch j false).2 =
          K.push c φ u (K.branch j true).1 (K.branch j true).2
        rw [e1, e2, e3]
      · show K.push c φ u (K.branch j true).1 (K.branch j true).2 =
          K.push c φ u (K.branch j false).1 (K.branch j false).2
        rw [e1, e2, e3]

/-- The crossing created by a positive value of the `j`-th coordinate of the parameter is
positive. -/
theorem IsPushData.tripleProduct_pos (hD : K.IsPushData ρ c φ) (u : Fin k → ℝ) (j : Fin k)
    (hu : u j = 0) :
    0 < tripleProduct (deriv (K.push c φ u (K.branch j true).1) (K.branch j true).2)
      (deriv (K.push c φ u (K.branch j false).1) (K.branch j false).2)
      (deriv (fun s => K.push c φ (Function.update u j s) (K.branch j true).1
          (K.branch j true).2) 0 -
        deriv (fun s => K.push c φ (Function.update u j s) (K.branch j false).1
          (K.branch j false).2) 0) := by
  have hρ := hD.ρ_pos
  have d1 : deriv (K.push c φ u (K.branch j true).1) (K.branch j true).2 = K.vel j true := by
    have hev : ∀ᶠ t' in 𝓝 (K.branch j true).2,
        K.push c φ u (K.branch j true).1 t' = K.strand (K.branch j true).1 t' := by
      have hopen : {t' : ℝ | |t' - (K.branch j true).2| < ρ} ∈ 𝓝 (K.branch j true).2 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hρ)
      filter_upwards [hopen] with t' ht'
      rw [hD.push_eq_of_near u j ht', hu]
      simp
    rw [Filter.EventuallyEq.deriv_eq hev]
    rfl
  have d2 : deriv (K.push c φ u (K.branch j false).1) (K.branch j false).2 = K.vel j false := by
    have hev : ∀ᶠ t' in 𝓝 (K.branch j false).2,
        K.push c φ u (K.branch j false).1 t' = K.strand (K.branch j false).1 t' := by
      have hopen : {t' : ℝ | |t' - (K.branch j false).2| < ρ} ∈ 𝓝 (K.branch j false).2 :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hρ)
      filter_upwards [hopen] with t' ht'
      exact hD.push_eq_of_near_false u j ht'
    rw [Filter.EventuallyEq.deriv_eq hev]
    rfl
  have d3 : deriv (fun s => K.push c φ (Function.update u j s) (K.branch j true).1
      (K.branch j true).2) 0 = c • K.normal j := by
    have hfun : (fun s => K.push c φ (Function.update u j s) (K.branch j true).1
        (K.branch j true).2) = fun s : ℝ => K.strand (K.branch j true).1 (K.branch j true).2 +
          (c * (s / (1 + s ^ 2))) • K.normal j := by
      funext s
      rw [hD.push_eq_of_near _ j (by simpa using hρ), Function.update_self, hD.one j, mul_one]
    rw [hfun]
    have h1 : HasDerivAt (fun s : ℝ => s / (1 + s ^ 2)) 1 0 :=
      ((hasDerivAt_id' (0 : ℝ)).fun_div (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).const_add 1)
        (by norm_num : (1 : ℝ) + 0 ^ 2 ≠ 0)).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun s : ℝ => K.strand (K.branch j true).1 (K.branch j true).2 +
        (c * (s / (1 + s ^ 2))) • K.normal j) (c • K.normal j) 0 := by
      have := ((h1.const_mul c).smul_const (K.normal j)).const_add
        (K.strand (K.branch j true).1 (K.branch j true).2)
      simpa using this
    exact h2.deriv
  have d4 : deriv (fun s => K.push c φ (Function.update u j s) (K.branch j false).1
      (K.branch j false).2) 0 = 0 := by
    have hfun : (fun s => K.push c φ (Function.update u j s) (K.branch j false).1
        (K.branch j false).2) =
        fun _ : ℝ => K.strand (K.branch j false).1 (K.branch j false).2 := by
      funext s
      exact hD.push_eq_of_near_false _ j (by simpa using hρ)
    rw [hfun]
    exact deriv_const _ _
  rw [d1, d2, d3, d4, sub_zero, tripleProduct_eq_dotL_cross, map_smul, smul_eq_mul]
  exact mul_pos hD.c_pos (K.dotL_normal_normal_pos j)

/-- The push family unfolds the singular string link. -/
theorem IsPushData.isUnfolding (hD : K.IsPushData ρ c φ) : K.IsUnfolding (K.push c φ) :=
  ⟨fun i => contDiff_push K c hD.contDiff i, fun i t _ => push_zero_param K c φ i t,
    fun u i _ ht => hD.deriv_push_ne_zero u i ht,
    fun u i => ⟨by rw [hD.push_zero, K.strand_zero], by rw [hD.push_one, K.strand_one]⟩,
    fun u i _ ht => hD.push_mem_openBox u i ht,
    fun u q q' hq hq' => hD.push_eq_iff u q q' hq hq',
    fun u j hu => hD.tripleProduct_pos u j hu⟩

/-! ### Existence of the data -/

/-- A neighbourhood of a point of the plane contains all small squares around it. -/
private theorem eventually_forall_abs_lt_mem₂ {S : Set (ℝ × ℝ)} {x y : ℝ} (hS : S ∈ 𝓝 (x, y)) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t s, |t - x| < ρ → |s - y| < ρ → (t, s) ∈ S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [Ioc_mem_nhdsGT hε] with ρ hρ t s ht hs
  apply hsub
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨by linarith [hρ.2], by linarith [hρ.2]⟩

/-- A neighbourhood of a point of the line contains all small intervals around it. -/
private theorem eventually_forall_abs_lt_mem {S : Set ℝ} {x : ℝ} (hS : S ∈ 𝓝 x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t, |t - x| < ρ → t ∈ S := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hS
  filter_upwards [Ioc_mem_nhdsGT hε] with ρ hρ t ht
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq]
  linarith [hρ.2]

/-- Small multiples of a number are smaller than a given positive bound. -/
private theorem eventually_mul_lt {M δ : ℝ} (hδ : 0 < δ) : ∀ᶠ c in 𝓝[>] (0 : ℝ), c * M < δ := by
  have h : Tendsto (fun c : ℝ => c * M) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_mul_const M).tendsto (0 : ℝ)
  exact (h.eventually (Iio_mem_nhds hδ)).filter_mono nhdsWithin_le_nhds

/-- The open box is open. -/
private theorem isOpen_openBox (w h : ℝ) : IsOpen (TangleB.openBox w h) := by
  have e : TangleB.openBox w h = {p : ℝ × ℝ × ℝ | 0 < p.1} ∩ {p | p.1 < w} ∩ {p | -1 < p.2.1} ∩
      {p | p.2.1 < 1} ∩ {p | 0 < p.2.2} ∩ {p | p.2.2 < h} := by
    ext p
    simp only [TangleB.openBox, Set.mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [e]
  exact (((((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_fst continuous_const)).inter
    (isOpen_lt continuous_const (continuous_fst.comp continuous_snd))).inter
    (isOpen_lt (continuous_fst.comp continuous_snd) continuous_const)).inter
    (isOpen_lt continuous_const (continuous_snd.comp continuous_snd))).inter
    (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)

/-- The two branches at a double point have the same image. -/
theorem strand_branch_eq (K : SingularStringLink p k) (j : Fin k) :
    K.strand (K.branch j true).1 (K.branch j true).2 =
      K.strand (K.branch j false).1 (K.branch j false).2 :=
  (K.strand_eq_iff (K.branch j true) (K.branch j false)
    (Ioo_subset_Icc_self (K.branch_mem j true))
    (Ioo_subset_Icc_self (K.branch_mem j false))).mpr (Or.inr ⟨j, true, rfl, rfl⟩)

/-- There is a radius `ρ` such that the intervals of radius `ρ` around the parameters of the
branches lie in the open unit interval and are pairwise disjoint, and such that near each double
point the first branch advances in a fixed direction across the common normal and the two
branches, moved along the common normal, meet only at the double point. -/
theorem exists_radius (K : SingularStringLink p k) : ∃ ρ : ℝ, 0 < ρ ∧
    (∀ j b t, |t - (K.branch j b).2| < ρ → t ∈ Ioo (0 : ℝ) 1) ∧
    (∀ j b j' b' t, (K.branch j b).1 = (K.branch j' b').1 →
      |t - (K.branch j b).2| < ρ → |t - (K.branch j' b').2| < ρ → j = j' ∧ b = b') ∧
    (∀ j t, |t - (K.branch j true).2| < ρ →
      0 < dotL (cross (K.vel j false) (K.normal j)) (deriv (K.strand (K.branch j true).1) t)) ∧
    ∀ j t s (μ : ℝ), |t - (K.branch j true).2| < ρ → |s - (K.branch j false).2| < ρ →
      K.strand (K.branch j true).1 t + μ • K.normal j = K.strand (K.branch j false).1 s →
      t = (K.branch j true).2 ∧ s = (K.branch j false).2 := by
  have h1 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j b t, |t - (K.branch j b).2| < ρ → t ∈ Ioo (0 : ℝ) 1 := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro b
    exact eventually_forall_abs_lt_mem (Ioo_mem_nhds (K.branch_mem j b).1 (K.branch_mem j b).2)
  have h2 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j b j' b' t, (K.branch j b).1 = (K.branch j' b').1 →
      |t - (K.branch j b).2| < ρ → |t - (K.branch j' b').2| < ρ → j = j' ∧ b = b' := by
    rw [Filter.eventually_all]
    intro j
    rw [Filter.eventually_all]
    intro b
    rw [Filter.eventually_all]
    intro j'
    rw [Filter.eventually_all]
    intro b'
    by_cases hjb : j = j' ∧ b = b'
    · exact Filter.Eventually.of_forall fun _ _ _ _ _ => hjb
    by_cases hi : (K.branch j b).1 = (K.branch j' b').1
    · have hne : (K.branch j b).2 ≠ (K.branch j' b').2 := fun h =>
        hjb (K.branch_injective j b j' b' (Prod.ext hi h))
      have hd : 0 < |(K.branch j b).2 - (K.branch j' b').2| / 2 :=
        half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      filter_upwards [Ioc_mem_nhdsGT hd] with ρ hρ t _ ht ht'
      exfalso
      have := abs_sub_le (K.branch j b).2 t (K.branch j' b').2
      rw [abs_sub_comm (K.branch j b).2 t] at this
      linarith [hρ.2]
    · exact Filter.Eventually.of_forall fun _ _ h => absurd h hi
  have h3 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j t, |t - (K.branch j true).2| < ρ →
      0 < dotL (cross (K.vel j false) (K.normal j)) (deriv (K.strand (K.branch j true).1) t) := by
    rw [Filter.eventually_all]
    intro j
    apply eventually_forall_abs_lt_mem
    have hcont : Continuous fun t => dotL (cross (K.vel j false) (K.normal j))
        (deriv (K.strand (K.branch j true).1) t) :=
      (dotL _).continuous.comp ((K.strand_contDiff _).continuous_deriv (by simp))
    refine (isOpen_lt continuous_const hcont).mem_nhds ?_
    show 0 < dotL (cross (K.vel j false) (K.normal j)) (K.vel j true)
    rw [normal, dotL_cross_cross_left]
    exact K.dotL_normal_normal_pos j
  have h4 : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j t s (μ : ℝ), |t - (K.branch j true).2| < ρ →
      |s - (K.branch j false).2| < ρ →
      K.strand (K.branch j true).1 t + μ • K.normal j = K.strand (K.branch j false).1 s →
      t = (K.branch j true).2 ∧ s = (K.branch j false).2 := by
    rw [Filter.eventually_all]
    intro j
    have hD := K.dotL_normal_normal_pos j
    have hda : HasDerivAt (K.strand (K.branch j true).1) (K.vel j true) (K.branch j true).2 :=
      ((K.strand_contDiff _).differentiable (by simp) _).hasDerivAt
    have hdb : HasDerivAt (K.strand (K.branch j false).1) (K.vel j false) (K.branch j false).2 :=
      ((K.strand_contDiff _).differentiable (by simp) _).hasDerivAt
    have hf := hasDerivAt_dotL (cross (K.vel j false) (K.normal j)) hda
    have hg := hasDerivAt_dotL (cross (K.vel j false) (K.normal j)) hdb
    have hf₂ := hasDerivAt_dotL (cross (K.normal j) (K.vel j true)) hda
    have hg₂ := hasDerivAt_dotL (cross (K.normal j) (K.vel j true)) hdb
    rw [dotL_cross_left] at hg
    rw [dotL_cross_right] at hf₂
    have e1 : dotL (cross (K.vel j false) (K.normal j)) (K.vel j true) =
        dotL (K.normal j) (K.normal j) := by rw [normal, dotL_cross_cross_left]
    have e2 : dotL (cross (K.normal j) (K.vel j true)) (K.vel j false) =
        dotL (K.normal j) (K.normal j) := by rw [normal, dotL_cross_cross_right]
    rw [e1] at hf
    rw [e2] at hg₂
    have hev := eventually_eq_of_cross_derivs hD hf hg hf₂ hg₂
      (by rw [K.strand_branch_eq j]) (by rw [K.strand_branch_eq j])
    filter_upwards [eventually_forall_abs_lt_mem₂ hev] with ρ hρ t s μ ht hs heq
    have hα := congrArg (dotL (cross (K.vel j false) (K.normal j))) heq
    have hβ := congrArg (dotL (cross (K.normal j) (K.vel j true))) heq
    rw [map_add, map_smul, dotL_cross_right, smul_zero, add_zero] at hα
    rw [map_add, map_smul, dotL_cross_left, smul_zero, add_zero] at hβ
    have := hρ t s ht hs hα hβ
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  obtain ⟨ρ, hρ, h1, h2, h3, h4⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (h1.and (h2.and (h3.and h4)))).exists
  exact ⟨ρ, hρ, h1, h2, h3, h4⟩

/-- Every singular string link has a radius, a size and bump functions for which the push family
unfolds it. -/
theorem exists_isPushData (K : SingularStringLink p k) :
    ∃ (ρ c : ℝ) (φ : Fin k → ℝ → ℝ), K.IsPushData ρ c φ := by
  obtain ⟨ρ, hρ, hmem, hdisj, hpos, huniq⟩ := K.exists_radius
  let φ : Fin k → ℝ → ℝ := fun j =>
    (⟨ρ / 4, ρ / 2, by positivity, by linarith⟩ : ContDiffBump (K.branch j true).2)
  have hcont : ∀ j, Continuous (K.strand j) := fun j => (K.strand_contDiff j).continuous
  have hcompact : ∀ j, IsCompact (K.strand (K.branch j true).1 ''
      Metric.closedBall (K.branch j true).2 (ρ / 2)) := fun j =>
    (isCompact_closedBall _ _).image (hcont _)
  have hbox : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j t x, |t - (K.branch j true).2| ≤ ρ / 2 →
      dist x (K.strand (K.branch j true).1 t) ≤ c * ∑ j, ‖K.normal j‖ →
      x ∈ TangleB.openBox 1 K.height := by
    rw [Filter.eventually_all]
    intro j
    have hsub : K.strand (K.branch j true).1 '' Metric.closedBall (K.branch j true).2 (ρ / 2) ⊆
        TangleB.openBox 1 K.height := by
      rintro x ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      exact K.strand_mem_openBox _ t (hmem j true t (by linarith))
    obtain ⟨δ, hδ, hthick⟩ := (hcompact j).exists_thickening_subset_open (isOpen_openBox _ _) hsub
    filter_upwards [eventually_mul_lt (M := ∑ j, ‖K.normal j‖) hδ] with c hc t x ht hx
    apply hthick
    rw [Metric.mem_thickening_iff]
    exact ⟨_, ⟨t, by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht, rfl⟩, lt_of_le_of_lt hx hc⟩
  have hfar : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ j t (q : Fin n × ℝ) x y,
      |t - (K.branch j true).2| ≤ ρ / 2 → q.2 ∈ Icc (0 : ℝ) 1 →
      ¬ (q.1 = (K.branch j true).1 ∧ |q.2 - (K.branch j true).2| < ρ) →
      ¬ (q.1 = (K.branch j false).1 ∧ |q.2 - (K.branch j false).2| < ρ) →
      dist x (K.strand (K.branch j true).1 t) ≤ c * ∑ j, ‖K.normal j‖ →
      dist y (K.strand q.1 q.2) ≤ c * ∑ j, ‖K.normal j‖ → x ≠ y := by
    rw [Filter.eventually_all]
    intro j
    set C : Set (Fin n × ℝ) := {q | q.2 ∈ Icc (0 : ℝ) 1 ∧
      ¬ (q.1 = (K.branch j true).1 ∧ |q.2 - (K.branch j true).2| < ρ) ∧
      ¬ (q.1 = (K.branch j false).1 ∧ |q.2 - (K.branch j false).2| < ρ)} with hC
    have hopen : ∀ (i : Fin n) (x : ℝ), IsOpen {q : Fin n × ℝ | q.1 = i ∧ |q.2 - x| < ρ} := by
      intro i x
      have : {q : Fin n × ℝ | q.1 = i ∧ |q.2 - x| < ρ} =
          (Prod.fst ⁻¹' {i}) ∩ (Prod.snd ⁻¹' {s : ℝ | |s - x| < ρ}) := by
        ext q
        simp
      rw [this]
      exact ((isOpen_discrete _).preimage continuous_fst).inter
        ((isOpen_lt (by fun_prop) continuous_const).preimage continuous_snd)
    have hCclosed : IsClosed C := by
      have : C = (Prod.snd ⁻¹' Icc (0 : ℝ) 1) ∩
          ({q : Fin n × ℝ | q.1 = (K.branch j true).1 ∧ |q.2 - (K.branch j true).2| < ρ}ᶜ ∩
          {q : Fin n × ℝ | q.1 = (K.branch j false).1 ∧ |q.2 - (K.branch j false).2| < ρ}ᶜ) := by
        ext q
        simp [hC]
      rw [this]
      exact (isClosed_Icc.preimage continuous_snd).inter
        ((hopen _ _).isClosed_compl.inter (hopen _ _).isClosed_compl)
    have hCcompact : IsCompact C :=
      (isCompact_univ.prod isCompact_Icc).of_isClosed_subset hCclosed
        (fun q hq => ⟨mem_univ _, hq.1⟩)
    have hG : Continuous fun q : Fin n × ℝ => K.strand q.1 q.2 :=
      continuous_prod_of_discrete_left.mpr fun i => hcont i
    have hB : IsCompact ((fun q : Fin n × ℝ => K.strand q.1 q.2) '' C) := hCcompact.image hG
    have hAB : Disjoint (K.strand (K.branch j true).1 ''
        Metric.closedBall (K.branch j true).2 (ρ / 2))
        ((fun q : Fin n × ℝ => K.strand q.1 q.2) '' C) := by
      rw [Set.disjoint_left]
      rintro x ⟨t, ht, rfl⟩ ⟨q, hq, hqx⟩
      rw [Metric.mem_closedBall, Real.dist_eq] at ht
      have htρ : |t - (K.branch j true).2| < ρ := by linarith
      have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hmem j true t htρ)
      rcases (K.strand_eq_iff q ((K.branch j true).1, t) hq.1 htI).mp hqx with h | ⟨j', b, h1, h2⟩
      · exact hq.2.1 ⟨by rw [h], by rw [h]; exact htρ⟩
      · have hfst : (K.branch j' !b).1 = (K.branch j true).1 := by rw [← h2]
        have hsnd : (K.branch j' !b).2 = t := by rw [← h2]
        obtain ⟨rfl, hb⟩ := hdisj j' (!b) j true t hfst (by rw [hsnd]; simpa using hρ) htρ
        have hb' : b = false := by simpa using hb
        subst hb'
        exact hq.2.2 ⟨by rw [h1], by rw [h1]; simpa using hρ⟩
    obtain ⟨δ, hδ, hthick⟩ := hAB.exists_thickenings (hcompact j) hB.isClosed
    filter_upwards [eventually_mul_lt (M := ∑ j, ‖K.normal j‖) hδ] with c hc t q x y ht hq h1 h2
      hx hy hxy
    subst hxy
    have hxA : x ∈ Metric.thickening δ (K.strand (K.branch j true).1 ''
        Metric.closedBall (K.branch j true).2 (ρ / 2)) := by
      rw [Metric.mem_thickening_iff]
      exact ⟨_, ⟨t, by rw [Metric.mem_closedBall, Real.dist_eq]; exact ht, rfl⟩,
        lt_of_le_of_lt hx hc⟩
    have hxB : x ∈ Metric.thickening δ ((fun q : Fin n × ℝ => K.strand q.1 q.2) '' C) := by
      rw [Metric.mem_thickening_iff]
      exact ⟨_, ⟨q, ⟨hq, h1, h2⟩, rfl⟩, lt_of_le_of_lt hy hc⟩
    exact Set.disjoint_left.mp hthick hxA hxB
  obtain ⟨c, hc, hbox, hfar⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (hbox.and hfar)).exists
  refine ⟨ρ, c, φ, ⟨hρ, hc, fun j => ContDiffBump.contDiff _, fun j => ?_, fun j t ht => ?_,
    fun j t => ?_, hmem, hdisj, hpos, huniq, hbox, hfar⟩⟩
  · exact ContDiffBump.one_of_mem_closedBall _ (Metric.mem_closedBall_self (by positivity))
  · apply ContDiffBump.zero_of_le_dist
    rw [Real.dist_eq]
    exact ht
  · rw [abs_le]
    exact ⟨by linarith [ContDiffBump.nonneg (f := (⟨ρ / 4, ρ / 2, by positivity, by linarith⟩ :
      ContDiffBump (K.branch j true).2)) (x := t)], ContDiffBump.le_one _⟩

/-- Every singular string link has an unfolding. -/
theorem exists_isUnfolding (K : SingularStringLink p k) : ∃ F, K.IsUnfolding F := by
  obtain ⟨ρ, c, φ, hD⟩ := K.exists_isPushData
  exact ⟨_, hD.isUnfolding⟩

/-- The member of an unfolding at a parameter without vanishing coordinate is a string link. -/
theorem IsUnfolding.exists_stringLink {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) {u : Fin k → ℝ}
    (hu : ∀ j, u j ≠ 0) :
    ∃ T : TangleB n 0, T.IsStringLink p ∧ T.height = K.height ∧ ∀ i, T.arc i = F u i := by
  obtain ⟨hsm, h0, hder, hends, hbox, hinj, hsign⟩ := hF
  refine ⟨ofStrands 1 K.height one_pos K.height_pos (F u)
    (fun i => (hsm i).comp (contDiff_prodMk_right _)) (fun i t ht => hder _ i t ht)
    (fun i i' t ht t' ht' heq => ?_) (fun i t ht => hbox _ i t ht)
    (fun i => ?_) (fun i => ?_), ⟨rfl, fun i => hends _ i⟩, rfl, fun i => rfl⟩
  · rcases (hinj _ (i, t) (i', t') ht ht').mp heq with h | ⟨j, b, hu', -⟩
    · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact absurd hu' (hu j)
  · rw [(hends _ i).1]
    exact ⟨(K.point_mem i).1, (K.point_mem i).2, rfl, Or.inr rfl⟩
  · rw [(hends _ i).2]
    exact ⟨(K.point_mem i).1, (K.point_mem i).2, rfl, Or.inl rfl⟩

/-- The corners of an unfolding form a complete resolution. -/
theorem IsUnfolding.exists_isResolution {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) :
    ∃ T : (Fin k → Bool) → TangleB n 0, K.IsResolution T ∧
      ∀ ε i, (T ε).arc i = F (fun j => if ε j then 1 else -1) i := by
  choose T hT using fun ε : Fin k → Bool =>
    hF.exists_stringLink (u := fun j => if ε j then 1 else -1) fun j => by
      split_ifs <;> norm_num
  exact ⟨T, ⟨F, hF, fun ε => ⟨(hT ε).1, (hT ε).2.1, fun i t _ => by rw [(hT ε).2.2 i]⟩⟩,
    fun ε i => (hT ε).2.2 i⟩

/-- Every singular string link has a complete resolution. -/
theorem exists_isResolution (K : SingularStringLink p k) : ∃ T, K.IsResolution T := by
  obtain ⟨F, hF⟩ := K.exists_isUnfolding
  obtain ⟨T, hT, -⟩ := hF.exists_isResolution
  exact ⟨T, hT⟩

end SingularStringLink

end TangleB
