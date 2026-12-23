import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A saddle of a function on the plane and one of its lobes

In coordinates `(a, b)` in which a function of the plane is nearly `(a² - b²) / 2`, its values
above that at the saddle lie on two sides of the axis `a = 0`. A lobe is a component of the values
above that at the saddle which contains one further critical point, a maximum, and has the saddle
on its boundary; if another component reaches the saddle then, in suitable linear coordinates, the
lobe is on the left and the other values above are on the right.

## Main definitions

* `Canon.BridgeSphere.IsSaddleChart`: estimates saying that a function is nearly
  `(a² - b²) / 2` on a square.
* `Canon.BridgeSphere.IsSaddleLobe`: a lobe on the left of such a saddle.

## Main statements

* `Canon.BridgeSphere.exists_isSaddleLobe`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter

namespace Canon.BridgeSphere

lemma fderiv_apply_eq_partials {P : ℝ × ℝ → ℝ} (x v : ℝ × ℝ) :
    fderiv ℝ P x v = v.1 * fderiv ℝ P x (1, 0) + v.2 * fderiv ℝ P x (0, 1) := by
  conv_lhs => rw [show v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) by ext <;> simp]
  simp only [map_add, map_smul, smul_eq_mul]

/-- Near a critical point the derivative and the values of a smooth function follow its second
derivative there. -/
lemma exists_secondOrder_bound {P : ℝ × ℝ → ℝ} (hP : ContDiff ℝ ∞ P) {x : ℝ × ℝ}
    (hx : fderiv ℝ P x = 0) {θ : ℝ} (hθ : 0 < θ) :
    ∃ r > 0, ∀ v : ℝ × ℝ, ‖v‖ ≤ r →
      (∀ w, |fderiv ℝ P (x + v) w - fderiv ℝ (fderiv ℝ P) x v w| ≤ θ * ‖v‖ * ‖w‖) ∧
        |P (x + v) - P x - fderiv ℝ (fderiv ℝ P) x v v / 2| ≤ θ * ‖v‖ ^ 2 := by
  set H := fderiv ℝ (fderiv ℝ P) x
  have hd : HasFDerivAt (fderiv ℝ P) H x :=
    ((hP.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
  obtain ⟨r, hr, hbd⟩ := Metric.eventually_nhds_iff.1
    ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def hθ)
  refine ⟨r / 2, by positivity, fun v hv => ?_⟩
  have h1 : ∀ u : ℝ × ℝ, ‖u‖ ≤ r / 2 →
      ∀ w, |fderiv ℝ P (x + u) w - H u w| ≤ θ * ‖u‖ * ‖w‖ := fun u hu w => by
    have h := hbd (y := u) (by rw [dist_zero_right]; linarith)
    rw [hx, sub_zero] at h
    calc |fderiv ℝ P (x + u) w - H u w| = ‖(fderiv ℝ P (x + u) - H u) w‖ := by
          simp [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ P (x + u) - H u‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ θ * ‖u‖ * ‖w‖ := mul_le_mul_of_nonneg_right h (norm_nonneg w)
  refine ⟨h1 v hv, ?_⟩
  have hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun t => P (x + t • v) - t ^ 2 * (H v v / 2))
      (fderiv ℝ P (x + t • v) v - t * H v v) (Icc 0 1) t := fun t _ => by
    have hl : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    refine ((((hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hl).sub
      ((hasDerivAt_pow 2 t).mul_const (H v v / 2))).congr_deriv ?_).hasDerivWithinAt
    simp; ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (C := θ * ‖v‖ ^ 2) hψ (fun t ht => ?_) 1
    (right_mem_Icc.2 zero_le_one)
  · simpa [Real.norm_eq_abs, sub_right_comm] using h
  · have ht1 : ‖t • v‖ ≤ ‖v‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
    calc ‖fderiv ℝ P (x + t • v) v - t * H v v‖
        = |fderiv ℝ P (x + t • v) v - H (t • v) v| := by simp [Real.norm_eq_abs]
      _ ≤ θ * ‖t • v‖ * ‖v‖ := h1 _ (ht1.trans hv) v
      _ ≤ θ * ‖v‖ * ‖v‖ := by gcongr
      _ = θ * ‖v‖ ^ 2 := by ring

/-- A symmetric nondegenerate form on the plane taking both signs is `a² - b²` in some linear
coordinates. -/
lemma exists_linear_saddle_coordinates {H : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ}
    (hsymm : ∀ u v, H u v = H v u) {u w : ℝ × ℝ} (hu : 0 < H u u) (hw : H w w < 0) :
    ∃ σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), ∀ v v', H (σ v) (σ v') = v.1 * v'.1 - v.2 * v'.2 := by
  set f := (√(-H w w))⁻¹ • w
  have hs : √(-H w w) ^ 2 = -H w w := Real.sq_sqrt (by linarith)
  have hs0 : 0 < √(-H w w) := Real.sqrt_pos.2 (by linarith)
  have hf : H f f = -1 := by
    simp only [f, map_smul, smul_apply, smul_eq_mul]
    field_simp
    linarith
  set g := u + H u f • f
  have hgf : H g f = 0 := by simp [g, hf]
  have hg : 0 < H g g := by
    have : H g g = H u u + (H u f) ^ 2 := by simp [g, hf, hsymm f u]; ring
    rw [this]; positivity
  set e := (√(H g g))⁻¹ • g
  have he : H e e = 1 := by
    simp only [e, map_smul, smul_apply, smul_eq_mul]
    field_simp
    exact (Real.sq_sqrt hg.le).symm
  have hef : H e f = 0 := by simp [e, hgf]
  set L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight e + (LinearMap.snd ℝ ℝ ℝ).smulRight f
  have hL : ∀ v, L v = v.1 • e + v.2 • f := fun v => rfl
  have hform : ∀ v v', H (L v) (L v') = v.1 * v'.1 - v.2 * v'.2 := fun v v' => by
    simp [hL, he, hf, hef, hsymm f e]; ring
  have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
    have h1 := hform v (1, 0)
    have h2 := hform v (0, 1)
    rw [hv] at h1 h2
    simp at h1 h2
    exact Prod.ext (by simpa using h1.symm) (by simpa using h2)
  exact ⟨(LinearEquiv.ofInjectiveEndo L hinj).toContinuousLinearEquiv, fun v v' => hform v v'⟩

/-- The punctured square is preconnected. -/
lemma isPreconnected_punctured_closedBall (r : ℝ) :
    IsPreconnected (Metric.closedBall (0 : ℝ × ℝ) r \ {0}) := by
  have h : (fun p : ℝ × (ℝ × ℝ) => p.1 • p.2) '' (Ioc 0 r ×ˢ Metric.sphere 0 1) =
      Metric.closedBall (0 : ℝ × ℝ) r \ {0} := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have hy' : ‖y‖ = 1 := by simpa using hy
      have ht' : ‖t • y‖ = t := by
        rw [norm_smul, hy', mul_one, Real.norm_eq_abs, abs_of_pos ht.1]
      exact ⟨by simpa [ht'] using ht.2, fun h0 : t • y = 0 => by
        rw [h0, norm_zero] at ht'; exact ht.1.ne ht'⟩
    · rintro ⟨hx, hx0⟩
      have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      exact ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨⟨hn, by simpa using hx⟩, by simp [norm_smul, hn.ne']⟩,
        by simp [hn.ne']⟩
  rw [← h]
  refine (isPreconnected_Ioc.prod (isPreconnected_sphere ?_ 0 1)).image _ (by fun_prop)
  rw [← Module.finrank_eq_rank]
  simp

/-- `P` is nearly `P 0 + (a² - b²) / 2` on the square of half side `r`. -/
structure IsSaddleChart (P : ℝ × ℝ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  smooth : ContDiff ℝ ∞ P
  partial_fst : ∀ x : ℝ × ℝ, ‖x‖ ≤ r → |fderiv ℝ P x (1, 0) - x.1| ≤ ‖x‖ / 8
  partial_snd : ∀ x : ℝ × ℝ, ‖x‖ ≤ r → |fderiv ℝ P x (0, 1) + x.2| ≤ ‖x‖ / 8
  value : ∀ x : ℝ × ℝ, ‖x‖ ≤ r → |P x - P 0 - (x.1 ^ 2 - x.2 ^ 2) / 2| ≤ ‖x‖ ^ 2 / 8

namespace IsSaddleChart

variable {P : ℝ × ℝ → ℝ} {r : ℝ} {x : ℝ × ℝ}

/-- The function rises along the field `(a, -b)`. -/
lemma rises (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) (hx0 : x ≠ 0) :
    0 < fderiv ℝ P x (x.1, -x.2) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := norm_snd_le x
  have e1 := mul_le_mul h1 (h.partial_fst x hx) (abs_nonneg _) hn.le
  have e2 := mul_le_mul h2 (h.partial_snd x hx) (abs_nonneg _) hn.le
  rw [← abs_mul] at e1 e2
  have a1 := (abs_le.1 e1).1
  have a2 := (abs_le.1 e2).2
  have hsq : ‖x‖ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_choice |x.1| |x.2| with e | e <;> rw [e, sq_abs] <;>
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  rw [fderiv_apply_eq_partials]
  nlinarith [pow_pos hn 2]

/-- Values at least that at the saddle are within the double cone `|b| ≤ 2 |a|`. -/
lemma abs_snd_le (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) (hP : P 0 ≤ P x) :
    |x.2| ≤ 2 * |x.1| := by
  by_contra! hlt
  have hn : ‖x‖ = |x.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_eq_right (by linarith [abs_nonneg x.1])]
  have hv := (abs_le.1 (h.value x hx)).2
  rw [hn, sq_abs] at hv
  have h4 : (2 * |x.1|) ^ 2 < |x.2| ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  rw [mul_pow, sq_abs, sq_abs] at h4
  nlinarith [sq_nonneg x.1]

/-- Beside the first axis the values are those above the saddle by at least `a² / 4`. -/
lemma add_sq_le (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) (hb : 8 * |x.2| ≤ |x.1|) :
    P 0 + x.1 ^ 2 / 4 ≤ P x := by
  have hn : ‖x‖ = |x.1| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      max_eq_left (by linarith [abs_nonneg x.2])]
  have hv := (abs_le.1 (h.value x hx)).1
  rw [hn, sq_abs] at hv
  have h64 := pow_le_pow_left₀ (by positivity) hb 2
  rw [mul_pow, sq_abs, sq_abs] at h64
  nlinarith [sq_nonneg x.1]

/-- The values exceed that at the saddle by at most `a²`. -/
lemma le_add_sq (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) : P x ≤ P 0 + x.1 ^ 2 := by
  have hv := (abs_le.1 (h.value x hx)).2
  have hsq : ‖x‖ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_choice |x.1| |x.2| with e | e <;> rw [e, sq_abs] <;>
      nlinarith [sq_nonneg x.1, sq_nonneg x.2]
  nlinarith [sq_nonneg x.1, sq_nonneg x.2]

/-- Off the double cone `8 |b| ≤ |a|` the function falls away from the first axis. -/
lemma snd_mul_partial_neg (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) (hb : |x.1| < 8 * |x.2|) :
    x.2 * fderiv ℝ P x (0, 1) < 0 := by
  have hb0 : 0 < |x.2| := by linarith [abs_nonneg x.1]
  have hn : ‖x‖ < 8 * |x.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt hb (by linarith)
  have he := mul_lt_mul_of_pos_left
    (lt_of_le_of_lt (h.partial_snd x hx) (show ‖x‖ / 8 < |x.2| by linarith)) hb0
  rw [← abs_mul, ← abs_mul] at he
  have := (abs_lt.1 he).2
  rw [abs_of_nonneg (mul_self_nonneg x.2)] at this
  linarith

/-- The vertical segment down to the first axis from a value above the saddle stays above it. -/
lemma lt_of_mem_vertical (h : IsSaddleChart P r) (hx : ‖x‖ ≤ r) (hP : P 0 < P x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : P 0 < P (x.1, t * x.2) := by
  have hx0 : x.1 ≠ 0 := fun h0 => by
    have := h.le_add_sq hx
    rw [h0] at this
    linarith
  have hle : ∀ u ∈ Icc (0 : ℝ) 1, ‖((x.1, u * x.2) : ℝ × ℝ)‖ ≤ r := fun u hu => by
    refine le_trans ?_ hx
    simp only [Prod.norm_def, norm_mul, Real.norm_eq_abs]
    exact max_le_max le_rfl (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_of_nonneg hu.1]; exact hu.2))
  by_cases hc : 8 * |t * x.2| ≤ |x.1|
  · have := h.add_sq_le (x := (x.1, t * x.2)) (hle t ht) hc
    have : 0 < x.1 ^ 2 := by positivity
    simp only at *; linarith
  rw [not_le] at hc
  have hd : ∀ u, HasDerivAt (fun u : ℝ => P (x.1, u * x.2))
      (x.2 * fderiv ℝ P (x.1, u * x.2) (0, 1)) u := fun u => by
    have hl : HasDerivAt (fun u : ℝ => ((x.1, u * x.2) : ℝ × ℝ)) (0, x.2) u :=
      (hasDerivAt_const u x.1).prodMk (hasDerivAt_mul_const x.2)
    refine ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hl).congr_deriv ?_
    rw [fderiv_apply_eq_partials]; simp
  have hanti : AntitoneOn (fun u : ℝ => P (x.1, u * x.2)) (Icc t 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hu0 : 0 < u := lt_of_le_of_lt ht.1 hu.1
    have hlt : |x.1| < 8 * |u * x.2| := by
      refine hc.trans_le ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos hu0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu.1.le (abs_nonneg _)) (by simp)
    have := h.snd_mul_partial_neg (x := (x.1, u * x.2)) (hle u ⟨hu0.le, hu.2.le⟩) hlt
    simp only [mul_assoc] at this
    exact (neg_of_mul_neg_right this hu0.le).le
  have := hanti (left_mem_Icc.2 ht.2) (right_mem_Icc.2 ht.2) ht.2
  simp only [one_mul] at this
  exact hP.trans_le this

/-- In a connected set of values above the saddle the first coordinate does not change sign, and
every such value is joined to the first axis. -/
lemma mem_iff_axis (h : IsSaddleChart P r) {D S : Set (ℝ × ℝ)}
    (hS : ∀ y, ‖y‖ ≤ r → P 0 < P y → y ∈ S)
    (hD : ∀ T, IsPreconnected T → T ⊆ S → (T ∩ D).Nonempty → T ⊆ D)
    (hx : ‖x‖ ≤ r) (hP : P 0 < P x) :
    x.1 ≠ 0 ∧ (x ∈ D ↔ ((if 0 < x.1 then r else -r, 0) : ℝ × ℝ) ∈ D) := by
  have hx0 : x.1 ≠ 0 := fun h0 => by
    have := h.le_add_sq hx
    rw [h0] at this
    linarith
  refine ⟨hx0, ?_⟩
  set e : ℝ := if 0 < x.1 then r else -r
  have hxr : |x.1| ≤ r := (norm_fst_le x).trans hx
  have he : |e| = r := by
    by_cases h0 : 0 < x.1 <;> simp [e, h0, abs_of_pos h.pos]
  have hsame : 0 < e * x.1 := by
    rcases lt_or_gt_of_ne hx0 with h0 | h0
    · simp [e, h0.not_gt]; exact mul_neg_of_pos_of_neg h.pos h0
    · simp only [e, if_pos h0]; exact mul_pos h.pos h0
  set T := (fun t : ℝ => ((x.1, t * x.2) : ℝ × ℝ)) '' Icc 0 1 ∪
    (fun u : ℝ => ((u, 0) : ℝ × ℝ)) '' uIcc x.1 e
  have hT : IsPreconnected T :=
    IsPreconnected.union (x.1, 0) ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
      ⟨x.1, left_mem_uIcc, rfl⟩ (isPreconnected_Icc.image _ (by fun_prop))
      (isPreconnected_uIcc.image _ (by fun_prop))
  have hTS : T ⊆ S := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine hS _ ?_ (h.lt_of_mem_vertical hx hP ht)
      refine le_trans ?_ hx
      simp only [Prod.norm_def, norm_mul, Real.norm_eq_abs]
      exact max_le_max le_rfl (mul_le_of_le_one_left (abs_nonneg _)
        (by rw [abs_of_nonneg ht.1]; exact ht.2))
    · have hu' : u ≠ 0 := by
        rintro rfl
        rcases lt_or_gt_of_ne hx0 with h0 | h0
        · have h1 : e < 0 := neg_of_mul_pos_left hsame h0.le
          exact absurd hu.2 (not_le.2 (max_lt h0 h1))
        · have h1 : 0 < e := pos_of_mul_pos_left hsame h0.le
          exact absurd hu.1 (not_le.2 (lt_min h0 h1))
      have hur : |u| ≤ r := by
        obtain ⟨a1, a2⟩ := abs_le.1 hxr
        obtain ⟨b1, b2⟩ := abs_le.1 he.le
        exact abs_le.2 ⟨(le_min a1 b1).trans hu.1, hu.2.trans (max_le a2 b2)⟩
      have hn : ‖((u, 0) : ℝ × ℝ)‖ ≤ r := by simpa [Prod.norm_def] using hur
      refine hS _ hn (lt_of_lt_of_le ?_ (h.add_sq_le hn (by simp)))
      have : 0 < u ^ 2 := by positivity
      simp; linarith
  have hxT : x ∈ T := Or.inl ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
  have heT : ((e, 0) : ℝ × ℝ) ∈ T := Or.inr ⟨e, right_mem_uIcc, rfl⟩
  exact ⟨fun hxD => hD T hT hTS ⟨x, hxT, hxD⟩ heT, fun heD => hD T hT hTS ⟨_, heT, heD⟩ hxT⟩

end IsSaddleChart

/-- A lobe `Dl` of the values above that at the saddle `0`, lying to the left of it, whose only
other critical point is the maximum `m`. -/
structure IsSaddleLobe (P : ℝ × ℝ → ℝ) (Om Dl : Set (ℝ × ℝ)) (m : ℝ × ℝ) (r : ℝ) : Prop where
  chart : IsSaddleChart P r
  isOpen_domain : IsOpen Om
  square : Metric.closedBall 0 r ⊆ Om
  critical : ∀ x ∈ Om, fderiv ℝ P x = 0 ↔ x = 0 ∨ x = m
  top_mem : m ∈ Dl
  isOpen_lobe : IsOpen Dl
  lobe_subset : Dl ⊆ {x ∈ Om | P 0 < P x}
  component : ∀ T, IsPreconnected T → T ⊆ {x ∈ Om | P 0 < P x} → (T ∩ Dl).Nonempty → T ⊆ Dl
  compact : IsCompact (closure Dl)
  closure_subset : closure Dl ⊆ Om
  mem_closure : (0 : ℝ × ℝ) ∈ closure Dl
  mem_iff : ∀ x, ‖x‖ ≤ r → P 0 < P x → (x ∈ Dl ↔ x.1 < 0)
  climbs : ∀ᶠ x in 𝓝 m, x ≠ m → 0 < fderiv ℝ P x (m - x)

/-- A lobe at a saddle which another component of the values above also reaches is, in affine
coordinates, a lobe on the left. -/
theorem exists_isSaddleLobe {P : ℝ × ℝ → ℝ} {Om Dl : Set (ℝ × ℝ)} {s m : ℝ × ℝ}
    (hP : ContDiff ℝ ∞ P) (hOm : IsOpen Om) (hcrit : {x ∈ Om | fderiv ℝ P x = 0} = {s, m})
    (hns : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) s u v = 0) → u = 0)
    (hnm : ∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) m u v = 0) → u = 0) (hlt : P s < P m)
    (hDl : Dl = connectedComponentIn {x ∈ Om | P s < P x} m) (hC : IsCompact (closure Dl))
    (hsub : closure Dl ⊆ Om) (hs : s ∈ closure Dl)
    (htwin : s ∈ closure ({x ∈ Om | P s < P x} \ Dl)) :
    ∃ (σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (r : ℝ), IsSaddleLobe (fun v => P (s + σ v))
      ((fun v => s + σ v) ⁻¹' Om) ((fun v => s + σ v) ⁻¹' Dl) (σ.symm (m - s)) r := by
  have hsC : s ∈ Om ∧ fderiv ℝ P s = 0 := (Set.ext_iff.1 hcrit s).2 (Or.inl rfl)
  have hmC : m ∈ Om ∧ fderiv ℝ P m = 0 := (Set.ext_iff.1 hcrit m).2 (Or.inr rfl)
  set S := {x ∈ Om | P s < P x}
  have hSo : IsOpen S := hOm.inter (isOpen_lt continuous_const hP.continuous)
  have hDo : IsOpen Dl := hDl ▸ hSo.connectedComponentIn
  have hmD : m ∈ Dl := hDl ▸ mem_connectedComponentIn ⟨hmC.1, hlt⟩
  have hDS : Dl ⊆ S := hDl ▸ connectedComponentIn_subset _ _
  have hcomp : ∀ T, IsPreconnected T → T ⊆ S → (T ∩ Dl).Nonempty → T ⊆ Dl := by
    rintro T hT hTS ⟨z, hzT, hzD⟩
    rw [hDl] at hzD ⊢
    rw [connectedComponentIn_eq hzD]
    exact hT.subset_connectedComponentIn hzT hTS
  have hsymm : ∀ x u v, fderiv ℝ (fderiv ℝ P) x u v = fderiv ℝ (fderiv ℝ P) x v u :=
    fun x => ContDiffAt.isSymmSndFDerivAt (hP.contDiffAt (x := x))
      (by simp; exact WithTop.coe_le_coe.2 le_top)
  -- the second derivative at a critical point with values on one side only is definite
  have hsemi : ∀ x, (∀ u, (∀ v, fderiv ℝ (fderiv ℝ P) x u v = 0) → u = 0) →
      ∀ ε : ℝ, (∀ v, 0 ≤ ε * fderiv ℝ (fderiv ℝ P) x v v) → ε ≠ 0 →
        ∀ v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ P) x v v := by
    intro x hn ε hε hε0 v hv
    refine (hε v).lt_of_ne fun h0 => hv (hn v fun w => ?_)
    set H := fderiv ℝ (fderiv ℝ P) x
    have hq : ∀ t : ℝ, 0 ≤ t * (2 * (ε * H v w)) + t ^ 2 * (ε * H w w) := fun t => by
      have := hε (v + t • w)
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, mul_add] at this
      rw [hsymm x w v] at this
      nlinarith
    by_contra hvw
    have hb : ε * H v w ≠ 0 := mul_ne_zero hε0 hvw
    have h1 := hq (-(ε * H v w) / (|ε * H w w| + 1))
    have hA : 0 < |ε * H w w| + 1 := by positivity
    field_simp at h1
    nlinarith [le_abs_self (ε * H w w), mul_self_pos.2 hb]
  -- a definite second derivative gives strict values
  have hstrict : ∀ ε : ℝ, |ε| = 1 → (∀ v, v ≠ 0 → 0 < ε * fderiv ℝ (fderiv ℝ P) s v v) →
      ∃ r > 0, ∀ v : ℝ × ℝ, ‖v‖ ≤ r → v ≠ 0 → 0 < ε * (P (s + v) - P s) := by
    intro ε hε hpos
    set H := fderiv ℝ (fderiv ℝ P) s
    have hne : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := ⟨(1, 0), by simp [Prod.norm_def]⟩
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn hne
      (f := fun v => ε * H v v) (by fun_prop)
    have hw0 : w ≠ 0 := fun h0 => by simp [h0] at hw
    set μ := ε * H w w
    have hμ : 0 < μ := hpos w hw0
    obtain ⟨r, hr, hbd⟩ := exists_secondOrder_bound hP hsC.2 (θ := μ / 4) (by positivity)
    refine ⟨r, hr, fun v hv hv0 => ?_⟩
    have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have h1 : μ ≤ ε * H (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) :=
      hmin (by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    field_simp at h1
    have h2 : |ε * (P (s + v) - P s - H v v / 2)| ≤ μ / 4 * ‖v‖ ^ 2 := by
      rw [abs_mul, hε, one_mul]; exact (hbd v hv).2
    nlinarith [(abs_le.1 h2).1, pow_pos hn 2]
  set H := fderiv ℝ (fderiv ℝ P) s
  obtain ⟨u, hu⟩ : ∃ u, 0 < H u u := by
    by_contra! hle
    have hdef := hsemi s hns (-1) (fun v => by linarith [hle v]) (by simp)
    obtain ⟨r, hr, hneg⟩ := hstrict (-1) (by simp) hdef
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 hs r hr
    rcases eq_or_ne y s with rfl | hys
    · exact lt_irrefl _ (hDS hyD).2
    have := hneg (y - s) (by rw [← dist_eq_norm, dist_comm]; exact hy.le) (sub_ne_zero.2 hys)
    rw [add_sub_cancel] at this
    linarith [(hDS hyD).2]
  obtain ⟨w, hw⟩ : ∃ w, H w w < 0 := by
    by_contra! hle
    have hdef := hsemi s hns 1 (fun v => by linarith [hle v]) (by simp)
    obtain ⟨r, hr, hpos⟩ := hstrict 1 (by simp) hdef
    obtain ⟨r', hr', hball⟩ := Metric.isOpen_iff.1 hOm s hsC.1
    set ρ := min r (r' / 2)
    have hρ : 0 < ρ := lt_min hr (by linarith)
    set T := (fun v => s + v) '' (Metric.closedBall (0 : ℝ × ℝ) ρ \ {0})
    have hT : IsPreconnected T :=
      (isPreconnected_punctured_closedBall ρ).image _ (by fun_prop)
    have hTS : T ⊆ S := by
      rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      refine ⟨hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        linarith [min_le_right r (r' / 2)]
      · linarith [hpos v (hv.trans (min_le_left _ _)) hv0]
    have hmemT : ∀ y, y ∈ S → dist s y < ρ → y ∈ T := fun y hy hd => by
      refine ⟨y - s, ⟨?_, fun h0 => ?_⟩, by simp⟩
      · rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]; exact hd.le
      · exact (lt_irrefl (P s)) (by simpa [sub_eq_zero.1 h0] using hy.2)
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1 hs ρ hρ
    obtain ⟨z, ⟨hzS, hzD⟩, hz⟩ := Metric.mem_closure_iff.1 htwin ρ hρ
    exact hzD (hcomp T hT hTS ⟨y, hmemT y (hDS hyD) hy, hyD⟩ (hmemT z hzS hz))
  obtain ⟨σ₀, hσ₀⟩ := exists_linear_saddle_coordinates (hsymm s) hu hw
  -- climbing to the maximum
  have hmax : IsMaxOn P (closure Dl) m := by
    obtain ⟨y, hy, hmax⟩ := hC.exists_isMaxOn ⟨m, subset_closure hmD⟩ hP.continuous.continuousOn
    have hyS : y ∈ S := ⟨hsub hy, hlt.trans_le (hmax (subset_closure hmD))⟩
    have hyD : y ∈ Dl := by
      obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hSo y hyS
      obtain ⟨z, hzD, hz⟩ := Metric.mem_closure_iff.1 hy ρ hρ
      exact hcomp _ (convex_ball y ρ).isPreconnected hb
        ⟨z, by rwa [Metric.mem_ball, dist_comm], hzD⟩ (Metric.mem_ball_self hρ)
    have hd : fderiv ℝ P y = 0 :=
      (hmax.isLocalMax (mem_of_superset (hDo.mem_nhds hyD) subset_closure)).fderiv_eq_zero
    rcases (Set.ext_iff.1 hcrit y).1 ⟨hyS.1, hd⟩ with rfl | rfl
    · exact absurd hyS.2 (lt_irrefl _)
    · exact hmax
  set Hm := fderiv ℝ (fderiv ℝ P) m
  have hnegm : ∀ v, v ≠ 0 → 0 < -1 * Hm v v := by
    refine hsemi m hnm (-1) (fun v => ?_) (by simp)
    by_contra! hv
    have hpos : 0 < Hm v v := by linarith
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 fun h0 => by simp [h0] at hpos
    obtain ⟨r, hr, hbd⟩ := exists_secondOrder_bound hP hmC.2
      (θ := Hm v v / (4 * ‖v‖ ^ 2)) (by positivity)
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hDo m hmD
    set t := min r (ρ / 2) / ‖v‖
    have ht : 0 < t := div_pos (lt_min hr (by linarith)) hv0
    have htn : ‖t • v‖ = min r (ρ / 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      simp [t, hv0.ne']
    have h1 := (abs_le.1 (hbd (t • v) (htn.le.trans (min_le_left _ _))).2).1
    have h2 : P (m + t • v) ≤ P m := hmax (subset_closure (hball (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htn]
      linarith [min_le_right r (ρ / 2)])))
    simp only [map_smul, smul_apply, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h1
    field_simp at h1
    nlinarith [pow_pos ht 2, mul_pos (pow_pos ht 2) hpos]
  have hclimb : ∀ᶠ x in 𝓝 m, x ≠ m → 0 < fderiv ℝ P x (m - x) := by
    have hne : (Metric.sphere (0 : ℝ × ℝ) 1).Nonempty := ⟨(1, 0), by simp [Prod.norm_def]⟩
    obtain ⟨w, hw, hmin⟩ := (isCompact_sphere (0 : ℝ × ℝ) 1).exists_isMinOn hne
      (f := fun v => -1 * Hm v v) (by fun_prop)
    have hμ : 0 < -1 * Hm w w := hnegm w fun h0 => by simp [h0] at hw
    obtain ⟨r, hr, hbd⟩ := exists_secondOrder_bound hP hmC.2 (θ := -1 * Hm w w / 2) (by linarith)
    filter_upwards [Metric.closedBall_mem_nhds m hr] with x hx hxm
    set v := x - m
    have hn : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hxm)
    have h1 : -1 * Hm w w ≤ -1 * Hm (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := hmin (by simp [norm_smul, hn.ne'])
    simp only [map_smul, smul_apply, smul_eq_mul] at h1
    field_simp at h1
    have h2 := (abs_le.1 ((hbd v (by simpa [v, ← dist_eq_norm] using hx)).1 v)).2
    rw [show m + v = x by simp [v]] at h2
    rw [show m - x = -v by simp [v], map_neg]
    nlinarith [pow_pos hn 2]
  -- the estimates in linear coordinates, for either orientation
  obtain ⟨δ, hδ, hballs⟩ := Metric.isOpen_iff.1 hOm s hsC.1
  have key : ∀ σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ),
      (∀ v v', H (σ v) (σ v') = v.1 * v'.1 - v.2 * v'.2) →
      ∃ r, IsSaddleChart (fun v => P (s + σ v)) r ∧
        ∀ v, ‖v‖ ≤ r → s + σ v ∈ Om := by
    intro σ hσ
    set A := ‖(σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖
    have hA : 0 ≤ A := norm_nonneg _
    have hσn : ∀ v, ‖σ v‖ ≤ A * ‖v‖ := fun v =>
      (σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ).le_opNorm v
    set θ := 1 / (8 * (A + 1) ^ 2)
    obtain ⟨r₀, hr₀, hbd⟩ := exists_secondOrder_bound hP hsC.2 (θ := θ) (by positivity)
    set r := min r₀ (δ / 2) / (A + 1)
    have hrn : ∀ v : ℝ × ℝ, ‖v‖ ≤ r → ‖σ v‖ ≤ min r₀ (δ / 2) := fun v hv => by
      refine (hσn v).trans (le_trans ?_ ((le_div_iff₀ (show (0 : ℝ) < A + 1 by linarith)).1 hv))
      nlinarith [norm_nonneg v]
    have hθ : θ * ((A + 1) * (A + 1)) = 1 / 8 := by simp only [θ]; field_simp
    have hfd : ∀ v w, fderiv ℝ (fun v => P (s + σ v)) v w = fderiv ℝ P (s + σ v) (σ w) :=
      fun v w => by
        have h1 : HasFDerivAt (fun v => s + σ v) (σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) v :=
          σ.hasFDerivAt.const_add s
        have h2 := ((hP.differentiable (by simp) (s + σ v)).hasFDerivAt.comp v h1).fderiv
        exact DFunLike.congr_fun h2 w
    have hpart : ∀ v w : ℝ × ℝ, ‖v‖ ≤ r → ‖w‖ ≤ 1 →
        |fderiv ℝ P (s + σ v) (σ w) - H (σ v) (σ w)| ≤ ‖v‖ / 8 := fun v w hv hw => by
      refine ((hbd _ ((hrn v hv).trans (min_le_left _ _))).1 (σ w)).trans ?_
      have hv' := (hσn v).trans
        (mul_le_mul_of_nonneg_right (show A ≤ A + 1 by linarith) (norm_nonneg v))
      have hw' : ‖σ w‖ ≤ A + 1 := (hσn w).trans (by nlinarith [norm_nonneg w])
      calc θ * ‖σ v‖ * ‖σ w‖ ≤ θ * ((A + 1) * ‖v‖) * (A + 1) := by gcongr
        _ = θ * ((A + 1) * (A + 1)) * ‖v‖ := by ring
        _ = ‖v‖ / 8 := by rw [hθ]; ring
    refine ⟨r, ⟨div_pos (lt_min hr₀ (by linarith)) (by linarith),
      hP.comp (contDiff_const.add σ.contDiff), fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩,
      fun v hv => hballs ?_⟩
    · have := hpart v (1, 0) hv (by simp [Prod.norm_def])
      rw [hσ] at this
      simpa [hfd] using this
    · have := hpart v (0, 1) hv (by simp [Prod.norm_def])
      rw [hσ] at this
      simpa [hfd] using this
    · have h := (hbd _ ((hrn v hv).trans (min_le_left _ _))).2
      rw [hσ] at h
      simp only [map_zero, add_zero, sq]
      refine h.trans ?_
      have hv' := (hσn v).trans
        (mul_le_mul_of_nonneg_right (show A ≤ A + 1 by linarith) (norm_nonneg v))
      calc θ * ‖σ v‖ ^ 2 ≤ θ * ((A + 1) * ‖v‖) ^ 2 := by gcongr
        _ = θ * ((A + 1) * (A + 1)) * ‖v‖ ^ 2 := by ring
        _ = ‖v‖ * ‖v‖ / 8 := by rw [hθ]; ring
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      linarith [(hrn v hv).trans (min_le_right _ _)]
  -- choose the orientation with the lobe on the left
  obtain ⟨σ, r, hch, hOmr, hleft⟩ : ∃ (σ : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)) (r : ℝ),
      IsSaddleChart (fun v => P (s + σ v)) r ∧ (∀ v, ‖v‖ ≤ r → s + σ v ∈ Om) ∧
        s + σ (-r, 0) ∈ Dl := by
    obtain ⟨r, hch, hOmr⟩ := key σ₀ hσ₀
    obtain ⟨y, hyD, hy⟩ := Metric.mem_closure_iff.1
      (show (0 : ℝ × ℝ) ∈ closure ((fun v => s + σ₀ v) ⁻¹' Dl) from by
        have := (Homeomorph.addLeft s).preimage_closure Dl
        have h2 := σ₀.toHomeomorph.preimage_closure ((Homeomorph.addLeft s) ⁻¹' Dl)
        refine h2.subset ?_
        rw [← this]
        simpa using hs) r hch.pos
    rw [dist_zero_left] at hy
    obtain ⟨-, hiff⟩ := hch.mem_iff_axis (D := (fun v => s + σ₀ v) ⁻¹' Dl)
      (S := (fun v => s + σ₀ v) ⁻¹' S)
      (fun z hz hzP => ⟨hOmr z hz, by simpa using hzP⟩)
      (fun T hT hTS hTD => image_subset_iff.1 (hcomp _ (hT.image _ (by fun_prop))
        (image_subset_iff.2 hTS) (hTD.image _ |>.mono (image_inter_subset _ _ _ |>.trans
          (inter_subset_inter_right _ (image_preimage_subset _ _))))))
      hy.le (by simpa using (hDS hyD).2)
    have hax := hiff.1 hyD
    by_cases hy1 : 0 < y.1
    · rw [if_pos hy1] at hax
      set ν : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
        (ContinuousLinearEquiv.neg ℝ).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
      have hν : ∀ v : ℝ × ℝ, ν v = (-v.1, v.2) := fun v => rfl
      obtain ⟨r', hch', hOmr'⟩ := key (ν.trans σ₀) fun v v' => by
        show H (σ₀ (ν v)) (σ₀ (ν v')) = _
        rw [hσ₀, hν, hν]; ring
      refine ⟨_, r', hch', hOmr', ?_⟩
      simp only [ContinuousLinearEquiv.trans_apply, hν, neg_neg]
      have hT : IsPreconnected ((fun u : ℝ => s + σ₀ (u, 0)) '' uIcc r r') :=
        isPreconnected_uIcc.image _ (by fun_prop)
      refine hcomp _ hT ?_ ⟨_, ⟨r, left_mem_uIcc, rfl⟩, hax⟩ ⟨r', right_mem_uIcc, rfl⟩
      rintro _ ⟨u, hu, rfl⟩
      have hu0 : 0 < u := lt_of_lt_of_le (lt_min hch.pos hch'.pos) hu.1
      by_cases hur : u ≤ r
      · have hn : ‖((u, 0) : ℝ × ℝ)‖ ≤ r := by
          simpa [Prod.norm_def, abs_of_pos hu0, hch.pos.le] using hur
        refine ⟨hOmr _ hn, ?_⟩
        have := hch.add_sq_le hn (by simp)
        simp at this
        nlinarith
      · have hn : ‖((-u, 0) : ℝ × ℝ)‖ ≤ r' := by
          have : u ≤ r' := (le_max_iff.1 hu.2).resolve_left hur
          simpa [Prod.norm_def, abs_of_pos hu0, hch'.pos.le] using this
        have hO := hOmr' _ hn
        have := hch'.add_sq_le hn (by simp)
        simp [hν, Prod.mk_zero_zero] at this hO
        exact ⟨hO, by nlinarith⟩
    · rw [if_neg hy1] at hax
      exact ⟨σ₀, r, hch, hOmr, hax⟩
  set τ := fun v => s + σ v with hτ
  set τh : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := σ.toHomeomorph.trans (Homeomorph.addLeft s)
  have hτh : ⇑τh = τ := rfl
  have hcl : closure (τ ⁻¹' Dl) = τ ⁻¹' closure Dl := (hτh ▸ (τh.preimage_closure Dl).symm)
  have hτm : τ (σ.symm (m - s)) = m := by simp [hτ]
  have hτ0 : τ 0 = s := by simp [hτ]
  have hfd : ∀ v w, fderiv ℝ (fun v => P (τ v)) v w = fderiv ℝ P (τ v) (σ w) := fun v w => by
    have h1 : HasFDerivAt τ (σ : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) v := σ.hasFDerivAt.const_add s
    exact DFunLike.congr_fun
      ((hP.differentiable (by simp) (τ v)).hasFDerivAt.comp v h1).fderiv w
  have hcomp' : ∀ T, IsPreconnected T → T ⊆ τ ⁻¹' S → (T ∩ τ ⁻¹' Dl).Nonempty →
      T ⊆ τ ⁻¹' Dl := fun T hT hTS hTD => image_subset_iff.1
    (hcomp _ (hT.image _ (by fun_prop)) (image_subset_iff.2 hTS)
      ((hTD.image τ).mono ((image_inter_subset _ _ _).trans
        (inter_subset_inter_right _ (image_preimage_subset _ _)))))
  refine ⟨σ, r, hch, hOm.preimage (by fun_prop), fun v hv => hOmr v (by simpa using hv), ?_,
    by show τ _ ∈ Dl; rw [hτm]; exact hmD, hDo.preimage (by fun_prop), ?_, ?_,
    hcl ▸ hτh ▸ τh.isCompact_preimage.2 hC, hcl.subset.trans (preimage_mono hsub), ?_, ?_, ?_⟩
  · intro v hv
    have h : fderiv ℝ (fun v => P (τ v)) v = 0 ↔ fderiv ℝ P (τ v) = 0 := by
      constructor <;> intro h <;> refine ContinuousLinearMap.ext fun w => ?_
      · have := DFunLike.congr_fun h (σ.symm w)
        simpa [hfd] using this
      · simp [hfd, h]
    rw [h]
    have := Set.ext_iff.1 hcrit (τ v)
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] at this
    rw [show fderiv ℝ P (τ v) = 0 ↔ τ v = s ∨ τ v = m from
      ⟨fun h => this.1 ⟨hv, h⟩, fun h => (this.2 h).2⟩]
    exact or_congr ⟨fun h => τh.injective (h.trans hτ0.symm), fun h => h ▸ hτ0⟩
      ⟨fun h => τh.injective (h.trans hτm.symm), fun h => h ▸ hτm⟩
  · intro v hv
    exact ⟨(hDS hv).1, by simpa using (hDS hv).2⟩
  · intro T hT hTS hTD
    exact hcomp' T hT (fun v hv => ⟨(hTS hv).1, by simpa [hτ] using (hTS hv).2⟩) hTD
  · rw [hcl]; show τ 0 ∈ closure Dl; rwa [hτ0]
  · intro v hv hvP
    have hS : ∀ z, ‖z‖ ≤ r → P (τ 0) < P (τ z) → z ∈ τ ⁻¹' S :=
      fun z hz hzP => ⟨hOmr z hz, by simpa [hτ0] using hzP⟩
    obtain ⟨hv0, hiff⟩ := hch.mem_iff_axis hS hcomp' hv hvP
    rw [hiff]
    rcases lt_or_gt_of_ne hv0 with h0 | h0
    · simp [h0.not_gt, h0, hleft, hτ]
    · simp only [h0, if_true, h0.not_gt, iff_false]
      intro hR
      -- otherwise both sides are in the lobe and nothing else reaches the saddle
      obtain ⟨z, ⟨hzS, hzD⟩, hz⟩ := Metric.mem_closure_iff.1
        (show (0 : ℝ × ℝ) ∈ closure (τ ⁻¹' (S \ Dl)) from by
          rw [← hτh, ← τh.preimage_closure]; simpa [hτh, hτ0] using htwin) r hch.pos
      rw [dist_zero_left] at hz
      obtain ⟨-, hziff⟩ := hch.mem_iff_axis hS hcomp' hz.le (by simpa [hτ0] using hzS.2)
      refine hzD (hziff.2 ?_)
      split_ifs
      · exact hR
      · exact hleft
  · have ht : Tendsto τ (𝓝 (σ.symm (m - s))) (𝓝 m) := by
      conv_rhs => rw [← hτm]
      exact (show Continuous τ by fun_prop).continuousAt
    filter_upwards [ht.eventually hclimb] with v hv hne
    rw [hfd, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      show m - s - σ v = m - τ v by simp [hτ]; abel]
    exact hv fun h => hne (τh.injective (h.trans hτm.symm))

end Canon.BridgeSphere
