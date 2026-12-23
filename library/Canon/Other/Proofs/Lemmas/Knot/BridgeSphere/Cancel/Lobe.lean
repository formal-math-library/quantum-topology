import Canon.Other.Proofs.Lemmas.Analysis.SmoothFlow
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Cancel.Saddle
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall

/-!
# A linearising coordinate of a lobe

A field rises everywhere in a lobe, is linear near the saddle and radial near the maximum. All of
the closed lobe but the saddle flows into the maximum, and carrying the radial coordinate there
back along the flow gives a coordinate of the lobe in which the flow is a contraction.

## Main definitions

* `Canon.BridgeSphere.IsLobeFlow`: the flow of such a field.
* `Canon.BridgeSphere.IsLobeCoordinate`: a coordinate in which it contracts.

## Main statements

* `Canon.BridgeSphere.IsSaddleLobe.exists_isLobeFlow`
* `Canon.BridgeSphere.IsLobeFlow.exists_isLobeCoordinate`
-/

noncomputable section

open scoped ContDiff Topology NNReal
open Set Filter Metric Real

namespace Canon.BridgeSphere

variable {P : ℝ × ℝ → ℝ} {Om Dl : Set (ℝ × ℝ)} {m : ℝ × ℝ} {r : ℝ} {x : ℝ × ℝ}

namespace IsSaddleLobe

variable (h : IsSaddleLobe P Om Dl m r)
include h

lemma le_of_mem_closure (hx : x ∈ closure Dl) : P 0 ≤ P x :=
  closure_minimal (fun _ hy => (h.lobe_subset hy).2.le)
    (isClosed_le continuous_const h.chart.smooth.continuous) hx

lemma mem_of_lt (hx : x ∈ closure Dl) (hlt : P 0 < P x) : x ∈ Dl := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1
    (h.isOpen_domain.inter (isOpen_lt continuous_const h.chart.smooth.continuous)) x
    ⟨h.closure_subset hx, hlt⟩
  obtain ⟨z, hzD, hz⟩ := Metric.mem_closure_iff.1 hx ρ hρ
  exact h.component _ (convex_ball x ρ).isPreconnected hb
    ⟨z, by rwa [Metric.mem_ball, dist_comm], hzD⟩ (Metric.mem_ball_self hρ)

lemma top_lt : P 0 < P m := (h.lobe_subset h.top_mem).2

lemma ne_zero_of_mem (hx : x ∈ Dl) : x ≠ 0 := fun e =>
  lt_irrefl (P 0) (e ▸ (h.lobe_subset hx).2)

lemma fderiv_ne_zero (hx : x ∈ closure Dl) (h0 : x ≠ 0) (hm : x ≠ m) : fderiv ℝ P x ≠ 0 :=
  fun e => ((h.critical x (h.closure_subset hx)).1 e).elim h0 hm

lemma le_top (hx : x ∈ closure Dl) : P x ≤ P m := by
  obtain ⟨y, hy, hmax⟩ := h.compact.exists_isMaxOn ⟨m, subset_closure h.top_mem⟩
    h.chart.smooth.continuous.continuousOn
  have hlt := h.top_lt.trans_le (hmax (subset_closure h.top_mem))
  have hyD := h.mem_of_lt hy hlt
  have hd : fderiv ℝ P y = 0 :=
    (hmax.isLocalMax (mem_of_superset (h.isOpen_lobe.mem_nhds hyD) subset_closure)).fderiv_eq_zero
  rcases (h.critical y (h.closure_subset hy)).1 hd with e | e
  · exact absurd (e ▸ hlt) (lt_irrefl _)
  · exact e ▸ hmax hx

lemma lt_norm_top : r < ‖m‖ := by
  by_contra! hle
  have := h.chart.rises hle (h.ne_zero_of_mem h.top_mem)
  rw [(h.critical m (h.closure_subset (subset_closure h.top_mem))).2 (Or.inr rfl)] at this
  exact lt_irrefl _ this

/-- Near the saddle the closed lobe lies in the left half of the double cone `|b| ≤ 2 |a|`. -/
lemma fst_neg (hx : x ∈ closure Dl) (hxr : ‖x‖ < r) (h0 : x ≠ 0) :
    x.1 < 0 ∧ |x.2| ≤ 2 * |x.1| := by
  have hb := h.chart.abs_snd_le hxr.le (h.le_of_mem_closure hx)
  refine ⟨?_, hb⟩
  rcases lt_trichotomy x.1 0 with h1 | h1 | h1
  · exact h1
  · refine absurd (Prod.ext h1 ?_) h0
    simpa [h1] using hb
  · obtain ⟨y, ⟨hy1, hyr⟩, hyD⟩ := mem_closure_iff_nhds.1 hx {y | 0 < y.1 ∧ ‖y‖ < r}
      (IsOpen.mem_nhds ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_norm continuous_const)) ⟨h1, hxr⟩)
    exact absurd hy1 ((h.mem_iff y (le_of_lt hyr) (h.lobe_subset hyD).2).1 hyD).not_gt

lemma axis_mem {t : ℝ} (ht : 0 < t) (htr : t ≤ r) : ((-t, 0) : ℝ × ℝ) ∈ Dl := by
  have hn : ‖((-t, 0) : ℝ × ℝ)‖ ≤ r := by simp [Prod.norm_def, abs_of_pos ht, htr, h.chart.pos.le]
  refine (h.mem_iff _ hn ?_).2 (by simpa using ht)
  have := h.chart.add_sq_le hn (by simp [abs_of_pos ht, ht.le])
  simp at this
  nlinarith

end IsSaddleLobe

/-- The flow `Φ` of a field `X` along which `P` does not fall, which rises in the closed lobe off
the critical points, is `(a, -b)` near the saddle and points to the maximum near it. -/
structure IsLobeFlow (P : ℝ × ℝ → ℝ) (Dl : Set (ℝ × ℝ)) (m : ℝ × ℝ) (r : ℝ)
    (X : ℝ × ℝ → ℝ × ℝ) (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ) => Φ p.1 p.2
  zero : ∀ x, Φ 0 x = x
  add : ∀ s t x, Φ (s + t) x = Φ s (Φ t x)
  deriv : ∀ x t, HasDerivAt (fun u => Φ u x) (X (Φ t x)) t
  mono : ∀ x, 0 ≤ fderiv ℝ P x (X x)
  rises : ∀ x ∈ closure Dl, x ≠ 0 → x ≠ m → 0 < fderiv ℝ P x (X x)
  field_saddle : ∀ x : ℝ × ℝ, ‖x‖ ≤ r / 2 → X x = (x.1, -x.2)
  saddle : ∀ (x : ℝ × ℝ) (t : ℝ), 0 ≤ t → |x.1 * exp t| ≤ r / 2 → |x.2| ≤ r / 2 →
    Φ t x = (x.1 * exp t, x.2 * exp (-t))
  pos : 0 < ρ
  ball_subset : closedBall m ρ ⊆ Dl
  field_top : ∀ x ∈ closedBall m ρ, X x = m - x
  top : ∀ x ∈ closedBall m ρ, ∀ t, 0 ≤ t → Φ t x = m + exp (-t) • (x - m)

/-- A coordinate `z` of an open set `A` containing the closed lobe but the saddle, in which the
flow is the contraction `e⁻ᵗ`, with the maximum at `0` and the axis from the saddle towards
`(1, 0)`. -/
structure IsLobeCoordinate (Dl : Set (ℝ × ℝ)) (m : ℝ × ℝ) (r : ℝ) (X : ℝ × ℝ → ℝ × ℝ)
    (Φ : ℝ → ℝ × ℝ → ℝ × ℝ) (ρ : ℝ) (A : Set (ℝ × ℝ)) (z : ℝ × ℝ → ℝ × ℝ) : Prop where
  isOpen : IsOpen A
  subset : closure Dl \ {0} ⊆ A
  smooth : ContDiffOn ℝ ∞ z A
  equivariant : ∀ x ∈ A, ∀ t, Φ t x ∈ A ∧ z (Φ t x) = exp (-t) • z x
  injOn : InjOn z A
  eq_zero_iff : ∀ x ∈ A, z x = 0 ↔ x = m
  injective_fderiv : ∀ x ∈ A, Function.Injective (fderiv ℝ z x)
  fderiv_field : ∀ x ∈ A, fderiv ℝ z x (X x) = -z x
  ball_subset : closedBall m ρ ⊆ A
  axis : z (-(r / 4), 0) = (1, 0)

/-- A lobe has such a flow. -/
theorem IsSaddleLobe.exists_isLobeFlow (h : IsSaddleLobe P Om Dl m r) :
    ∃ X Φ ρ, IsLobeFlow P Dl m r X Φ ρ := by
  have hr := h.chart.pos
  have hm := h.lt_norm_top
  obtain ⟨ρ₀, hρ₀, hρsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (h.isOpen_lobe.mem_nhds h.top_mem) h.climbs)
  set ρ := min ρ₀ (‖m‖ - r) / 3
  have hρ : 0 < ρ := div_pos (lt_min hρ₀ (by linarith)) (by norm_num)
  have hball : ∀ y : ℝ × ℝ, dist y m ≤ 2 * ρ →
      (y ∈ Dl ∧ (y ≠ m → 0 < fderiv ℝ P y (m - y))) ∧ r < ‖y‖ := fun y hy => by
    have h1 : 2 * ρ < min ρ₀ (‖m‖ - r) := by simp only [ρ] at hρ ⊢; linarith
    refine ⟨hρsub (Metric.mem_ball.2 (hy.trans_lt (h1.trans_le (min_le_left _ _)))), ?_⟩
    have := dist_triangle (0 : ℝ × ℝ) y m
    rw [dist_zero_left, dist_zero_left] at this
    linarith [min_le_right ρ₀ (‖m‖ - r)]
  obtain ⟨R, hR⟩ := (h.compact.union (isCompact_closedBall (0 : ℝ × ℝ) r)).isBounded.subset_closedBall 0
  set R' := max R (‖m‖ + 2 * ρ) + 1
  have hR' : 0 < R' := by have := norm_nonneg m; linarith [le_max_right R (‖m‖ + 2 * ρ)]
  set χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R', R' + 1, hR', by linarith⟩
  set φ₀ : ContDiffBump (0 : ℝ × ℝ) := ⟨r / 2, 3 * r / 4, by linarith, by linarith⟩
  set φm : ContDiffBump m := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  set grad : ℝ × ℝ → ℝ × ℝ := fun y => (fderiv ℝ P y (1, 0), fderiv ℝ P y (0, 1))
  set Y : ℝ × ℝ → ℝ × ℝ := fun y => φ₀ y • (y.1, -y.2) +
    (1 - φ₀ y) • (φm y • (m - y) + (1 - φm y) • grad y)
  set X : ℝ × ℝ → ℝ × ℝ := fun y => χ y • Y y
  have hgrad : ContDiff ℝ ∞ grad :=
    (((h.chart.smooth.fderiv_right (by simp)).clm_apply contDiff_const).prodMk
      ((h.chart.smooth.fderiv_right (by simp)).clm_apply contDiff_const))
  have hY : ContDiff ℝ ∞ Y :=
    (φ₀.contDiff.smul (contDiff_fst.prodMk contDiff_snd.neg)).add
      ((contDiff_const.sub φ₀.contDiff).smul ((φm.contDiff.smul (contDiff_const.sub contDiff_id)).add
        ((contDiff_const.sub φm.contDiff).smul hgrad)))
  have hX : ContDiff ℝ ∞ X := χ.contDiff.smul hY
  have hXc : HasCompactSupport X := χ.hasCompactSupport.smul_right
  have hX0 : ∀ y : ℝ × ℝ, ‖y‖ ≤ r / 2 → X y = (y.1, -y.2) := fun y hy => by
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖y‖ ≤ R' by
      linarith [le_max_right R (‖m‖ + 2 * ρ)]))
    have h2 : φ₀ y = 1 := φ₀.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
    simp [X, Y, h1, h2]
  have hXm : ∀ y ∈ closedBall m ρ, X y = m - y := fun y hy => by
    rw [mem_closedBall] at hy
    have h1 : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖y‖ ≤ R' by
      have := dist_triangle y m (0 : ℝ × ℝ)
      rw [dist_zero_right, dist_zero_right] at this
      linarith [le_max_right R (‖m‖ + 2 * ρ)]))
    have h2 : φ₀ y = 0 := φ₀.zero_of_le_dist (show 3 * r / 4 ≤ dist y 0 by
      rw [dist_zero_right]; linarith [(hball y (by linarith)).2])
    have h3 : φm y = 1 := φm.one_of_mem_closedBall (mem_closedBall.2 hy)
    simp [X, Y, h1, h2, h3]
  have hPY : ∀ y, 0 ≤ fderiv ℝ P y (Y y) ∧ (fderiv ℝ P y ≠ 0 → y ≠ 0 → y ≠ m →
      0 < fderiv ℝ P y (Y y)) := fun y => by
    have hg : fderiv ℝ P y (grad y) =
        fderiv ℝ P y (1, 0) ^ 2 + fderiv ℝ P y (0, 1) ^ 2 := by
      rw [fderiv_apply_eq_partials]; simp [grad]; ring
    have e : fderiv ℝ P y (Y y) = φ₀ y * fderiv ℝ P y (y.1, -y.2) +
        (1 - φ₀ y) * (φm y * fderiv ℝ P y (m - y) + (1 - φm y) * fderiv ℝ P y (grad y)) := by
      simp only [Y, map_add, map_smul, smul_eq_mul]
    have hA : 0 < φ₀ y → 0 ≤ fderiv ℝ P y (y.1, -y.2) ∧
        (y ≠ 0 → 0 < fderiv ℝ P y (y.1, -y.2)) := fun hp => by
      have hy : ‖y‖ ≤ r := by
        by_contra! hlt
        exact hp.ne' (φ₀.zero_of_le_dist (show 3 * r / 4 ≤ dist y 0 by
          rw [dist_zero_right]; linarith))
      refine ⟨?_, h.chart.rises hy⟩
      rcases eq_or_ne y 0 with rfl | hy0
      · simp [Prod.mk_zero_zero]
      · exact (h.chart.rises hy hy0).le
    have hB : 0 < φm y → 0 ≤ fderiv ℝ P y (m - y) ∧ (y ≠ m → 0 < fderiv ℝ P y (m - y)) :=
      fun hp => by
      have hy : dist y m ≤ 2 * ρ := by
        by_contra! hlt
        exact hp.ne' (φm.zero_of_le_dist hlt.le)
      refine ⟨?_, (hball y hy).1.2⟩
      rcases eq_or_ne y m with rfl | hym
      · simp
      · exact ((hball y hy).1.2 hym).le
    have hG : fderiv ℝ P y ≠ 0 → 0 < fderiv ℝ P y (grad y) := fun hd => by
      rw [hg]
      by_contra! hle
      refine hd (ContinuousLinearMap.ext fun v => ?_)
      have h1 : fderiv ℝ P y (1, 0) = 0 := by nlinarith [sq_nonneg (fderiv ℝ P y (0, 1))]
      have h2 : fderiv ℝ P y (0, 1) = 0 := by nlinarith [sq_nonneg (fderiv ℝ P y (1, 0))]
      rw [fderiv_apply_eq_partials, h1, h2]; simp
    have hG0 : 0 ≤ fderiv ℝ P y (grad y) := hg ▸ by positivity
    rw [e]
    refine ⟨?_, fun hd h0 hne => ?_⟩
    · refine add_nonneg ?_ (mul_nonneg (sub_nonneg.2 φ₀.le_one)
        (add_nonneg ?_ (mul_nonneg (sub_nonneg.2 φm.le_one) hG0)))
      · rcases φ₀.nonneg.eq_or_lt (a := (0 : ℝ)) (b := φ₀ y) with e' | e'
        · simp [← e']
        · exact mul_nonneg e'.le (hA e').1
      · rcases φm.nonneg.eq_or_lt (a := (0 : ℝ)) (b := φm y) with e' | e'
        · simp [← e']
        · exact mul_nonneg e'.le (hB e').1
    · have hin : 0 < φm y * fderiv ℝ P y (m - y) + (1 - φm y) * fderiv ℝ P y (grad y) := by
        rcases φm.nonneg.eq_or_lt (a := (0 : ℝ)) (b := φm y) with e' | e'
        · simpa [← e'] using hG hd
        · exact add_pos_of_pos_of_nonneg (mul_pos e' ((hB e').2 hne))
            (mul_nonneg (sub_nonneg.2 φm.le_one) (hG hd).le)
      rcases φ₀.nonneg.eq_or_lt (a := (0 : ℝ)) (b := φ₀ y) with e' | e'
      · simpa [← e'] using hin
      · exact add_pos_of_pos_of_nonneg (mul_pos e' ((hA e').2 h0))
          (mul_nonneg (sub_nonneg.2 φ₀.le_one) hin.le)
  obtain ⟨K, hK⟩ : ∃ K, LipschitzWith K X :=
    ⟨_, (hX.of_le (mod_cast _root_.le_top : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport hXc
      one_ne_zero |>.choose_spec⟩
  obtain ⟨C, hC⟩ := hXc.exists_bound_of_continuous hX.continuous
  obtain ⟨Φ, hΦs, hΦ0, hΦa, hΦd⟩ := exists_smoothFlow (L := C.toNNReal) hK
    (fun y => (hC y).trans (Real.le_coe_toNNReal C)) hX
  have huniq : ∀ (γ : ℝ → ℝ × ℝ) (y : ℝ × ℝ) (t : ℝ), 0 ≤ t → γ 0 = y →
      (∀ u ∈ Icc 0 t, HasDerivAt γ (X (γ u)) u) → Φ t y = γ t := fun γ y t ht h0 hd =>
    ODE_solution_unique (v := fun _ => X) (fun _ => hK)
      (fun u _ => (hΦd y u).continuousAt.continuousWithinAt)
      (fun u _ => (hΦd y u).hasDerivWithinAt)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
      (by rw [hΦ0, h0]) (right_mem_Icc.2 ht)
  refine ⟨X, Φ, ρ, hΦs, hΦ0, hΦa, hΦd, fun y => ?_, fun y hy h0 hne => ?_, hX0,
    fun y t ht h1 h2 => ?_, hρ, fun y hy => (hball y (by
      rw [mem_closedBall] at hy; linarith)).1.1, hXm, fun y hy t ht => ?_⟩
  · simpa [X] using mul_nonneg χ.nonneg (hPY y).1
  · have h1 : χ y = 1 := χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (show ‖y‖ ≤ R' by
      have := mem_closedBall_zero_iff.1 (hR (Or.inl hy))
      linarith [le_max_left R (‖m‖ + 2 * ρ)]))
    simpa [X, h1] using (hPY y).2 (h.fderiv_ne_zero hy h0 hne) h0 hne
  · refine huniq (fun u => (y.1 * exp u, y.2 * exp (-u))) y t ht (by simp) fun u hu => ?_
    refine ((((Real.hasDerivAt_exp u).const_mul y.1).prodMk
      (((hasDerivAt_neg u).exp).const_mul y.2))).congr_deriv ?_
    rw [hX0]
    · simp
    · simp only [Prod.norm_def, Real.norm_eq_abs]
      refine max_le (le_trans ?_ h1) (le_trans ?_ h2)
      · rw [abs_mul, abs_mul, abs_exp, abs_exp]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hu.2) (abs_nonneg _)
      · rw [abs_mul, abs_exp]
        exact mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.2 (by linarith [hu.1]))
  · refine huniq (fun u => m + exp (-u) • (y - m)) y t ht (by simp) fun u hu => ?_
    refine ((((hasDerivAt_neg u).exp).smul_const (y - m)).const_add m).congr_deriv ?_
    rw [hXm _ ?_]
    · simp
    · rw [mem_closedBall, dist_eq_norm] at hy ⊢
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_exp]
      exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by linarith [hu.1]))).trans hy

namespace IsLobeFlow

variable {X : ℝ × ℝ → ℝ × ℝ} {Φ : ℝ → ℝ × ℝ → ℝ × ℝ} {ρ : ℝ} (hF : IsLobeFlow P Dl m r X Φ ρ)
include hF

lemma hasDerivAt_comp (hP : ContDiff ℝ ∞ P) (x : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun u => P (Φ u x)) (fderiv ℝ P (Φ t x) (X (Φ t x))) t :=
  (hP.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (hF.deriv x t)

lemma monotone_comp (hP : ContDiff ℝ ∞ P) (x : ℝ × ℝ) : Monotone fun u => P (Φ u x) :=
  monotone_of_hasDerivAt_nonneg (hF.hasDerivAt_comp hP x) fun _ => hF.mono _

lemma continuous_apply (t : ℝ) : Continuous (Φ t) :=
  hF.smooth.continuous.comp (Continuous.prodMk_right t)

lemma mem_lobe_of_nonneg (h : IsSaddleLobe P Om Dl m r) (hx : x ∈ Dl) {t : ℝ} (ht : 0 ≤ t) :
    Φ t x ∈ Dl := by
  have hd : Disjoint Dl (closure Dl)ᶜ :=
    disjoint_compl_right.mono_left subset_closure
  have hsub : (fun u => Φ u x) '' Icc 0 t ⊆ Dl ∪ (closure Dl)ᶜ := by
    rintro _ ⟨u, hu, rfl⟩
    refine or_iff_not_imp_right.2 fun hc => h.mem_of_lt (not_not.1 hc) ?_
    have := hF.monotone_comp h.chart.smooth x hu.1
    simp only [hF.zero] at this
    exact (h.lobe_subset hx).2.trans_le this
  exact (isPreconnected_Icc.image _ fun u _ =>
      (hF.deriv x u).continuousAt.continuousWithinAt).subset_left_of_subset_union h.isOpen_lobe
    isClosed_closure.isOpen_compl hd hsub ⟨x, ⟨0, left_mem_Icc.2 ht, hF.zero x⟩, hx⟩
    ⟨t, right_mem_Icc.2 ht, rfl⟩

/-- The closed lobe but the saddle enters the lobe at once. -/
lemma mem_lobe_of_pos (h : IsSaddleLobe P Om Dl m r) (hx : x ∈ closure Dl) (h0 : x ≠ 0) {t : ℝ}
    (ht : 0 < t) : Φ t x ∈ Dl := by
  by_cases hlt : P 0 < P x
  · exact hF.mem_lobe_of_nonneg h (h.mem_of_lt hx hlt) ht.le
  have heq : P x = P 0 := le_antisymm (not_lt.1 hlt) (h.le_of_mem_closure hx)
  have hxm : x ≠ m := fun e => hlt (e ▸ h.top_lt)
  have hcl : Φ t x ∈ closure Dl :=
    map_mem_closure (hF.continuous_apply t) hx fun y hy => hF.mem_lobe_of_nonneg h hy ht.le
  refine h.mem_of_lt hcl ?_
  have hm := hF.monotone_comp h.chart.smooth x ht.le
  simp only [hF.zero] at hm
  refine (h.le_of_mem_closure hcl).lt_of_ne fun e => ?_
  have hconst : ∀ᶠ u in 𝓝[>] (0 : ℝ), P (Φ u x) = P x := by
    filter_upwards [Ioc_mem_nhdsGT ht] with u hu
    have a1 := hF.monotone_comp h.chart.smooth x hu.1.le
    have a2 := hF.monotone_comp h.chart.smooth x hu.2
    simp only [hF.zero] at a1 a2
    linarith
  have h1 : HasDerivWithinAt (fun u => P (Φ u x)) 0 (Ioi 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) _ (P x)).congr_of_eventuallyEq hconst (by simp [hF.zero])
  have h2 := (hF.hasDerivAt_comp h.chart.smooth x 0).hasDerivWithinAt (s := Ioi (0 : ℝ))
  have := (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _ h1 h2
  rw [hF.zero] at this
  exact (hF.rises x hx h0 hxm).ne this

/-- Every point of the lobe flows into the ball at the maximum. -/
lemma exists_mem_ball (h : IsSaddleLobe P Om Dl m r) (hx : x ∈ Dl) :
    ∃ t, 0 ≤ t ∧ Φ t x ∈ ball m ρ := by
  by_contra! hout
  set C := (closure Dl ∩ {y | P x ≤ P y}) \ ball m ρ
  have hCc : IsCompact C :=
    (h.compact.inter_right (isClosed_le continuous_const h.chart.smooth.continuous)).diff isOpen_ball
  have hxC : x ∈ C := ⟨⟨subset_closure hx, show P x ≤ P x from le_rfl⟩,
    by simpa [hF.zero] using hout 0 le_rfl⟩
  have hXd : Continuous fun p : ℝ × ℝ => X p := by
    have e : X = fun p => fderiv ℝ (fun q : ℝ × (ℝ × ℝ) => Φ q.1 q.2) (0, p) (1, 0) := funext fun p => by
      have h1 := (hF.smooth.differentiable (by simp) (0, p)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) p))
      simpa [hF.zero] using (hF.deriv p 0).unique h1
    rw [e]
    exact ((hF.smooth.continuous_fderiv (by simp)).comp (Continuous.prodMk_right 0)).clm_apply
      continuous_const
  obtain ⟨w, hw, hmin⟩ := hCc.exists_isMinOn ⟨x, hxC⟩ (f := fun y => fderiv ℝ P y (X y))
    ((h.chart.smooth.continuous_fderiv (by simp)).clm_apply hXd).continuousOn
  set β := fderiv ℝ P w (X w)
  have hβ : 0 < β := by
    refine hF.rises w hw.1.1 (fun e => ?_) (fun e => hw.2 (e ▸ mem_ball_self hF.pos))
    exact (h.lobe_subset hx).2.not_ge (e ▸ hw.1.2)
  set T := (P m - P x) / β + 1
  have hT : 0 ≤ T := by
    have := sub_nonneg.2 (h.le_top (subset_closure hx))
    positivity
  have hmono : MonotoneOn (fun u => P (Φ u x) - β * u) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (((continuous_iff_continuousAt.2 fun u => (hF.hasDerivAt_comp h.chart.smooth x u).continuousAt).sub
        (continuous_const.mul continuous_id)).continuousOn)
      (fun u _ => ((hF.hasDerivAt_comp h.chart.smooth x u).sub
        ((hasDerivAt_id u).const_mul β)).hasDerivWithinAt) fun u hu => ?_
    rw [interior_Icc] at hu
    have hm := hF.monotone_comp h.chart.smooth x hu.1.le
    simp only [hF.zero] at hm
    have := hmin (a := Φ u x) ⟨⟨subset_closure (hF.mem_lobe_of_nonneg h hx hu.1.le), hm⟩,
      hout u hu.1.le⟩
    simp only [mem_ofPred_eq] at this
    linarith
  have h1 := hmono (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) hT
  simp only [hF.zero, mul_zero, sub_zero] at h1
  have h2 := h.le_top (subset_closure (hF.mem_lobe_of_nonneg h hx hT))
  have h3 : β * T = P m - P x + β := by simp only [T]; field_simp
  linarith

/-- A flow of a lobe has a linearising coordinate. -/
theorem exists_isLobeCoordinate (h : IsSaddleLobe P Om Dl m r) :
    ∃ A z, IsLobeCoordinate Dl m r X Φ ρ A z := by
  classical
  set A : Set (ℝ × ℝ) := {y | ∃ T, Φ T y ∈ ball m ρ}
  have hAo : IsOpen A := by
    have : A = ⋃ T, (Φ T) ⁻¹' ball m ρ := by ext y; simp [A]
    rw [this]; exact isOpen_iUnion fun T => isOpen_ball.preimage (hF.continuous_apply T)
  -- along an orbit the value carried back does not depend on the time of arrival
  have hlate : ∀ y T T', T ≤ T' → Φ T y ∈ ball m ρ →
      Φ T' y ∈ ball m ρ ∧ exp T' • (Φ T' y - m) = exp T • (Φ T y - m) := by
    intro y T T' hTT hy
    have e : Φ T' y = m + exp (-(T' - T)) • (Φ T y - m) := by
      rw [← hF.top _ (ball_subset_closedBall hy) _ (sub_nonneg.2 hTT), ← hF.add, sub_add_cancel]
    refine ⟨?_, ?_⟩
    · rw [e, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_exp]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (by linarith))) ?_
      rwa [← dist_eq_norm]
    · rw [e, add_sub_cancel_left, smul_smul, ← exp_add]
      congr 2; ring
  have hsame : ∀ y T T', Φ T y ∈ ball m ρ → Φ T' y ∈ ball m ρ →
      exp T' • (Φ T' y - m) = exp T • (Φ T y - m) := fun y T T' hT hT' => by
    rcases le_total T T' with hle | hle
    · exact (hlate y T T' hle hT).2
    · exact ((hlate y T' T hle hT').2).symm
  set z₀ : ℝ × ℝ → ℝ × ℝ := fun y =>
    if hy : ∃ T, Φ T y ∈ ball m ρ then exp hy.choose • (Φ hy.choose y - m) else 0
  have hz₀ : ∀ y T, Φ T y ∈ ball m ρ → z₀ y = exp T • (Φ T y - m) := fun y T hT => by
    have hy : ∃ T, Φ T y ∈ ball m ρ := ⟨T, hT⟩
    simp only [z₀, dif_pos hy]
    exact hsame y T _ hT hy.choose_spec
  have hinv : ∀ y T t, Φ (T - t) (Φ t y) = Φ T y := fun y T t => by rw [← hF.add, sub_add_cancel]
  have hmA : ∀ y ∈ closedBall m ρ, ∃ T, Φ T y ∈ ball m ρ := fun y hy => ⟨1, by
    rw [hF.top y hy 1 zero_le_one, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_exp]
    rw [mem_closedBall, dist_eq_norm] at hy
    rcases (norm_nonneg (y - m)).eq_or_lt with e | e
    · rw [← e, mul_zero]; exact hF.pos
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_left e (exp_lt_one_iff.2 (by norm_num))) hy⟩
  have hDA : ∀ y ∈ closure Dl, y ≠ 0 → y ∈ A := fun y hy h0 => by
    obtain ⟨T, -, hT⟩ := hF.exists_mem_ball h (hF.mem_lobe_of_pos h hy h0 one_pos)
    exact ⟨T + 1, by rwa [hF.add]⟩
  set p : ℝ × ℝ := (-(r / 4), 0)
  have hr := h.chart.pos
  have hpD : p ∈ Dl := h.axis_mem (by linarith) (by linarith)
  have hz0 : ∀ y ∈ A, z₀ y = 0 ↔ y = m := by
    rintro y ⟨T, hT⟩
    rw [hz₀ y T hT, smul_eq_zero, or_iff_right (exp_pos T).ne', sub_eq_zero]
    have hmfix : ∀ t, 0 ≤ t → Φ t m = m := fun t ht => by
      simp [hF.top m (mem_closedBall_self hF.pos.le) t ht]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have e' : y = Φ (-T) m := by rw [← e, ← hF.add, neg_add_cancel, hF.zero]
      rcases le_total 0 (-T) with h1 | h1
      · rw [e', hmfix _ h1]
      · have := hmfix T (by linarith)
        have e'' := congrArg (Φ (-T)) this
        rw [← hF.add, neg_add_cancel, hF.zero] at e''
        rw [e', ← e'']
    · subst e
      rcases le_total 0 T with h1 | h1
      · exact hmfix T h1
      · have := hmfix (-T) (by linarith)
        conv_lhs => rw [← this, ← hF.add, add_neg_cancel, hF.zero]
  set v := z₀ p
  have hpA : p ∈ A := hDA p (subset_closure hpD) (h.ne_zero_of_mem hpD)
  have hpm : p ≠ m := fun e => by
    have := h.lt_norm_top
    rw [← e] at this
    simp [p, Prod.norm_def, abs_of_pos hr] at this
    rcases this with h1 | h1 <;> linarith
  have hv : v ≠ 0 := fun e => hpm ((hz0 p hpA).1 e)
  have hN : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_contra! hle
    have h1 : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    have h2 : v.2 ^ 2 = 0 := by nlinarith [sq_nonneg v.1, sq_nonneg v.2]
    exact hv (Prod.ext_iff.2 ⟨by simpa using h1, by simpa using h2⟩)
  set L₀ : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w => ((v.1 * w.1 + v.2 * w.2) / (v.1 ^ 2 + v.2 ^ 2),
        (v.1 * w.2 - v.2 * w.1) / (v.1 ^ 2 + v.2 ^ 2))
      map_add' := fun a b => by ext <;> simp <;> ring
      map_smul' := fun c a => by ext <;> simp <;> ring }
  have hL₀ : Function.Injective L₀ := (injective_iff_map_eq_zero L₀).2 fun w hw => by
    simp only [L₀, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, div_eq_zero_iff,
      or_iff_left hN.ne'] at hw
    refine Prod.ext ?_ ?_
    · have : (v.1 ^ 2 + v.2 ^ 2) * w.1 = 0 := by
        linear_combination v.1 * hw.1 - v.2 * hw.2
      exact (mul_eq_zero.1 this).resolve_left hN.ne'
    · have : (v.1 ^ 2 + v.2 ^ 2) * w.2 = 0 := by
        linear_combination v.2 * hw.1 + v.1 * hw.2
      exact (mul_eq_zero.1 this).resolve_left hN.ne'
  set L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := LinearMap.toContinuousLinearMap L₀
  have hLv : L v = (1, 0) := by
    show ((v.1 * v.1 + v.2 * v.2) / (v.1 ^ 2 + v.2 ^ 2),
      (v.1 * v.2 - v.2 * v.1) / (v.1 ^ 2 + v.2 ^ 2)) = ((1, 0) : ℝ × ℝ)
    rw [show v.1 * v.1 + v.2 * v.2 = v.1 ^ 2 + v.2 ^ 2 by ring, div_self hN.ne',
      show v.1 * v.2 - v.2 * v.1 = 0 by ring, zero_div]
  have hderiv : ∀ y ∈ A, ∀ T, Φ T y ∈ ball m ρ → HasFDerivAt (fun u => L (z₀ u))
      (L.comp (exp T • fderiv ℝ (Φ T) y)) y := fun y _ T hT => by
    have hd : HasFDerivAt (fun u => exp T • (Φ T u - m)) (exp T • fderiv ℝ (Φ T) y) y :=
      ((((hF.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y).hasFDerivAt
        ).sub_const m).const_smul (exp T)
    refine L.hasFDerivAt.comp y (hd.congr_of_eventuallyEq ?_)
    filter_upwards [(isOpen_ball.preimage (hF.continuous_apply T)).mem_nhds hT] with u hu
    exact hz₀ u T hu
  refine ⟨A, fun y => L (z₀ y), hAo, fun y hy => hDA y hy.1 hy.2, fun y hy => ?_,
    fun y hy t => ?_, fun a ha b hb e => ?_, fun y hy => ?_, fun y hy => ?_, fun y hy => ?_,
    hmA, hLv⟩
  · obtain ⟨T, hT⟩ := hy
    refine (L.contDiff.comp ((((hF.smooth.comp (contDiff_const (c := T) |>.prodMk contDiff_id)).sub
      (contDiff_const (c := m))).const_smul (exp T)))).contDiffAt.congr_of_eventuallyEq ?_ |>.contDiffWithinAt
    filter_upwards [(isOpen_ball.preimage (hF.continuous_apply T)).mem_nhds hT] with u hu
    simp [hz₀ u T hu]
  · obtain ⟨T, hT⟩ := hy
    have hT' : Φ (T - t) (Φ t y) ∈ ball m ρ := by rwa [hinv]
    refine ⟨⟨T - t, hT'⟩, ?_⟩
    rw [hz₀ _ _ hT', hinv, hz₀ y T hT, ← map_smul, smul_smul, ← exp_add, neg_add_eq_sub]
  · obtain ⟨Ta, hTa⟩ := ha
    obtain ⟨Tb, hTb⟩ := hb
    set T := max Ta Tb
    have ha' := hlate a Ta T (le_max_left _ _) hTa
    have hb' := hlate b Tb T (le_max_right _ _) hTb
    have e' : z₀ a = z₀ b := hL₀ e
    rw [hz₀ a T ha'.1, hz₀ b T hb'.1] at e'
    have e'' : Φ T a = Φ T b := sub_left_injective (smul_right_injective _ (exp_pos T).ne' e')
    have := congrArg (Φ (-T)) e''
    rwa [← hF.add, ← hF.add, neg_add_cancel, hF.zero, hF.zero] at this
  · rw [← hz0 y hy]
    exact map_eq_zero_iff L hL₀
  · obtain ⟨T, hT⟩ := hy
    rw [(hderiv y ⟨T, hT⟩ T hT).fderiv]
    have hd : DifferentiableAt ℝ (Φ T) y :=
      (hF.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) y
    have hd' : DifferentiableAt ℝ (Φ (-T)) (Φ T y) :=
      (hF.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    have hid : Φ (-T) ∘ Φ T = id := funext fun u => by
      simp [← hF.add, hF.zero]
    have hcomp := hd'.hasFDerivAt.comp y hd.hasFDerivAt
    rw [hid] at hcomp
    have := hcomp.unique (hasFDerivAt_id y)
    intro a b e
    have e' : fderiv ℝ (Φ T) y a = fderiv ℝ (Φ T) y b :=
      smul_right_injective _ (exp_pos T).ne' (hL₀ e)
    have := congrArg (fderiv ℝ (Φ (-T)) (Φ T y)) e'
    simpa [← ContinuousLinearMap.comp_apply, hcomp.unique (hasFDerivAt_id y)] using this
  · obtain ⟨T, hT⟩ := hy
    have h1 := (hderiv y ⟨T, hT⟩ T hT)
    rw [h1.fderiv]
    have h2 : HasDerivAt (fun t => L (z₀ (Φ t y)))
        ((L.comp (exp T • fderiv ℝ (Φ T) y)) (X y)) 0 := by
      have := h1.comp_hasDerivAt_of_eq (0 : ℝ) (hF.deriv y 0) (hF.zero y).symm
      rw [hF.zero] at this
      exact this
    have h3 : HasDerivAt (fun t => L (z₀ (Φ t y))) (-(L (z₀ y))) 0 := by
      have e : (fun t => L (z₀ (Φ t y))) = fun t => exp (-t) • L (z₀ y) := funext fun t => by
        have hT' : Φ (T - t) (Φ t y) ∈ ball m ρ := by rwa [hinv]
        rw [hz₀ _ _ hT', hinv, hz₀ y T hT, ← map_smul, smul_smul, ← exp_add, neg_add_eq_sub]
      rw [e]
      exact (((hasDerivAt_neg (0 : ℝ)).exp).smul_const (L (z₀ y))).congr_deriv (by simp)
    exact h2.unique h3

end IsLobeFlow

end Canon.BridgeSphere
