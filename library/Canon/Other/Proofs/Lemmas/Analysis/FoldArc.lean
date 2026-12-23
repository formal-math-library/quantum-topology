import Canon.Other.Proofs.Lemmas.Analysis.CuspUnfolding
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.UnitInterval

/-!
# Levels at a degenerate critical point with a cubic term

A function of two variables with a critical point whose Hessian has rank one and whose third
derivative along the kernel is not zero has, near it, no other critical point, and each of its
levels near the critical one meets a small disc about the point in one arc, crossing the circle
transversally. At the critical level the arc is a semicubical cusp.

## Main results

* `Canon.exists_fold_arc`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- The derivative of a smooth function of a real variable is smooth. -/
private lemma contDiffAt_deriv' {g : ℝ → ℝ} {t : ℝ} {m n : WithTop ℕ∞} (hg : ContDiffAt ℝ n g t)
    (h : m + 1 ≤ n) : ContDiffAt ℝ m (deriv g) t :=
  (hg.fderiv_right h).clm_apply contDiffAt_const

/-- A smooth function with vanishing value and derivative at zero lies near zero between two
parabolas on either side of its second derivative. -/
private lemma eventually_parabola {g : ℝ → ℝ} {lo hi : ℝ} (hg : ContDiffAt ℝ ∞ g 0) (h₀ : g 0 = 0)
    (h₁ : deriv g 0 = 0) (hlo : lo < deriv (deriv g) 0) (hhi : deriv (deriv g) 0 < hi) :
    ∀ᶠ s in 𝓝 0, lo / 2 * s ^ 2 ≤ g s ∧ g s ≤ hi / 2 * s ^ 2 := by
  have hg' : ContDiffAt ℝ ∞ (deriv g) 0 := contDiffAt_deriv' (m := ∞) hg le_rfl
  have hc : ContinuousAt (deriv (deriv g)) 0 := (contDiffAt_deriv' (m := ∞) hg' le_rfl).continuousAt
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((hg.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).and
      ((hc.eventually (lt_mem_nhds hlo)).and (hc.eventually (gt_mem_nhds hhi))))
  simp only [Real.closedBall_eq_Icc, zero_sub, zero_add] at hball
  filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hη) hη] with s hs
  have hd : ∀ t ∈ Icc (-η) η, HasDerivAt g (deriv g t) t ∧
      HasDerivAt (deriv g) (deriv (deriv g) t) t := fun t ht =>
    ⟨((hball ht).1.differentiableAt (by simp)).hasDerivAt,
      ((contDiffAt_deriv' (m := 1) (hball ht).1 le_rfl).differentiableAt (by simp)).hasDerivAt⟩
  have hz : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  constructor
  · have := le_of_le_secondDeriv hz (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2)
      (fun t ht => (hball ht).2.1.le) hs
    simpa [h₀, h₁] using this
  · have := le_of_le_secondDeriv hz (fun t ht => (hd t ht).1.neg) (fun t ht => (hd t ht).2.neg)
      (κ := -hi) (fun t ht => neg_le_neg (hball ht).2.2.le) hs
    simp only [Pi.neg_apply, h₀, h₁, neg_zero, zero_mul, zero_add, sub_zero] at this
    linarith

/-- A line of the plane parallel to the first axis. -/
private lemma hasDerivAt_row (u v : ℝ) : HasDerivAt (fun t : ℝ => (t, v)) ((1 : ℝ), (0 : ℝ)) u :=
  (hasDerivAt_id u).prodMk (hasDerivAt_const u v)

/-- The second axis. -/
private lemma hasDerivAt_column (u v : ℝ) :
    HasDerivAt (fun t : ℝ => (u, t)) ((0 : ℝ), (1 : ℝ)) v :=
  (hasDerivAt_const v u).prodMk (hasDerivAt_id v)

/-- Bounds on the derivatives over a square with half side `η` about zero. -/
private structure Bounds (k : ℝ × ℝ → ℝ) (η a b Λ : ℝ) : Prop where
  side_pos : 0 < η
  a_pos : 0 < a
  b_pos : 0 < b
  slope_pos : 0 < Λ
  smooth : ∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η, ContDiffAt ℝ 2 k w
  second : ∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η,
    fderiv ℝ (fderiv ℝ k) w (1, 0) (1, 0) ∈ Icc (a / 2) (2 * a) ∧
      |fderiv ℝ (fderiv ℝ k) w (1, 0) (0, 1)| ≤ b / (16 * (Λ + 1))
  along : ∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η, |fderiv ℝ k w (0, 1)| ≤ a / 8 * ‖w‖
  axis : ∀ v ∈ Icc (-η) η, |fderiv ℝ k (0, v) (1, 0)| ≤ a * Λ / 4 * v ^ 2 ∧
    b / 4 * v ^ 2 ≤ fderiv ℝ k (0, v) (0, 1) ∧ fderiv ℝ k (0, v) (0, 1) ≤ b * v ^ 2
  small : ∀ v ∈ Icc (-η) η, Λ * |v| ≤ 1 / 4 ∧ 9 / 4 * a * Λ * (2 * Λ) * |v| ≤ b / 32 ∧
    4 / a * (b * |v| + a * Λ ^ 2 * |v| ^ 2) ≤ 1 / 16 ∧ Λ ^ 2 * |v| ≤ b / (16 * a)

/-- Small squares have such bounds. -/
private lemma exists_bounds {k : ℝ × ℝ → ℝ} (hk : ContDiffAt ℝ ∞ k 0)
    (h₁ : fderiv ℝ k 0 = 0) (huu : 0 < fderiv ℝ (fderiv ℝ k) 0 (1, 0) (1, 0))
    (huv : fderiv ℝ (fderiv ℝ k) 0 (1, 0) (0, 1) = 0)
    (hvv : fderiv ℝ (fderiv ℝ k) 0 (0, 1) (0, 1) = 0)
    (hvvv : 0 < iteratedDeriv 3 (fun s : ℝ => k (0, s)) 0) :
    ∃ η a b Λ : ℝ, Bounds k η a b Λ := by
  set H := fderiv ℝ (fderiv ℝ k) 0
  set a := H (1, 0) (1, 0)
  have hvu : H (0, 1) (1, 0) = 0 :=
    ((hk.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp) _ _).trans huv
  -- the two partial derivatives along the second axis
  have hDk : ContDiffAt ℝ ∞ (fderiv ℝ k) 0 := hk.fderiv_right le_rfl
  set A : ℝ → ℝ := fun s => fderiv ℝ k (0, s) (1, 0)
  set B : ℝ → ℝ := fun s => fderiv ℝ k (0, s) (0, 1)
  have hAB : ∀ e : ℝ × ℝ, ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ k (0, s) e) 0 ∧
      deriv (fun s : ℝ => fderiv ℝ k (0, s) e) 0 = H (0, 1) e := fun e =>
    ⟨((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp (0, 0) hDk).comp (0 : ℝ)
        (contDiffAt_const.prodMk contDiffAt_id),
      ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (((hDk.differentiableAt (by simp)).hasFDerivAt : HasFDerivAt _ _ ((0 : ℝ), (0 : ℝ)))
          |>.comp_hasDerivAt (0 : ℝ) (hasDerivAt_column 0 0))).deriv⟩
  have hA₀ : A 0 = 0 ∧ B 0 = 0 := by
    simp only [A, B, show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, h₁, zero_apply, and_self]
  set b := deriv (deriv B) 0
  have hb : 0 < b := by
    have hline : deriv (fun s : ℝ => k (0, s)) =ᶠ[𝓝 0] B := by
      filter_upwards [((Continuous.prodMk_right (0 : ℝ)).tendsto' (0 : ℝ) 0 rfl).eventually
        ((hk.of_le (m := 1) (by simp)).eventually (by simp))] with s hs
      exact ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_column 0 s)).deriv
    have e : iteratedDeriv 3 (fun s : ℝ => k (0, s)) 0 =
        deriv (deriv (deriv fun s : ℝ => k (0, s))) 0 := by
      simp [iteratedDeriv_succ]
    rw [e, hline.deriv.deriv_eq] at hvvv
    exact hvvv
  set C := |deriv (deriv A) 0| + 1
  have hC : 0 < C := by positivity
  set Λ := 2 * C / a
  have hΛ : 0 < Λ := by positivity
  set ε := b / (16 * (Λ + 1))
  have hε : 0 < ε := by positivity
  -- the square
  have hc₁ : ContinuousAt (fderiv ℝ (fderiv ℝ k)) 0 :=
    (hDk.fderiv_right (m := ∞) le_rfl).continuousAt
  have hcH : ∀ e e' : ℝ × ℝ,
      ContinuousAt (fun w => fderiv ℝ (fderiv ℝ k) w e e') 0 := fun e e' =>
    (hc₁.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hkv : ∀ᶠ w in 𝓝 0, |fderiv ℝ k w (0, 1)| ≤ a / 8 * ‖w‖ := by
    have hd : HasFDerivAt (fun w => fderiv ℝ k w (0, 1)) (0 : ℝ × ℝ →L[ℝ] ℝ) 0 := by
      refine ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp 0
        (hDk.differentiableAt (by simp)).hasFDerivAt).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun w => ?_
      have : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, zero_apply]
      rw [this, map_add, map_smul, map_smul]
      simp [add_apply, smul_apply, H, huv, hvv]
    simpa [h₁] using hd.isLittleO.def (by positivity : (0 : ℝ) < a / 8)
  have haxis := (Continuous.tendsto' continuous_snd (0 : ℝ × ℝ) (0 : ℝ) rfl).eventually
    ((eventually_parabola (hAB (1, 0)).1 hA₀.1 ((hAB (1, 0)).2.trans hvu) (lo := -C) (hi := C)
      (by linarith [neg_abs_le (deriv (deriv A) 0)]) (by linarith [le_abs_self (deriv (deriv A) 0)])
      ).and (eventually_parabola (hAB (0, 1)).1 hA₀.2 ((hAB (0, 1)).2.trans hvv) (lo := b / 2)
        (hi := 2 * b) (by linarith) (by linarith)))
  have hsmall : ∀ {f : ℝ → ℝ} {d : ℝ}, Continuous f → f 0 = 0 → 0 < d →
      ∀ᶠ w : ℝ × ℝ in 𝓝 0, f |w.2| < d := fun hf h hd =>
    ((hf.comp continuous_snd.abs).tendsto' _ _ (by simp [h])).eventually (gt_mem_nhds hd)
  have hHuu : ∀ᶠ w in 𝓝 0, a / 2 < fderiv ℝ (fderiv ℝ k) w (1, 0) (1, 0) ∧
      fderiv ℝ (fderiv ℝ k) w (1, 0) (1, 0) < 2 * a :=
    (hcH (1, 0) (1, 0)).eventually (Ioo_mem_nhds (half_lt_self huu) (by linarith : a < 2 * a))
  have hHuv : ∀ᶠ w in 𝓝 0, |fderiv ℝ (fderiv ℝ k) w (1, 0) (0, 1)| < ε :=
    (hcH (1, 0) (0, 1)).abs.eventually (gt_mem_nhds (by simpa [H, huv] using hε))
  obtain ⟨η, hη, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    (((hk.of_le (m := 2) (WithTop.coe_le_coe.2 le_top)).eventually (by simp)).and
      ((hHuu.and hHuv).and
      ((hkv.and haxis).and
        (((hsmall (f := fun s => Λ * s) (by fun_prop) (by simp) (by norm_num : (0 : ℝ) < 1 / 4)).and
          (hsmall (f := fun s => (C / 2 + 2 * a * Λ) * (2 * Λ) * s) (by fun_prop) (by simp)
            (by positivity : 0 < b / 32))).and
          ((hsmall (f := fun s => 4 / a * (b * s + a * Λ ^ 2 * s ^ 2)) (by fun_prop) (by simp)
            (by norm_num : (0 : ℝ) < 1 / 16)).and
            (hsmall (f := fun s => Λ ^ 2 * s) (by fun_prop) (by simp)
              (by positivity : 0 < b / (16 * a))))))))
  have hQ : Icc (-η) η ×ˢ Icc (-η) η = Metric.closedBall (0 : ℝ × ℝ) η := by
    rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, ← closedBall_prod_same]
    simp [Real.closedBall_eq_Icc]
  replace hball := fun w (hw : w ∈ Icc (-η) η ×ˢ Icc (-η) η) => hball (hQ ▸ hw)
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith, hη.le⟩
  have hCa : C / 2 = a * Λ / 4 := by simp only [Λ]; field_simp; ring
  refine ⟨η, a, b, Λ, hη, huu, hb, hΛ, fun w hw => (hball w hw).1,
    fun w hw => ⟨Ioo_subset_Icc_self (hball w hw).2.1.1, (hball w hw).2.1.2.le⟩,
    fun w hw => (hball w hw).2.2.1.1, fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (hball (0, v) ⟨hI₀, hv⟩).2.2.1.2
    rw [← hCa]
    exact ⟨abs_le.2 ⟨by linarith, h₂⟩, by linarith, by linarith⟩
  · obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := (hball (0, v) ⟨hI₀, hv⟩).2.2.2
    rw [show 9 / 4 * a * Λ = C / 2 + 2 * a * Λ by rw [hCa]; ring]
    exact ⟨h₁.le, h₂.le, h₃.le, h₄.le⟩

section Square

variable {k : ℝ × ℝ → ℝ} {η a b Λ : ℝ}

/-- Along a row the partial derivatives are derivatives. -/
private lemma Bounds.hasDerivAt_row (h : Bounds k η a b Λ) {u v : ℝ} (hu : u ∈ Icc (-η) η)
    (hv : v ∈ Icc (-η) η) :
    HasDerivAt (fun t => k (t, v)) (fderiv ℝ k (u, v) (1, 0)) u ∧
      HasDerivAt (fun t => fderiv ℝ k (t, v) (1, 0))
        (fderiv ℝ (fderiv ℝ k) (u, v) (1, 0) (1, 0)) u ∧
      HasDerivAt (fun t => fderiv ℝ k (t, v) (0, 1))
        (fderiv ℝ (fderiv ℝ k) (u, v) (1, 0) (0, 1)) u := by
  have h2 := h.smooth _ (Set.mk_mem_prod hu hv)
  have hd := ((h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)).hasFDerivAt
    |>.comp_hasDerivAt u (Canon.hasDerivAt_row u v)
  exact ⟨(h2.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u (Canon.hasDerivAt_row u v),
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt u hd,
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt u hd⟩

/-- The growth of the partial derivatives along a row. -/
private lemma Bounds.row_growth (h : Bounds k η a b Λ) {v u u' : ℝ} (hv : v ∈ Icc (-η) η)
    (hu : u ∈ Icc (-η) η) (hu' : u' ∈ Icc (-η) η) (hle : u ≤ u') :
    a / 2 * (u' - u) ≤ fderiv ℝ k (u', v) (1, 0) - fderiv ℝ k (u, v) (1, 0) ∧
      fderiv ℝ k (u', v) (1, 0) - fderiv ℝ k (u, v) (1, 0) ≤ 2 * a * (u' - u) ∧
      |fderiv ℝ k (u', v) (0, 1) - fderiv ℝ k (u, v) (0, 1)| ≤ b / (16 * (Λ + 1)) * (u' - u) := by
  have hd := fun t (ht : t ∈ Icc (-η) η) => h.hasDerivAt_row ht hv
  have hH := fun t (ht : t ∈ interior (Icc (-η) η)) =>
    (h.second _ (Set.mk_mem_prod (interior_subset ht) hv))
  refine ⟨(convex_Icc (-η) η).mul_sub_le_image_sub_of_le_deriv
      (fun t ht => (hd t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).2.1.deriv]; exact (hH t ht).1.1) u hu u' hu' hle,
    (convex_Icc (-η) η).image_sub_le_mul_sub_of_deriv_le
      (fun t ht => (hd t ht).2.1.continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).2.1.differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd t (interior_subset ht)).2.1.deriv]; exact (hH t ht).1.2) u hu u' hu' hle,
    ?_⟩
  have := (convex_Icc (-η) η).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t => fderiv ℝ k (t, v) (0, 1)) (C := b / (16 * (Λ + 1)))
    (fun t ht => (hd t ht).2.2.hasDerivWithinAt)
    (fun t ht => by
      have := (h.second _ (Set.mk_mem_prod ht hv)).2
      rwa [Real.norm_eq_abs]) hu hu'
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hle)] at this

/-- On the lower half of the second axis the function is between two cubics. -/
private lemma Bounds.axis_cubic (h : Bounds k η a b Λ) (h₀ : k 0 = 0) {v : ℝ}
    (hv : v ∈ Icc (-η) η) (hv0 : v ≤ 0) :
    k (0, v) ≤ b / 12 * v ^ 3 ∧ b / 3 * v ^ 3 ≤ k (0, v) := by
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hd : ∀ t ∈ Icc v 0, HasDerivAt (fun t => k (0, t)) (fderiv ℝ k (0, t) (0, 1)) t :=
    fun t ht => ((h.smooth _ (Set.mk_mem_prod hI₀
      ⟨hv.1.trans ht.1, ht.2.trans h.side_pos.le⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_column 0 t)
  have hp := fun t (ht : t ∈ Icc v 0) => h.axis t ⟨hv.1.trans ht.1, ht.2.trans h.side_pos.le⟩
  have hcube : ∀ q t : ℝ, HasDerivAt (fun t => q * t ^ 3) (q * (3 * t ^ 2)) t := fun q t =>
    ((hasDerivAt_pow 3 t).const_mul q).congr_deriv (by ring)
  constructor
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc v 0)
      (fun t ht => ((hd t ht).sub (hcube (b / 12) t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hd t (interior_subset ht)).sub (hcube (b / 12) t)).hasDerivWithinAt)
      (fun t ht => by linarith [(hp t (interior_subset ht)).2.1])
      (left_mem_Icc.2 hv0) (right_mem_Icc.2 hv0) hv0
    simpa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, h₀] using hmono
  · have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc v 0)
      (fun t ht => ((hcube (b / 3) t).sub (hd t ht)).continuousAt.continuousWithinAt)
      (fun t ht => ((hcube (b / 3) t).sub (hd t (interior_subset ht))).hasDerivWithinAt)
      (fun t ht => by linarith [(hp t (interior_subset ht)).2.2])
      (left_mem_Icc.2 hv0) (right_mem_Icc.2 hv0) hv0
    simpa [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, h₀] using hmono

/-- The strip about the second axis lies in the square. -/
private lemma Bounds.strip (h : Bounds k η a b Λ) {v u : ℝ} (hv : v ∈ Icc (-η) η)
    (hu : |u| ≤ Λ * v ^ 2) : u ∈ Icc (-η) η ∧ |u| ≤ |v| / 4 := by
  have h4 : |u| ≤ |v| / 4 := hu.trans (by
    rw [← sq_abs v]
    nlinarith [(h.small v hv).1, abs_nonneg v])
  exact ⟨abs_le.1 (h4.trans (by linarith [abs_le.2 hv, abs_nonneg v])), h4⟩

/-- The points of least value of the rows. -/
private lemma Bounds.exists_least (h : Bounds k η a b Λ) :
    ∃ c : ℝ → ℝ, ContinuousOn c (Icc (-η) η) ∧ (∀ v ∈ Icc (-η) η, |c v| ≤ Λ * v ^ 2) ∧
      ∀ v ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η,
        a / 2 * (u - c v) ^ 2 ≤ (u - c v) * fderiv ℝ k (u, v) (1, 0) ∧
        a / 4 * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
        k (u, v) - k (c v, v) ≤ a * (u - c v) ^ 2 := by
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hmem : ∀ {u v : ℝ}, u ∈ Icc (-η) η → v ∈ Icc (-η) η →
      (u, v) ∈ Icc (-η) η ×ˢ Icc (-η) η := fun hu hv => ⟨hu, hv⟩
  have hIΛ := fun {v u : ℝ} (hv : v ∈ Icc (-η) η) (hu : |u| ≤ Λ * v ^ 2) => (h.strip hv hu).1
  have huu := h.a_pos
  have hΛ := h.slope_pos
  have hex : ∀ v ∈ Icc (-η) η, ∃ u, |u| ≤ Λ * v ^ 2 ∧ fderiv ℝ k (u, v) (1, 0) = 0 := by
    intro v hv
    set R := Λ * v ^ 2
    have hR : 0 ≤ R := by positivity
    have hRI : R ∈ Icc (-η) η := hIΛ hv (abs_of_nonneg hR).le
    have hRI' : -R ∈ Icc (-η) η := hIΛ hv (by rw [abs_neg, abs_of_nonneg hR])
    have hp := abs_le.1 (h.axis _ hv).1
    have hR₁ := (h.row_growth hv hI₀ hRI hR).1
    have hR₂ := (h.row_growth hv hRI' hI₀ (by linarith)).1
    have hkey : 0 ≤ a * R := mul_nonneg h.a_pos.le hR
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
      (f := fun t => fderiv ℝ k (t, v) (1, 0))
      (fun t ht => (h.hasDerivAt_row ⟨hRI'.1.trans ht.1, ht.2.trans hRI.2⟩ hv).2.1.continuousAt
        |>.continuousWithinAt)
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by nlinarith [hp.2], by nlinarith [hp.1]⟩)
    exact ⟨u, abs_le.2 hu, hu0⟩
  choose! c hc hc0 using hex
  have hcI := fun {v : ℝ} (hv : v ∈ Icc (-η) η) => hIΛ hv (hc v hv)
  have hside : ∀ {v u : ℝ}, v ∈ Icc (-η) η → u ∈ Icc (-η) η →
      a / 2 * (u - c v) ^ 2 ≤ (u - c v) * fderiv ℝ k (u, v) (1, 0) := by
    intro v u hv hu
    rcases le_total (c v) u with hle | hle
    · have := (h.row_growth hv (hcI hv) hu hle).1
      rw [hc0 v hv, sub_zero] at this
      nlinarith [sub_nonneg.2 hle]
    · have := (h.row_growth hv hu (hcI hv) hle).1
      rw [hc0 v hv, zero_sub] at this
      nlinarith [sub_nonneg.2 hle]
  have hccont : ContinuousOn c (Icc (-η) η) := by
    intro v₀ hv₀
    have hA : Tendsto (fun v => fderiv ℝ k (c v₀, v) (1, 0)) (𝓝[Icc (-η) η] v₀) (𝓝 0) := by
      have hD := ((h.smooth _ (hmem (hcI hv₀) hv₀)).fderiv_right (m := 1) le_rfl).continuousAt
      have := ((hD.clm_apply (continuousAt_const (y := ((1 : ℝ), (0 : ℝ))))).comp
        (f := fun v => (c v₀, v)) (by fun_prop)).continuousWithinAt (s := Icc (-η) η) |>.tendsto
      simpa [hc0 v₀ hv₀, Function.comp_def] using this
    have hb' : ∀ᶠ v in 𝓝[Icc (-η) η] v₀,
        ‖c v - c v₀‖ ≤ 2 / a * |fderiv ℝ k (c v₀, v) (1, 0)| := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      have := hside hv (hcI hv₀)
      rw [Real.norm_eq_abs, abs_sub_comm, div_mul_eq_mul_div, le_div_iff₀ huu]
      rcases eq_or_ne (c v₀ - c v) 0 with he | he
      · simp [he]
      · refine le_of_mul_le_mul_left ?_ (abs_pos.2 he)
        calc |c v₀ - c v| * (|c v₀ - c v| * a) = 2 * (a / 2 * (c v₀ - c v) ^ 2) := by
              rw [← mul_assoc, ← sq, sq_abs]; ring
          _ ≤ 2 * ((c v₀ - c v) * fderiv ℝ k (c v₀, v) (1, 0)) := by linarith
          _ ≤ 2 * (|c v₀ - c v| * |fderiv ℝ k (c v₀, v) (1, 0)|) := by
              rw [← abs_mul]; linarith [le_abs_self ((c v₀ - c v) * fderiv ℝ k (c v₀, v) (1, 0))]
          _ = _ := by ring
    exact tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) hb' (by simpa using (hA.abs.const_mul (2 / a)))
  have hquad : ∀ {v u : ℝ}, v ∈ Icc (-η) η → u ∈ Icc (-η) η →
      a / 4 * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
      k (u, v) - k (c v, v) ≤ a * (u - c v) ^ 2 := by
    intro v u hv hu
    have hH := fun t (ht : t ∈ Icc (-η) η) => (h.second _ (Set.mk_mem_prod ht hv)).1
    have h₁ := le_of_le_secondDeriv (hcI hv) (fun t ht => (h.hasDerivAt_row ht hv).1)
      (fun t ht => (h.hasDerivAt_row ht hv).2.1) (fun t ht => (hH t ht).1) hu
    have h₂ := le_of_le_secondDeriv (hcI hv) (κ := -(2 * a))
      (fun t ht => (h.hasDerivAt_row ht hv).1.neg)
      (fun t ht => (h.hasDerivAt_row ht hv).2.1.neg) (fun t ht => neg_le_neg (hH t ht).2) hu
    simp only [Pi.neg_apply, hc0 v hv, neg_zero, zero_mul, add_zero] at h₁ h₂
    exact ⟨by linarith, by linarith⟩
  exact ⟨c, hccont, hc, fun v hv u hu => ⟨hside hv hu, hquad hv hu⟩⟩

/-- Along the parabolas about the second axis the function grows. -/
private lemma Bounds.growth (h : Bounds k η a b Λ) {u s d : ℝ} (hs : s ∈ Icc (-η) η)
    (hu : |u| ≤ Λ * s ^ 2) (hs0 : s ≠ 0) (hd : |d| ≤ 2 * Λ * |s|) :
    0 < fderiv ℝ k (u, s) (1, 0) * d + fderiv ℝ k (u, s) (0, 1) := by
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hΛ := h.slope_pos
  have huu := h.a_pos
  have huI := (h.strip hs hu).1
  obtain ⟨hp₁, hp₂, -⟩ := h.axis _ hs
  have hlip : |fderiv ℝ k (u, s) (1, 0) - fderiv ℝ k (0, s) (1, 0)| ≤ 2 * a * |u| ∧
      |fderiv ℝ k (u, s) (0, 1) - fderiv ℝ k (0, s) (0, 1)| ≤ b / (16 * (Λ + 1)) * |u| := by
    rcases le_total 0 u with hle | hle
    · obtain ⟨l₁, l₂, l₃⟩ := h.row_growth hs hI₀ huI hle
      rw [sub_zero] at l₁ l₂ l₃
      rw [abs_of_nonneg hle]
      exact ⟨abs_le.2 ⟨by nlinarith, l₂⟩, l₃⟩
    · obtain ⟨l₁, l₂, l₃⟩ := h.row_growth hs huI hI₀ hle
      rw [zero_sub] at l₁ l₂ l₃
      rw [abs_of_nonpos hle, abs_sub_comm, abs_sub_comm (fderiv ℝ k (u, s) (0, 1))]
      exact ⟨abs_le.2 ⟨by nlinarith, l₂⟩, l₃⟩
  have hku' : |fderiv ℝ k (u, s) (1, 0)| ≤ (9 / 4 * a * Λ) * s ^ 2 := by
    have := abs_sub_abs_le_abs_sub (fderiv ℝ k (u, s) (1, 0)) (fderiv ℝ k (0, s) (1, 0))
    nlinarith [hlip.1]
  have hsq : 0 < s ^ 2 := pow_two_pos_of_ne_zero hs0
  have hεΛ : b / (16 * (Λ + 1)) * Λ ≤ b / 16 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [h.b_pos]
  have hprod : |fderiv ℝ k (u, s) (1, 0) * d| ≤ b / 32 * s ^ 2 := by
    rw [abs_mul]
    calc |fderiv ℝ k (u, s) (1, 0)| * |d| ≤ (9 / 4 * a * Λ) * s ^ 2 * (2 * Λ * |s|) := by
          gcongr
      _ = (9 / 4 * a * Λ) * (2 * Λ) * |s| * s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h.small s hs).2.1 hsq.le
  nlinarith [abs_le.1 hprod, abs_le.1 hlip.2, mul_le_mul_of_nonneg_left hu
      (div_nonneg h.b_pos.le (by linarith : (0 : ℝ) ≤ 16 * (Λ + 1))),
    mul_le_mul_of_nonneg_right hεΛ hsq.le, mul_pos h.b_pos hsq]

/-- The least values of the rows increase. -/
private lemma Bounds.strictMonoOn_least (h : Bounds k η a b Λ) {c : ℝ → ℝ}
    (hc : ∀ v ∈ Icc (-η) η, |c v| ≤ Λ * v ^ 2)
    (hc' : ∀ v ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η,
      a / 2 * (u - c v) ^ 2 ≤ (u - c v) * fderiv ℝ k (u, v) (1, 0) ∧
      a / 4 * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
      k (u, v) - k (c v, v) ≤ a * (u - c v) ^ 2) :
    StrictMonoOn (fun v => k (c v, v)) (Icc (-η) η) := by
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hΛ := h.slope_pos
  have huu := h.a_pos
  have hmono : ∀ {v v' : ℝ}, v ∈ Icc (-η) η → v' ∈ Icc (-η) η → v < v' → (v' ≤ 0 ∨ 0 ≤ v) →
      k (c v, v) < k (c v', v') := by
    intro v v' hv hv' hlt hsgn
    set l := c v' / v' ^ 2
    have hl : |l| ≤ Λ := by
      rw [abs_div, abs_of_nonneg (sq_nonneg v')]
      exact div_le_of_le_mul₀ (sq_nonneg _) hΛ.le (hc v' hv')
    have hlc : l * v' ^ 2 = c v' := by
      rcases eq_or_ne v' 0 with h' | h'
      · have := hc v' hv'
        subst h'
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this ⊢
        exact (abs_nonpos_iff.1 this).symm
      · exact div_mul_cancel₀ _ (pow_ne_zero 2 h')
    have hu : ∀ s : ℝ, |l * s ^ 2| ≤ Λ * s ^ 2 := fun s => by
      rw [abs_mul, abs_of_nonneg (sq_nonneg s)]; gcongr
    have hI : ∀ s ∈ Icc v v', s ∈ Icc (-η) η := fun s hs =>
      ⟨hv.1.trans hs.1, hs.2.trans hv'.2⟩
    have hd : ∀ s ∈ Icc v v', HasDerivAt (fun t => k (l * t ^ 2, t))
        (fderiv ℝ k (l * s ^ 2, s) (1, 0) * (l * (2 * s)) +
          fderiv ℝ k (l * s ^ 2, s) (0, 1)) s := by
      intro s hs
      have h2 := h.smooth _ (Set.mk_mem_prod (h.strip (hI s hs) (hu s)).1 (hI s hs))
      have hline : HasDerivAt (fun t : ℝ => (l * t ^ 2, t)) (l * (2 * s), (1 : ℝ)) s :=
        (((hasDerivAt_pow 2 s).const_mul l).congr_deriv (by ring)).prodMk (hasDerivAt_id s)
      have hF := (h2.differentiableAt (by simp)).hasFDerivAt
      refine (HasFDerivAt.comp_hasDerivAt (f := fun t => (l * t ^ 2, t)) s hF hline).congr_deriv ?_
      rw [show ((l * (2 * s), (1 : ℝ)) : ℝ × ℝ) = (l * (2 * s)) • ((1 : ℝ), (0 : ℝ)) + (0, 1) by
        simp, map_add, map_smul, smul_eq_mul]
      ring
    have hstrict := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc v v')
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt) (fun s hs => by
        rw [interior_Icc] at hs
        refine h.growth (hI s (Ioo_subset_Icc_self hs)) (hu s) ?_ ?_
        · rcases hsgn with h' | h' <;> [exact (hs.2.trans_le h').ne; exact (h'.trans_lt hs.1).ne']
        · rw [abs_mul, abs_mul, abs_two]; nlinarith [abs_nonneg s])
      (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt
    simp only [hlc] at hstrict
    nlinarith [(hc' v hv _ (h.strip hv (hu v)).1).2.1, sq_nonneg (l * v ^ 2 - c v)]
  have hm : StrictMonoOn (fun v => k (c v, v)) (Icc (-η) η) := by
    intro v hv v' hv' hlt
    rcases le_or_gt v' 0 with h₂ | h₂
    · exact hmono hv hv' hlt (.inl h₂)
    rcases le_or_gt 0 v with h' | h'
    · exact hmono hv hv' hlt (.inr h')
    · exact (hmono hv hI₀ h' (.inl le_rfl)).trans (hmono hI₀ hv' h₂ (.inr le_rfl))
  exact hm

/-- Across the second axis a zero is as far as the cubic term allows. -/
private lemma zero_scale {a b Λ v x y : ℝ} (ha : 0 < a) (hb : 0 < b) (hv : v < 0)
    (hy : y ^ 2 ≤ Λ ^ 2 * v ^ 4) (hup : a / 4 * x ^ 2 ≤ -(b / 3 * v ^ 3) + a * y ^ 2)
    (hlow : -(b / 12 * v ^ 3) ≤ a * x ^ 2)
    (h₁ : 4 / a * (b * -v + a * Λ ^ 2 * (-v) ^ 2) ≤ 1 / 16) (h₂ : Λ ^ 2 * -v ≤ b / (16 * a)) :
    x ^ 2 ≤ v ^ 2 / 16 ∧ y ^ 2 < x ^ 2 := by
  have h₁' : b * -v + a * Λ ^ 2 * v ^ 2 ≤ a / 64 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha, neg_sq] at h₁
    linarith
  have h₂' : 16 * a * (Λ ^ 2 * -v) ≤ b := by
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith
  have hv3 : 0 < -v ^ 3 := by linarith [pow_pos (neg_pos.2 hv) 3, (by ring : (-v) ^ 3 = -v ^ 3)]
  have hay := mul_le_mul_of_nonneg_left hy ha.le
  constructor
  · refine le_of_mul_le_mul_left ?_ (by positivity : 0 < a / 4)
    linarith [mul_le_mul_of_nonneg_right h₁' (sq_nonneg v), mul_pos hb hv3]
  · refine lt_of_mul_lt_mul_left ?_ ha.le
    linarith [mul_le_mul_of_nonneg_right h₂' hv3.le, mul_pos hb hv3]

/-- At a zero the derivative along the circle has the sign of the first coordinate. -/
private lemma sign_scale {a v x y Du Dv : ℝ} (ha : 0 < a) (hv : v < 0) (hxy : |y| < |x|)
    (hDu : a / 2 * x ^ 2 ≤ x * Du) (hDv : |Dv| ≤ a / 8 * -v) :
    0 < (x + y) * x ∧ 0 < (x + y) * (-v * Du + (x + y) * Dv) := by
  have hxx : 0 < x ^ 2 := by
    have := (abs_nonneg y).trans_lt hxy
    rw [← sq_abs]
    positivity
  have hpos : 0 < (x + y) * x := by
    nlinarith [neg_abs_le (y * x), abs_mul y x, sq_abs x, abs_nonneg x]
  refine ⟨hpos, ?_⟩
  have hu2 : (x + y) ^ 2 ≤ 2 * ((x + y) * x) := by nlinarith [sq_lt_sq.2 hxy]
  have hu : 0 < (x + y) ^ 2 := pow_two_pos_of_ne_zero fun h => by simp [h] at hpos
  have hDu' : a / 2 * ((x + y) * x) ≤ (x + y) * Du := by
    refine le_of_mul_le_mul_left ?_ hxx
    linarith [mul_le_mul_of_nonneg_left hDu hpos.le]
  linarith [mul_le_mul_of_nonneg_left hDu' (neg_nonneg.2 hv.le),
    mul_le_mul_of_nonneg_left (abs_le.1 hDv).1 hu.le, mul_pos (mul_pos ha (neg_pos.2 hv)) hu,
    mul_le_mul_of_nonneg_left hu2 (mul_nonneg ha.le (neg_nonneg.2 hv.le))]

/-- The zeros other than zero itself. -/
private lemma Bounds.zero_spec (h : Bounds k η a b Λ) (h₀ : k 0 = 0) {c : ℝ → ℝ}
    (hc : ∀ v ∈ Icc (-η) η, |c v| ≤ Λ * v ^ 2)
    (hc' : ∀ v ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η,
      a / 2 * (u - c v) ^ 2 ≤ (u - c v) * fderiv ℝ k (u, v) (1, 0) ∧
      a / 4 * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
      k (u, v) - k (c v, v) ≤ a * (u - c v) ^ 2)
    (hm : StrictMonoOn (fun v => k (c v, v)) (Icc (-η) η)) (hc00 : c 0 = 0) {w : ℝ × ℝ}
    (hw : w ∈ Icc (-η) η ×ˢ Icc (-η) η) (hz : k w = 0) (hne : w ≠ 0) :
    w.2 < 0 ∧ 0 < w.1 * fderiv ℝ k w (-w.2, w.1) ∧ 0 < w.1 * (w.1 - c w.2) := by
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hΛ := h.slope_pos
  have huu := h.a_pos
  have hb := h.b_pos
  have hsd := fun {v u : ℝ} (hv : v ∈ Icc (-η) η) (hu : u ∈ Icc (-η) η) => (hc' v hv u hu).1
  have hq := fun {v u : ℝ} (hv : v ∈ Icc (-η) η) (hu : u ∈ Icc (-η) η) => (hc' v hv u hu).2
  obtain ⟨hu, hv⟩ := hw
  set u := w.1
  set v := w.2
  obtain ⟨hq₁, -⟩ := hq hv hu
  rw [show k (u, v) = 0 from hz] at hq₁
  have hm0 : k (c 0, (0 : ℝ)) = 0 := by rw [hc00]; exact h₀
  have hv0 : v < 0 := by
    by_contra! hv'
    rcases hv'.eq_or_lt with h' | h'
    · rw [← h', hm0] at hq₁
      refine hne (Prod.ext ?_ h'.symm)
      rw [hc00] at hq₁
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith) (sq_nonneg u))
    · have := hm hI₀ hv h'
      simp only [hm0] at this
      nlinarith [sq_nonneg (u - c v)]
  obtain ⟨-, hq₂⟩ := hq hv hu
  rw [show k (u, v) = 0 from hz] at hq₂
  obtain ⟨hl₁, hl₂⟩ := h.axis_cubic h₀ hv hv0.le
  obtain ⟨hup, hlow⟩ := hq hv hI₀
  have hcv : (c v) ^ 2 ≤ Λ ^ 2 * v ^ 4 := by
    rw [← sq_abs (c v)]
    nlinarith [hc v hv, abs_nonneg (c v)]
  have hsm := (h.small v hv).2.2
  rw [abs_of_neg hv0] at hsm
  have hlow' := mul_nonneg (by positivity : 0 ≤ a / 4) (sq_nonneg (0 - c v))
  obtain ⟨hx, hcx⟩ := zero_scale (x := u - c v) (y := c v) huu hb hv0 hcv
    (by linarith [(show a * (0 - c v) ^ 2 = a * c v ^ 2 by ring)]) (by linarith) hsm.1 hsm.2
  have hcx' : |c v| < |u - c v| := sq_lt_sq.1 hcx
  have huv' : |u| ≤ |v| := by
    have hx' : |u - c v| ≤ -v / 4 := abs_le_of_sq_le_sq (by linarith) (by linarith)
    have := abs_add_le (u - c v) (c v)
    rw [sub_add_cancel] at this
    linarith [abs_of_neg hv0]
  have hkv' : |fderiv ℝ k w (0, 1)| ≤ a / 8 * -v := by
    have := h.along _ ⟨hu, hv⟩
    rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_eq_right huv', abs_of_neg hv0]
      at this
  obtain ⟨hpos, hL⟩ := sign_scale huu hv0 hcx' (hsd hv hu) hkv'
  rw [sub_add_cancel] at hpos hL
  refine ⟨hv0, ?_, hpos⟩
  rw [show ((-v, u) : ℝ × ℝ) = (-v) • ((1 : ℝ), (0 : ℝ)) + u • ((0 : ℝ), (1 : ℝ)) by simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact hL

/-- What the estimates give on a small square: the line of least values of the rows, the growth on
either side of it, the growth of the least values, one critical point, and the position and sign
of the circle derivative at the zeros. -/
private lemma exists_fold_square (hk : ContDiffAt ℝ ∞ k 0) (h₀ : k 0 = 0)
    (h₁ : fderiv ℝ k 0 = 0) (huu : 0 < fderiv ℝ (fderiv ℝ k) 0 (1, 0) (1, 0))
    (huv : fderiv ℝ (fderiv ℝ k) 0 (1, 0) (0, 1) = 0)
    (hvv : fderiv ℝ (fderiv ℝ k) 0 (0, 1) (0, 1) = 0)
    (hvvv : 0 < iteratedDeriv 3 (fun s : ℝ => k (0, s)) 0) :
    ∃ η > 0, ∃ κ > 0, ∃ c : ℝ → ℝ,
      (∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η, ContDiffAt ℝ 2 k w) ∧
      ContinuousOn c (Icc (-η) η) ∧ (∀ v ∈ Icc (-η) η, |c v| ≤ |v| / 2) ∧
      StrictMonoOn (fun v => k (c v, v)) (Icc (-η) η) ∧
      (∀ v ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η,
        κ * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
        ∀ u' ∈ Icc (-η) η, u < u' →
          (c v ≤ u → k (u, v) < k (u', v)) ∧ (u' ≤ c v → k (u', v) < k (u, v))) ∧
      (∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η, fderiv ℝ k w = 0 → w = 0) ∧
      ∀ w ∈ Icc (-η) η ×ˢ Icc (-η) η, k w = 0 → w ≠ 0 →
        w.2 < 0 ∧ 0 < w.1 * fderiv ℝ k w (-w.2, w.1) ∧ 0 < w.1 * (w.1 - c w.2) := by
  obtain ⟨η, a, b, Λ, h⟩ := exists_bounds hk h₁ huu huv hvv hvvv
  obtain ⟨c, hccont, hc, hc'⟩ := h.exists_least
  have hm := h.strictMonoOn_least hc hc'
  have hI₀ : (0 : ℝ) ∈ Icc (-η) η := ⟨by linarith [h.side_pos], h.side_pos.le⟩
  have hc00 : c 0 = 0 := by simpa using hc 0 hI₀
  have hcI := fun {v : ℝ} (hv : v ∈ Icc (-η) η) => (h.strip hv (hc v hv)).1
  have hsd := fun {v u : ℝ} (hv : v ∈ Icc (-η) η) (hu : u ∈ Icc (-η) η) => (hc' v hv u hu).1
  have hq := fun {v u : ℝ} (hv : v ∈ Icc (-η) η) (hu : u ∈ Icc (-η) η) => (hc' v hv u hu).2
  refine ⟨η, h.side_pos, a / 4, by linarith [h.a_pos], c, h.smooth, hccont,
    fun v hv => (h.strip hv (hc v hv)).2.trans (by linarith [abs_nonneg v]), hm,
    fun v hv u hu => ⟨(hq hv hu).1, fun u' hu' hlt => ⟨fun hcu => ?_, fun hcu => ?_⟩⟩,
    fun w hw hD => ?_, fun w hw hz hne => h.zero_spec h₀ hc hc' hm hc00 hw hz hne⟩
  · exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc (c v) η)
      (fun t ht => (h.hasDerivAt_row ⟨(hcI hv).1.trans ht.1, ht.2⟩ hv).1.continuousAt
        |>.continuousWithinAt)
      (fun t ht => ((h.hasDerivAt_row ⟨(hcI hv).1.trans (interior_subset ht).1,
        (interior_subset ht).2⟩
        hv).1).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have := hsd hv ⟨(hcI hv).1.trans ht.1.le, ht.2.le⟩
        have hp := sub_pos.2 ht.1
        nlinarith [mul_pos h.a_pos hp])
      ⟨hcu, hu.2⟩ ⟨hcu.trans hlt.le, hu'.2⟩ hlt
  · exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (-η) (c v))
      (fun t ht => (h.hasDerivAt_row ⟨ht.1, ht.2.trans (hcI hv).2⟩ hv).1.continuousAt
        |>.continuousWithinAt)
      (fun t ht => ((h.hasDerivAt_row ⟨(interior_subset ht).1,
        (interior_subset ht).2.trans (hcI hv).2⟩
        hv).1).hasDerivWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have := hsd hv ⟨ht.1.le, ht.2.le.trans (hcI hv).2⟩
        have hp := sub_neg.2 ht.2
        nlinarith [mul_pos h.a_pos (neg_pos.2 hp)])
      ⟨hu.1, hlt.le.trans hcu⟩ ⟨hu'.1, hcu⟩ hlt
  · obtain ⟨hu, hv⟩ := hw
    have hsd := hsd hv hu
    simp only [Prod.mk.eta, hD, zero_apply, mul_zero] at hsd
    have hx : w.1 = c w.2 := sub_eq_zero.1
      (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by nlinarith [h.a_pos]) (sq_nonneg _)))
    by_cases hv0 : w.2 = 0
    · exact Prod.ext (hx.trans (hv0 ▸ hc00)) hv0
    · have := h.growth hv (hc _ hv) hv0 (d := 0) (by
          rw [abs_zero]; exact mul_nonneg (by linarith [h.slope_pos]) (abs_nonneg _))
      rw [← hx, Prod.mk.eta, hD] at this
      simp at this

end Square

/-- A continuous function that starts below a value, ends above it and takes it once at most is
below it exactly before some point. -/
private lemma exists_sublevel_eq {g : ℝ → ℝ} {W d : ℝ} (hW : 0 ≤ W)
    (hg : ContinuousOn g (Icc 0 W)) (h₀ : g 0 < d) (h₁ : d < g W)
    (huniq : ∀ x ∈ Icc 0 W, ∀ y ∈ Icc 0 W, g x = d → g y = d → x = y) :
    ∃ z ∈ Ioo 0 W, ∀ x ∈ Icc 0 W, g x ≤ d ↔ x ≤ z := by
  obtain ⟨z, hz, hzd⟩ := intermediate_value_Ioo hW hg (show d ∈ Ioo (g 0) (g W) from ⟨h₀, h₁⟩)
  refine ⟨z, hz, fun x hx => ⟨fun hxd => ?_, fun hxz => ?_⟩⟩
  · by_contra! hzx
    obtain ⟨y, hy, hyd⟩ := intermediate_value_Icc hx.2 (hg.mono (Icc_subset_Icc hx.1 le_rfl))
      (show d ∈ Icc (g x) (g W) from ⟨hxd, h₁.le⟩)
    exact (hzx.trans_le hy.1).ne (huniq z (Ioo_subset_Icc_self hz) y
      ⟨hx.1.trans hy.1, hy.2⟩ hzd hyd)
  · by_contra! hdx
    obtain ⟨y, hy, hyd⟩ := intermediate_value_Ioo hx.1 (hg.mono (Icc_subset_Icc le_rfl hx.2))
      (show d ∈ Ioo (g 0) (g x) from ⟨h₀, hdx⟩)
    exact (hy.2.trans_le hxz).ne (huniq y ⟨hy.1.le, hy.2.le.trans hx.2⟩ z
      (Ioo_subset_Icc_self hz) hyd hzd)

/-- On a quarter of a circle there is one point of a level at most, if at every such point the
level is crossed upwards. -/
private lemma quarter_unique {f f' : ℝ → ℝ} {e : ℝ} {I : Set ℝ} (hI : I.OrdConnected)
    (hf : ∀ x ∈ I, HasDerivAt f (f' x) x) (hpos : ∀ x ∈ I, f x = e → 0 < f' x) {x y : ℝ}
    (hx : x ∈ I) (hy : y ∈ I) (hfx : f x = e) (hfy : f y = e) : x = y := by
  by_contra hne
  wlog hlt : x < y generalizing x y
  · exact this hy hx hfy hfx (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hsub : Icc x y ⊆ I := hI.out hx hy
  have hge : ∀ z ∈ Icc x y, e ≤ f z := fun z hz => neg_le_neg_iff.1
    (image_le_of_deriv_right_lt_deriv_boundary (f := fun s => -f s) (f' := fun s => -f' s)
      (B := fun _ => -e) (B' := 0)
      (fun s hs => (hf s (hsub hs)).neg.continuousAt.continuousWithinAt)
      (fun s hs => (hf s (hsub (Ico_subset_Icc_self hs))).neg.hasDerivWithinAt) (by simp [hfx])
      (fun s => hasDerivAt_const s _) (fun s hs h => by
        simpa using hpos s (hsub (Ico_subset_Icc_self hs)) (neg_inj.1 h)) hz)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio y) (by simp)).1
    (hf y hy).hasDerivWithinAt
  have : ∀ᶠ s in 𝓝[<] y, slope f y s ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs
    rw [slope_def_field, hfy]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hge s (Ioo_subset_Icc_self hs)))
      (by linarith [hs.2])
  exact absurd (le_of_tendsto hslope this) (not_le.2 (hpos y hy hfy))

/-- On the lower half of a circle there is one point of a level at most on either side, if there
the level is crossed with the sign of the side. -/
private lemma circle_unique {k : ℝ × ℝ → ℝ} {r e : ℝ} (hr : 0 < r)
    (hk : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → DifferentiableAt ℝ k w)
    (hsign : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → k w = e →
      w.2 < 0 ∧ 0 < w.1 * fderiv ℝ k w (-w.2, w.1))
    {p q : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = r ^ 2) (hq : q.1 ^ 2 + q.2 ^ 2 = r ^ 2)
    (hpe : k p = e) (hqe : k q = e) (hpq : 0 < p.1 ↔ 0 < q.1) : p = q := by
  set P : ℝ → ℝ × ℝ := fun φ => (r * Real.sin φ, -(r * Real.cos φ))
  have hP : ∀ φ, (P φ).1 ^ 2 + (P φ).2 ^ 2 = r ^ 2 := fun φ => by
    show (r * Real.sin φ) ^ 2 + (-(r * Real.cos φ)) ^ 2 = r ^ 2
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq φ
  have hangle : ∀ z : ℝ × ℝ, z.1 ^ 2 + z.2 ^ 2 = r ^ 2 → z.2 < 0 →
      ∃ φ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), P φ = z := by
    intro z hz hz2
    have hle : |z.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr, div_le_one hr]
      exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg z.2]) hr.le
    refine ⟨Real.arcsin (z.1 / r), Real.arcsin_mem_Icc _, Prod.ext ?_ ?_⟩
    · show r * _ = _
      rw [Real.sin_arcsin (abs_le.1 hle).1 (abs_le.1 hle).2, mul_div_cancel₀ _ hr.ne']
    · show -(r * _) = _
      have : √(1 - (z.1 / r) ^ 2) = -z.2 / r := by
        rw [Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_abs (z.1 / r), abs_nonneg (z.1 / r)])
          (div_nonneg (by linarith) hr.le)]
        field_simp
        linarith
      rw [Real.cos_arcsin, this]
      field_simp
  have hd : ∀ θ, HasDerivAt (fun θ => k (P θ)) (fderiv ℝ k (P θ) (-(P θ).2, (P θ).1)) θ :=
    fun θ => by
      have hPd : HasDerivAt P (r * Real.cos θ, r * Real.sin θ) θ :=
        ((Real.hasDerivAt_sin θ).const_mul r).prodMk
          (((Real.hasDerivAt_cos θ).const_mul r).neg.congr_deriv (by ring))
      simpa [P, Function.comp_def] using (hk _ (hP θ)).hasFDerivAt.comp_hasDerivAt θ hPd
  obtain ⟨hp2, hp1⟩ := hsign p hp hpe
  obtain ⟨hq2, hq1⟩ := hsign q hq hqe
  obtain ⟨φ, hφI, hφ⟩ := hangle p hp hp2
  obtain ⟨ψ, hψI, hψ⟩ := hangle q hq hq2
  have hsφ : r * Real.sin φ = p.1 := congrArg Prod.fst hφ
  have hsψ : r * Real.sin ψ = q.1 := congrArg Prod.fst hψ
  have hπ := Real.pi_pos
  by_cases h : 0 < p.1
  · have hpos : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), 0 < r * Real.sin θ → 0 < θ :=
      fun θ hθ hs => by
        by_contra! hθ0
        nlinarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ0 (by linarith [hθ.1])]
    rw [← hφ, ← hψ, quarter_unique (f := fun θ => k (P θ)) (e := e) (I := Ioc 0 (Real.pi / 2))
      ordConnected_Ioc (fun θ _ => hd θ) (fun θ hθ hθe => pos_of_mul_pos_right
        (hsign _ (hP θ) hθe).2 (mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1
          (by linarith [hθ.2]))).le)
      ⟨hpos φ hφI (hsφ ▸ h), hφI.2⟩ ⟨hpos ψ hψI (hsψ ▸ hpq.1 h), hψI.2⟩
      (by rw [hφ, hpe]) (by rw [hψ, hqe])]
  · have hne : ∀ z : ℝ × ℝ, 0 < z.1 * fderiv ℝ k z (-z.2, z.1) → z.1 ≠ 0 := fun z hz e => by
      simp [e] at hz
    have hneg : ∀ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), r * Real.sin θ < 0 → θ < 0 :=
      fun θ hθ hs => by
        by_contra! hθ0
        nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [hθ.2])]
    have hφn := hneg φ hφI (hsφ ▸ lt_of_le_of_ne (not_lt.1 h) (hne p hp1))
    have hψn := hneg ψ hψI (hsψ ▸ lt_of_le_of_ne (not_lt.1 (hpq.not.1 h)) (hne q hq1))
    rw [← hφ, ← hψ, quarter_unique (f := fun θ => -k (P θ)) (e := -e)
      (I := Ico (-(Real.pi / 2)) 0) ordConnected_Ico (fun θ _ => (hd θ).neg)
      (fun θ hθ hθe => neg_pos.2 (neg_of_mul_pos_right (hsign _ (hP θ) (neg_inj.1 hθe)).2
        (mul_neg_of_pos_of_neg hr (Real.sin_neg_of_neg_of_neg_pi_lt hθ.2
          (by linarith [hθ.1]))).le))
      ⟨hφI.1, hφn⟩ ⟨hψI.1, hψn⟩ (by rw [hφ, hpe]) (by rw [hψ, hqe])]

/-- A function with rows that fall to the points of a curve and then rise, whose least values on
the rows increase along the curve, has each level near the one through zero parametrised by the
signed root of its height over those values. -/
private lemma exists_level_param {k : ℝ × ℝ → ℝ} {c : ℝ → ℝ} {η κ W e : ℝ} (hη : 0 < η)
    (hκ : 0 < κ) (hW : 0 < W) (hk : ContinuousOn k (Icc (-η) η ×ˢ Icc (-η) η))
    (hc : ContinuousOn c (Icc (-η) η)) (hcv : ∀ v ∈ Icc (-η) η, |c v| ≤ |v| / 2)
    (hm : StrictMonoOn (fun v => k (c v, v)) (Icc (-η) η))
    (hrows : ∀ v ∈ Icc (-η) η, ∀ u ∈ Icc (-η) η,
      κ * (u - c v) ^ 2 ≤ k (u, v) - k (c v, v) ∧
      ∀ u' ∈ Icc (-η) η, u < u' →
        (c v ≤ u → k (u, v) < k (u', v)) ∧ (u' ≤ c v → k (u', v) < k (u, v)))
    (hW₁ : W ^ 2 ≤ κ * (η / 2) ^ 2) (he₁ : k (c (-η), -η) ≤ e - W ^ 2)
    (he₂ : e ≤ k (c η, η)) :
    ∃ (S : Set (ℝ × ℝ)) (Φ : ℝ × ℝ → ℝ), IsCompact S ∧ ContinuousOn Φ S ∧ InjOn Φ S ∧
      Φ '' S = Icc (-W) W ∧
      (∀ w, w ∈ S ↔ w ∈ Icc (-η) η ×ˢ Icc (-η) η ∧ k w = e ∧ e - k (c w.2, w.2) ≤ W ^ 2) ∧
      ∀ w ∈ S, Φ w ^ 2 = e - k (c w.2, w.2) ∧ (c w.2 < w.1 → 0 < Φ w) ∧
        (w.1 < c w.2 → Φ w < 0) := by
  set I := Icc (-η) η
  set Q := I ×ˢ I
  set m := fun v => k (c v, v)
  have hcI : ∀ v ∈ I, c v ∈ I := fun v hv => abs_le.1 ((hcv v hv).trans
    (by linarith [abs_le.2 (show v ∈ Icc (-η) η from hv), abs_nonneg v]))
  have hmc : ContinuousOn m I :=
    hk.comp (hc.prodMk continuousOn_id) fun v hv => ⟨hcI v hv, hv⟩
  have hmw : ContinuousOn (fun w : ℝ × ℝ => m w.2) Q := hmc.comp continuousOn_snd fun w hw => hw.2
  set Φ : ℝ × ℝ → ℝ := fun w => if c w.2 ≤ w.1 then √(k w - m w.2) else -√(k w - m w.2)
  set S := {w ∈ Q | k w = e ∧ e - m w.2 ≤ W ^ 2}
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hS : IsCompact S := by
    refine hQc.of_isClosed_subset ?_ fun w hw => hw.1
    have h₁ := hk.preimage_isClosed_of_isClosed hQc.isClosed (isClosed_singleton (x := e))
    have h₂ := (continuousOn_const.sub hmw).preimage_isClosed_of_isClosed hQc.isClosed
      (isClosed_Iic (a := W ^ 2)) (f := fun w => e - m w.2)
    convert h₁.inter h₂ using 1
    ext w
    simp [S]
  have hnn : ∀ w ∈ Q, κ * (w.1 - c w.2) ^ 2 ≤ k w - m w.2 := fun w hw =>
    (hrows w.2 hw.2 w.1 hw.1).1
  have hΦc : ContinuousOn Φ Q := by
    have hd := (hk.sub hmw).sqrt
    have hc' : ContinuousOn (fun w : ℝ × ℝ => c w.2) Q :=
      hc.comp continuousOn_snd fun w hw => hw.2
    rw [continuousOn_iff_continuous_domRestrict] at hd hc' ⊢
    refine Continuous.if_le hd hd.neg hc' (continuous_fst.comp continuous_subtype_val)
      fun w hw => ?_
    have hw' : k w.1 - m w.1.2 = 0 := by
      simp only [m]
      rw [show c w.1.2 = w.1.1 from hw, sub_self]
    simp [hw']
  have hsq : ∀ w ∈ Q, Φ w ^ 2 = k w - m w.2 := fun w hw => by
    have := Real.sq_sqrt ((mul_nonneg hκ.le (sq_nonneg _)).trans (hnn w hw))
    by_cases h : c w.2 ≤ w.1 <;> simp [Φ, h, this]
  refine ⟨S, Φ, hS, hΦc.mono fun w hw => hw.1, ?_, ?_, fun w => Iff.rfl,
    fun w hw => ⟨by rw [hsq w hw.1, hw.2.1], fun h => ?_, fun h => ?_⟩⟩
  · rintro ⟨u, v⟩ ⟨hw, hwe, -⟩ ⟨u', v'⟩ ⟨hw', hwe', -⟩ heq
    have hsq' : e - m v = e - m v' := by
      rw [← hwe, ← hsq _ hw, heq, hsq _ hw', hwe', hwe]
    obtain rfl : v = v' := hm.injOn hw.2 hw'.2 (by simpa [m] using hsq')
    suffices hu : u = u' by rw [hu]
    by_contra hne
    wlog hlt : u < u' generalizing u u'
    · exact this u' hw' hwe' u hw hwe heq.symm (Ne.symm hne)
        (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨hr₁, hr₂⟩ := (hrows v hw.2 u hw.1).2 u' hw'.1 hlt
    by_cases h : c v ≤ u
    · exact (hr₁ h).ne (hwe.trans hwe'.symm)
    by_cases h' : c v ≤ u'
    · simp only [Φ, h, h', if_true, if_false, hwe, hwe'] at heq
      have h0 : √(e - m v) ≤ 0 := by linarith [Real.sqrt_nonneg (e - m v)]
      have h1 : κ * (u - c v) ^ 2 ≤ e - m v := hwe ▸ hnn _ hw
      have h2 : 0 < κ * (u - c v) ^ 2 :=
        mul_pos hκ (pow_two_pos_of_ne_zero (sub_ne_zero.2 (not_le.1 h).ne))
      exact (Real.sqrt_pos.2 (h2.trans_le h1)).not_ge h0
    · exact (hr₂ (not_le.1 h').le).ne (hwe'.trans hwe.symm)
  · apply Subset.antisymm
    · rintro _ ⟨w, ⟨hw, hwe, hle⟩, rfl⟩
      exact abs_le.1 (abs_le_of_sq_le_sq (by rw [hsq w hw, hwe]; exact hle) hW.le)
    · intro x hx
      have hx2 : x ^ 2 ≤ W ^ 2 := sq_le_sq.2 (by rw [abs_of_pos hW]; exact abs_le.2 hx)
      obtain ⟨v, hv, hvm⟩ := intermediate_value_Icc (by linarith : -η ≤ η) hmc
        (show e - x ^ 2 ∈ Icc (m (-η)) (m η) from
          ⟨by linarith, by linarith [sq_nonneg x]⟩)
      have hrowc : ContinuousOn (fun u => k (u, v)) I :=
        hk.comp (continuousOn_id.prodMk continuousOn_const) fun u hu => ⟨hu, hv⟩
      have hcb := abs_le.1 ((hcv v hv).trans
        (by linarith [abs_le.2 (show v ∈ Icc (-η) η from hv)] : _ ≤ η / 2))
      have hfar : ∀ u ∈ I, (η / 2) ^ 2 ≤ (u - c v) ^ 2 → e ≤ k (u, v) := fun u hu h => by
        have := hnn (u, v) ⟨hu, hv⟩
        linarith [mul_le_mul_of_nonneg_left h hκ.le]
      have hmid : k (c v, v) ≤ e := by
        have : k (c v, v) = e - x ^ 2 := hvm
        linarith [sq_nonneg x]
      rcases le_or_gt 0 x with h | h
      · obtain ⟨u, hu, hue⟩ := intermediate_value_Icc (hcI v hv).2
          (hrowc.mono (Icc_subset_Icc (hcI v hv).1 le_rfl))
          (show e ∈ Icc (k (c v, v)) (k (η, v)) from
            ⟨hmid, hfar η (right_mem_Icc.2 (by linarith)) (by nlinarith)⟩)
        refine ⟨(u, v), ⟨⟨⟨(hcI v hv).1.trans hu.1, hu.2⟩, hv⟩, hue,
          by linarith [show m v = e - x ^ 2 from hvm]⟩, ?_⟩
        simp [Φ, hu.1, show k (u, v) = e from hue, show m v = e - x ^ 2 from hvm, Real.sqrt_sq h]
      · obtain ⟨u, hu, hue⟩ := intermediate_value_Icc' (hcI v hv).1
          (hrowc.mono (Icc_subset_Icc le_rfl (hcI v hv).2))
          (show e ∈ Icc (k (c v, v)) (k (-η, v)) from
            ⟨hmid, hfar (-η) (left_mem_Icc.2 (by linarith)) (by nlinarith)⟩)
        have hne : u ≠ c v := fun hh => by
          rw [hh] at hue
          have : k (c v, v) = e - x ^ 2 := hvm
          nlinarith [show k (c v, v) = e from hue]
        refine ⟨(u, v), ⟨⟨⟨hu.1, hu.2.trans (hcI v hv).2⟩, hv⟩, hue,
          by linarith [show m v = e - x ^ 2 from hvm]⟩, ?_⟩
        simp [Φ, not_le.2 (lt_of_le_of_ne hu.2 hne), show k (u, v) = e from hue,
          show m v = e - x ^ 2 from hvm, Real.sqrt_sq_eq_abs, abs_of_neg h]
  · simp only [Φ, h.le, if_true]
    exact Real.sqrt_pos.2 ((mul_pos hκ (pow_two_pos_of_ne_zero (sub_ne_zero.2 h.ne'))).trans_le
      (hnn w hw.1))
  · simp only [Φ, not_le.2 h, if_false, neg_lt_zero]
    exact Real.sqrt_pos.2 ((mul_pos hκ (pow_two_pos_of_ne_zero (sub_ne_zero.2 h.ne))).trans_le
      (hnn w hw.1))

/-- A compact set that a continuous injective function turns into an
interval is homeomorphic to the unit interval. -/
private lemma nonempty_homeo_unit {A : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} {a b : ℝ} (hA : IsCompact A)
    (hc : ContinuousOn Φ A) (hi : InjOn Φ A) (him : Φ '' A = Icc a b) (hab : a < b) :
    Nonempty (A ≃ₜ Icc (0 : ℝ) 1) := by
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn Φ A hi)
    ((continuousOn_iff_continuous_domRestrict.1 hc).subtype_mk _)).trans
      ((Homeomorph.setCongr him).trans (iccHomeoI a b hab))⟩

/-- The levels of such a function meet small discs in arcs. -/
private lemma level_disc_homeo {k : ℝ × ℝ → ℝ} {c : ℝ → ℝ} {W r e : ℝ}
    {S : Set (ℝ × ℝ)} {Φ : ℝ × ℝ → ℝ} (hW : 0 < W) (hr : 0 < r) (hS : IsCompact S)
    (hΦc : ContinuousOn Φ S) (hinj : InjOn Φ S) (himage : Φ '' S = Icc (-W) W)
    (hspec : ∀ w ∈ S, k w = e ∧ (c w.2 < w.1 → 0 < Φ w) ∧ (w.1 < c w.2 → Φ w < 0))
    (hdiscS : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 → k w = e → w ∈ S ∧ Φ w ^ 2 < W ^ 2)
    (hzero : ∀ w ∈ S, Φ w = 0 → w.1 ^ 2 + w.2 ^ 2 < r ^ 2)
    (hk : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → DifferentiableAt ℝ k w)
    (hcirc : ∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → k w = e →
      w.2 < 0 ∧ 0 < w.1 * fderiv ℝ k w (-w.2, w.1) ∧ 0 < w.1 * (w.1 - c w.2)) :
    Nonempty ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 ∧ k w = e} ≃ₜ Icc (0 : ℝ) 1) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set E : S ≃ₜ Icc (-W) W := (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.Set.imageOfInjOn Φ S hinj)
    ((continuousOn_iff_continuous_domRestrict.1 hΦc).subtype_mk _)).trans
      (Homeomorph.setCongr himage)
  have hE : ∀ w : S, (E w : ℝ) = Φ w := fun w => rfl
  set g : ℝ → ℝ := fun x => (E.symm (projIcc (-W) W (by linarith) x)).1.1 ^ 2 +
    (E.symm (projIcc (-W) W (by linarith) x)).1.2 ^ 2
  have hgc : Continuous g := by fun_prop
  have hgE : ∀ w : S, g (E w) = w.1.1 ^ 2 + w.1.2 ^ 2 := fun w => by
    simp [g, projIcc_val]
  have hpt : ∀ x ∈ Icc (-W) W, ∃ w : S, (E w : ℝ) = x := fun x hx =>
    ⟨E.symm ⟨x, hx⟩, by simp⟩
  have hW₀ : (0 : ℝ) ∈ Icc (-W) W := ⟨by linarith, hW.le⟩
  have hg₀ : g 0 < r ^ 2 := by
    obtain ⟨w, hw⟩ := hpt 0 hW₀
    rw [← hw, hgE]
    exact hzero w w.2 (by rw [← hE, hw])
  have hends : ∀ x, x ^ 2 = W ^ 2 → x ∈ Icc (-W) W → r ^ 2 < g x := by
    intro x hxW hx
    obtain ⟨w, rfl⟩ := hpt x hx
    rw [hgE]
    by_contra! hd
    have := (hdiscS w hd (hspec w w.2).1).2
    rw [← hE] at this
    linarith
  have huniq : ∀ x ∈ Icc (-W) W, ∀ y ∈ Icc (-W) W, g x = r ^ 2 → g y = r ^ 2 →
      (0 < x ↔ 0 < y) → x = y := by
    intro x hx y hy hgx hgy hxy
    obtain ⟨w, rfl⟩ := hpt x hx
    obtain ⟨w', rfl⟩ := hpt y hy
    rw [hgE] at hgx hgy
    have hside : ∀ z : S, z.1.1 ^ 2 + z.1.2 ^ 2 = r ^ 2 → (0 < z.1.1 ↔ 0 < (E z : ℝ)) := by
      intro z hz
      have h := (hcirc _ hz (hspec z z.2).1).2.2
      rw [hE]
      rcases lt_trichotomy (c z.1.2) z.1.1 with hlt | heq | hgt
      · exact iff_of_true (pos_of_mul_pos_left h (sub_nonneg.2 hlt.le)) ((hspec z z.2).2.1 hlt)
      · simp [heq] at h
      · refine iff_of_false (fun h' => ?_) ((hspec z z.2).2.2 hgt).not_gt
        linarith [mul_neg_of_pos_of_neg h' (sub_neg.2 hgt)]
    rw [← hside w hgx, ← hside w' hgy] at hxy
    rw [show w = w' from Subtype.ext (circle_unique hr hk
      (fun z hz hze => ⟨(hcirc z hz hze).1, (hcirc z hz hze).2.1⟩) hgx hgy (hspec w w.2).1
      (hspec w' w'.2).1 hxy)]
  obtain ⟨z₂, hz₂, hright⟩ := exists_sublevel_eq hW.le hgc.continuousOn hg₀
    (hends W rfl ⟨by linarith, le_rfl⟩) fun x hx y hy hgx hgy => huniq x
      ⟨by linarith [hx.1], hx.2⟩ y ⟨by linarith [hy.1], hy.2⟩ hgx hgy (iff_of_true
        (lt_of_le_of_ne hx.1 fun h => by rw [← h] at hgx; linarith)
        (lt_of_le_of_ne hy.1 fun h => by rw [← h] at hgy; linarith))
  obtain ⟨z₁, hz₁, hleft⟩ := exists_sublevel_eq (g := fun x => g (-x)) hW.le
    (hgc.comp continuous_neg).continuousOn (by simpa using hg₀)
    (hends (-W) (by ring) ⟨le_rfl, by linarith⟩) fun x hx y hy hgx hgy => neg_inj.1
      (huniq (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ (-y)
        ⟨by linarith [hy.2], by linarith [hy.1]⟩ hgx hgy
        (iff_of_false (by linarith [hx.1]) (by linarith [hy.1])))
  have hlevel : ∀ x ∈ Icc (-W) W, g x ≤ r ^ 2 ↔ x ∈ Icc (-z₁) z₂ := fun x hx => by
    rcases le_total 0 x with h | h
    · rw [hright x ⟨h, hx.2⟩]
      exact ⟨fun h' => ⟨by linarith [hz₁.1], h'⟩, fun h' => h'.2⟩
    · have := hleft (-x) ⟨by linarith, by linarith [hx.1]⟩
      simp only [neg_neg] at this
      rw [this]
      exact ⟨fun h' => ⟨by linarith, by linarith [hz₂.1]⟩, fun h' => by linarith [h'.1]⟩
  set A := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 ∧ k w = e}
  have hAS : A ⊆ S := fun w hw => (hdiscS w hw.1 hw.2).1
  have hA : A = S ∩ {w | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2} :=
    Subset.antisymm (fun w hw => ⟨hAS hw, hw.1⟩) fun w hw => ⟨hw.2, (hspec w hw.1).1⟩
  refine nonempty_homeo_unit (hA ▸ hS.inter_right (isClosed_le (by fun_prop) continuous_const))
    (hΦc.mono hAS) (hinj.mono hAS) (a := -z₁) (b := z₂) ?_ (by linarith [hz₁.1, hz₂.1])
  apply Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hlevel _ (himage.subset (mem_image_of_mem Φ (hAS hw))), ← hE ⟨w, hAS hw⟩, hgE]
    exact hw.1
  · intro x hx
    have hxW : x ∈ Icc (-W) W := ⟨by linarith [hx.1, hz₁.2], by linarith [hx.2, hz₂.2]⟩
    obtain ⟨w, rfl⟩ := hpt x hxW
    exact ⟨w, ⟨by simpa [hgE] using (hlevel _ hxW).2 hx, (hspec w w.2).1⟩, (hE w).symm⟩

/-- A function with a degenerate critical point with a cubic term has no other one nearby, and
its nearby levels cross small circles transversally and meet their discs in one arc. -/
theorem exists_fold_arc {k : ℝ × ℝ → ℝ} (hk : ContDiffAt ℝ ∞ k 0) (h₀ : k 0 = 0)
    (h₁ : fderiv ℝ k 0 = 0) (huu : 0 < fderiv ℝ (fderiv ℝ k) 0 (1, 0) (1, 0))
    (huv : fderiv ℝ (fderiv ℝ k) 0 (1, 0) (0, 1) = 0)
    (hvv : fderiv ℝ (fderiv ℝ k) 0 (0, 1) (0, 1) = 0)
    (hvvv : 0 < iteratedDeriv 3 (fun s : ℝ => k (0, s)) 0) :
    (∀ᶠ w in 𝓝 0, fderiv ℝ k w = 0 → w = 0) ∧
      ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ e in 𝓝 (0 : ℝ),
        (∀ w : ℝ × ℝ, w.1 ^ 2 + w.2 ^ 2 = r ^ 2 → k w = e →
          fderiv ℝ k w (-w.2, w.1) ≠ 0) ∧
        Nonempty ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2 ∧ k w = e} ≃ₜ Icc (0 : ℝ) 1) := by
  obtain ⟨η, hη, κ, hκ, c, hsm, hc, hcv, hm, hrows, hcrit, hrim⟩ :=
    exists_fold_square hk h₀ h₁ huu huv hvv hvvv
  set I := Icc (-η) η
  set Q := I ×ˢ I
  set m := fun v => k (c v, v)
  have hI₀ : (0 : ℝ) ∈ I := ⟨by linarith, hη.le⟩
  have hkc : ContinuousOn k Q := fun w hw => (hsm w hw).continuousAt.continuousWithinAt
  have hcI : ∀ v ∈ I, c v ∈ I := fun v hv => abs_le.1 ((hcv v hv).trans
    (by linarith [abs_le.2 (show v ∈ Icc (-η) η from hv), abs_nonneg v]))
  have hmc : ContinuousOn m I :=
    hkc.comp (hc.prodMk continuousOn_id) fun v hv => ⟨hcI v hv, hv⟩
  have hm₀ : m 0 = 0 := by
    have : c 0 = 0 := by simpa using hcv 0 hI₀
    simp only [m, this]; exact h₀
  have hml : m (-η) < 0 := hm₀ ▸ hm (left_mem_Icc.2 (by linarith)) hI₀ (by linarith)
  have hmr : 0 < m η := hm₀ ▸ hm hI₀ (right_mem_Icc.2 (by linarith)) hη
  refine ⟨?_, ?_⟩
  · filter_upwards [prod_mem_nhds (Icc_mem_nhds (by linarith : -η < (0 : ℝ)) hη)
      (Icc_mem_nhds (by linarith : -η < (0 : ℝ)) hη)] with w hw using hcrit w hw
  set W := √(min (κ * (η / 2) ^ 2) (min (-m (-η)) (m η) / 2))
  have hW2pos : 0 < min (κ * (η / 2) ^ 2) (min (-m (-η)) (m η) / 2) :=
    lt_min (by positivity) (half_pos (lt_min (by linarith) hmr))
  have hW : 0 < W := Real.sqrt_pos.2 hW2pos
  have hW2 : W ^ 2 = min (κ * (η / 2) ^ 2) (min (-m (-η)) (m η) / 2) := Real.sq_sqrt hW2pos.le
  have hmsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v ∈ Icc (-r) r, |m v| < W ^ 2 / 2 := by
    have hma : ContinuousAt m 0 := hmc.continuousAt (Icc_mem_nhds (by linarith) hη)
    obtain ⟨d, hd, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      (hma.abs.eventually (gt_mem_nhds (show |m 0| < W ^ 2 / 2 by rw [hm₀, abs_zero]; positivity)))
    filter_upwards [Ioo_mem_nhdsGT hd] with r hr v hv
    exact hball (by
      rw [Real.closedBall_eq_Icc]
      exact ⟨by linarith [hv.1, hr.2], by linarith [hv.2, hr.2]⟩)
  filter_upwards [hmsmall, Ioo_mem_nhdsGT hη] with r hmr' hr
  set disc := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ r ^ 2}
  have hdiscQ : ∀ w ∈ disc, w ∈ Q ∧ w.2 ∈ Icc (-r) r := fun w hw => by
    have h1 : |w.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2, hw.out]) hr.1.le
    have h2 : |w.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1, hw.out]) hr.1.le
    exact ⟨⟨abs_le.1 (h1.trans hr.2.le), abs_le.1 (h2.trans hr.2.le)⟩, abs_le.1 h2⟩
  set circle := {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 = r ^ 2}
  have hcomp : IsCompact circle := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun w hw => (hdiscQ w (le_of_eq hw)).1
  have hcircle : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ w ∈ circle, k w = e →
      w.2 < 0 ∧ 0 < w.1 * fderiv ℝ k w (-w.2, w.1) ∧ 0 < w.1 * (w.1 - c w.2) := by
    refine hcomp.eventually_forall_of_forall_eventually fun w hw => ?_
    have hwQ : w ∈ interior Q := by
      have h1 : |w.1| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.2, hw.out]) hr.1.le
      have h2 : |w.2| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg w.1, hw.out]) hr.1.le
      rw [interior_prod_eq, interior_Icc]
      exact ⟨abs_lt.1 (h1.trans_lt hr.2), abs_lt.1 (h2.trans_lt hr.2)⟩
    have hcw : ContinuousAt (fun w : ℝ × ℝ => c w.2) w := by
      rw [interior_prod_eq, interior_Icc] at hwQ
      exact (hc.continuousAt (Icc_mem_nhds hwQ.2.1 hwQ.2.2)).comp continuous_snd.continuousAt
    by_cases hz : k w = 0
    · obtain ⟨a₁, a₂, a₃⟩ := hrim w (interior_subset hwQ) hz fun h => by
        simp [h, circle] at hw
        nlinarith [hr.1]
      have hD := ((hsm w (interior_subset hwQ)).fderiv_right (m := 1) le_rfl).continuousAt
      have e₁ : ∀ᶠ z in 𝓝 w, z.2 < 0 :=
        continuous_snd.continuousAt.eventually (gt_mem_nhds a₁)
      have e₂ : ∀ᶠ z in 𝓝 w, 0 < z.1 * fderiv ℝ k z (-z.2, z.1) :=
        (continuous_fst.continuousAt.mul (hD.clm_apply (by fun_prop))).eventually (lt_mem_nhds a₂)
      have e₃ : ∀ᶠ z in 𝓝 w, 0 < z.1 * (z.1 - c z.2) :=
        (continuous_fst.continuousAt.mul (continuous_fst.continuousAt.sub hcw)).eventually
          (lt_mem_nhds a₃)
      rw [nhds_prod_eq]
      filter_upwards [(e₁.and (e₂.and e₃)).prod_inr (𝓝 (0 : ℝ))] with z hz' _
      exact hz'
    · have : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => k z.2 - z.1) (0, w) :=
        ((hsm w (interior_subset hwQ)).continuousAt.comp continuous_snd.continuousAt).sub
          continuous_fst.continuousAt
      filter_upwards [this.eventually_ne (by simpa using hz)] with z hz' h
      exact absurd h (sub_ne_zero.1 hz')
  have hv₀small : ∀ᶠ e in 𝓝 (0 : ℝ), e ∈ Ioo (m (-(r / 2))) (m (r / 2)) :=
    Ioo_mem_nhds (hm₀ ▸ hm ⟨by linarith [hr.2], by linarith [hr.1]⟩ hI₀ (by linarith [hr.1]))
      (hm₀ ▸ hm hI₀ ⟨by linarith [hr.1], by linarith [hr.2]⟩ (half_pos hr.1))
  filter_upwards [hcircle, hv₀small, Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < W ^ 2 / 2)]
    with e hcirc hev he
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at he
  refine ⟨fun w hw hwe h => ?_, ?_⟩
  · have := (hcirc w hw hwe).2.1
    rw [h, mul_zero] at this
    exact this.false
  obtain ⟨hW₁, hW₂⟩ := le_min_iff.1 hW2.le
  have hmin₁ := min_le_left (-m (-η)) (m η)
  have hmin₂ := min_le_right (-m (-η)) (m η)
  obtain ⟨S, Φ, hS, hΦc, hinj, himage, hmem, hspec⟩ := exists_level_param (e := e) hη hκ hW hkc hc
    hcv hm hrows hW₁ (show m (-η) ≤ e - W ^ 2 by linarith)
    (show e ≤ m η by linarith [sq_nonneg W])
  refine level_disc_homeo (c := c) hW hr.1 hS hΦc hinj himage
    (fun w hw => ⟨((hmem w).1 hw).2.1, (hspec w hw).2⟩) (fun w hw hwe => ?_) (fun w hw h0 => ?_)
    (fun w hw => (hsm w (hdiscQ w (le_of_eq hw)).1).differentiableAt (by simp)) hcirc
  · obtain ⟨hQw, hwv⟩ := hdiscQ w hw
    have hmb : |k (c w.2, w.2)| < W ^ 2 / 2 := hmr' _ hwv
    have hlt : e - k (c w.2, w.2) < W ^ 2 := by linarith [abs_lt.1 hmb]
    have hwS : w ∈ S := (hmem w).2 ⟨hQw, hwe, hlt.le⟩
    exact ⟨hwS, (hspec w hwS).1 ▸ hlt⟩
  · obtain ⟨hwQ, hwe, -⟩ := (hmem w).1 hw
    obtain ⟨hsq, hs₁, hs₂⟩ := hspec w hw
    rw [h0] at hsq hs₁ hs₂
    have hu : w.1 = c w.2 := le_antisymm (not_lt.1 fun h => lt_irrefl _ (hs₁ h))
      (not_lt.1 fun h => lt_irrefl _ (hs₂ h))
    have hr2 : r / 2 ∈ I ∧ -(r / 2) ∈ I := by
      constructor <;> constructor <;> linarith [hr.1, hr.2]
    have hv₁ : -(r / 2) < w.2 := (hm.lt_iff_lt hr2.2 hwQ.2).1 (show m _ < m _ by
      linarith [hev.1, show m w.2 = e by linarith])
    have hv₂ : w.2 < r / 2 := (hm.lt_iff_lt hwQ.2 hr2.1).1 (show m _ < m _ by
      linarith [hev.2, show m w.2 = e by linarith])
    have hcv' := hcv w.2 hwQ.2
    rw [← hu] at hcv'
    have hva : |w.2| < r / 2 := abs_lt.2 ⟨hv₁, hv₂⟩
    nlinarith [sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2]

end Canon
