import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.MiddleHandles
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The hyperbolae of a saddle of index two

The linear saddle flow `(u, v) ↦ (e⁻ᵗ u, eᵗ v)` keeps the directions and the product of the norms
and lets `‖v‖² - ‖u‖²` increase. On each of its orbits a balanced point, which depends smoothly on
the orbit's points, is small when the product of the norms is small, the axes included. The
points of a saddle domain off the cocore are those of the maps `saddlePoint`.

## Main definitions

* `Canon.saddleFlow t p`: the linear flow;
* `Canon.saddleTime e p`: the time from a point to the balanced point of its orbit;
* `Canon.saddleInverse δ p`: the directions of a point, undoing `saddlePoint`.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

/-- The linear flow contracting the first plane and expanding the second. -/
def saddleFlow (t : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := (exp (-t) • p.1, exp t • p.2)

/-- The time from a point to the point of its orbit with balanced norms, up to `e`. -/
def saddleTime (e : ℝ) (p : ℂ × ℂ) : ℝ :=
  (log (‖p.1‖ ^ 2 + e ^ 2) - log (‖p.2‖ ^ 2 + e ^ 2)) / 4

/-- The direction of the first coordinate and the second scaled by the norm of the first, with
the squeeze undone. -/
def saddleInverse (δ : ℝ) (p : ℂ × ℂ) : Circle × ℂ :=
  (Circle.exp p.1.arg, (OpenPartialHomeomorph.univBall (0 : ℂ) δ).symm (‖p.1‖ • p.2))

theorem saddleFlow_zero (p : ℂ × ℂ) : saddleFlow 0 p = p := by simp [saddleFlow]

theorem saddleFlow_add (s t : ℝ) (p : ℂ × ℂ) :
    saddleFlow (s + t) p = saddleFlow s (saddleFlow t p) := by
  simp only [saddleFlow, smul_smul, ← exp_add, neg_add]

theorem norm_saddleFlow_fst (t : ℝ) (p : ℂ × ℂ) : ‖(saddleFlow t p).1‖ = exp (-t) * ‖p.1‖ := by
  rw [saddleFlow, norm_smul, Real.norm_eq_abs, abs_exp]

theorem norm_saddleFlow_snd (t : ℝ) (p : ℂ × ℂ) : ‖(saddleFlow t p).2‖ = exp t * ‖p.2‖ := by
  rw [saddleFlow, norm_smul, Real.norm_eq_abs, abs_exp]

theorem contDiff_saddleFlow : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℂ) => saddleFlow q.1 q.2 :=
  ((contDiff_fst.neg.exp).smul contDiff_snd.fst).prodMk (contDiff_fst.exp.smul contDiff_snd.snd)

/-- The height of the saddle increases strictly along an orbit off the centre. -/
theorem strictMono_saddleFlow {p : ℂ × ℂ} (hp : p ≠ 0) :
    StrictMono fun t => -‖(saddleFlow t p).1‖ ^ 2 + ‖(saddleFlow t p).2‖ ^ 2 := by
  intro s t hst
  simp only [norm_saddleFlow_fst, norm_saddleFlow_snd]
  have h1 : exp (-t) < exp (-s) := exp_lt_exp.2 (by linarith)
  have h2 : exp s < exp t := exp_lt_exp.2 hst
  by_cases h : p.1 = 0
  · have hv : 0 < ‖p.2‖ := norm_pos_iff.2 fun h' => hp (Prod.ext h h')
    simp only [h, norm_zero, mul_zero]
    have : exp s * ‖p.2‖ < exp t * ‖p.2‖ := mul_lt_mul_of_pos_right h2 hv
    nlinarith [mul_pos (exp_pos s) hv]
  · have hu : 0 < ‖p.1‖ := norm_pos_iff.2 h
    have a : exp (-t) * ‖p.1‖ < exp (-s) * ‖p.1‖ := mul_lt_mul_of_pos_right h1 hu
    have b : exp s * ‖p.2‖ ≤ exp t * ‖p.2‖ := mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
    nlinarith [mul_pos (exp_pos (-t)) hu, mul_nonneg (exp_pos s).le (norm_nonneg p.2)]

theorem saddleFlow_eq_zero_iff {t : ℝ} {p : ℂ × ℂ} : saddleFlow t p = 0 ↔ p = 0 := by
  simp [saddleFlow, Prod.ext_iff]

theorem contDiff_saddleTime {e : ℝ} (he : 0 < e) : ContDiff ℝ ∞ (saddleTime e) := by
  have h1 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.1‖ ^ 2 + e ^ 2 :=
    (contDiff_fst.norm_sq ℝ).add contDiff_const
  have h2 : ContDiff ℝ ∞ fun p : ℂ × ℂ => ‖p.2‖ ^ 2 + e ^ 2 :=
    (contDiff_snd.norm_sq ℝ).add contDiff_const
  exact ((h1.log fun p => by positivity).sub (h2.log fun p => by positivity)).div_const 4

/-- The squares of the norms of the balanced point are small with the product of the norms. -/
theorem norm_sq_saddleFlow_saddleTime_le {e : ℝ} (he : 0 < e) (p : ℂ × ℂ) :
    ‖(saddleFlow (saddleTime e p) p).1‖ ^ 2 ≤ ‖p.1‖ * ‖p.2‖ + ‖p.1‖ * e ∧
      ‖(saddleFlow (saddleTime e p) p).2‖ ^ 2 ≤ ‖p.1‖ * ‖p.2‖ + ‖p.2‖ * e := by
  set u := ‖p.1‖
  set v := ‖p.2‖
  have hu : 0 ≤ u := norm_nonneg _
  have hv : 0 ≤ v := norm_nonneg _
  set A := u ^ 2 + e ^ 2
  set B := v ^ 2 + e ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hexp : exp (saddleTime e p) ^ 2 = √A / √B := by
    rw [← exp_nat_mul, show saddleTime e p = (log A - log B) / 4 from rfl,
      ← exp_log (div_pos (sqrt_pos.2 hA) (sqrt_pos.2 hB)),
      log_div (sqrt_pos.2 hA).ne' (sqrt_pos.2 hB).ne', log_sqrt hA.le, log_sqrt hB.le]
    congr 1
    push_cast
    ring
  have hle : ∀ x : ℝ, 0 ≤ x → x ≤ √(x ^ 2 + e ^ 2) ∧ √(x ^ 2 + e ^ 2) ≤ x + e := fun x hx =>
    ⟨by nlinarith [sq_sqrt (show 0 ≤ x ^ 2 + e ^ 2 by positivity), sqrt_nonneg (x ^ 2 + e ^ 2)],
      sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩⟩
  have key : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      x ^ 2 * (√(y ^ 2 + e ^ 2) / √(x ^ 2 + e ^ 2)) ≤ x * y + x * e := fun x y hx hy => by
    have hX : 0 < √(x ^ 2 + e ^ 2) := sqrt_pos.2 (by positivity)
    rw [← mul_div_assoc, div_le_iff₀ hX]
    have := mul_le_mul (hle y hy).2 (hle x hx).1 hx (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left this hx, sqrt_nonneg (y ^ 2 + e ^ 2)]
  constructor
  · rw [norm_saddleFlow_fst, mul_pow, exp_neg, inv_pow, hexp, inv_div, mul_comm]
    exact key u v hu hv
  · rw [norm_saddleFlow_snd, mul_pow, hexp, mul_comm]
    exact (key v u hv hu).trans_eq (by ring)

/-- In a saddle domain the squares of the norms are bounded. -/
theorem norm_sq_lt_of_mem_saddleDomain {δ lo hi c : ℝ} (hc : c ∈ Ioo lo hi) {p : ℂ × ℂ}
    (hp : p ∈ saddleDomain δ lo hi c) :
    ‖p.1‖ ^ 2 < hi - lo + δ ∧ ‖p.2‖ ^ 2 < hi - lo + δ := by
  obtain ⟨h, h1, h2⟩ := hp
  rcases le_total ‖p.1‖ ‖p.2‖ with hle | hle
  · have : ‖p.1‖ ^ 2 ≤ ‖p.1‖ * ‖p.2‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
    constructor <;> linarith [hc.1, hc.2]
  · have : ‖p.2‖ ^ 2 ≤ ‖p.1‖ * ‖p.2‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    constructor <;> linarith [hc.1, hc.2]

/-- A saddle domain about a critical value is star-shaped about the centre. -/
theorem starConvex_saddleDomain {δ lo hi c : ℝ} (hc : c ∈ Ioo lo hi) :
    StarConvex ℝ (0 : ℂ × ℂ) (saddleDomain δ lo hi c) := by
  refine starConvex_zero_iff.2 fun p hp a ha0 ha1 => ⟨?_, ?_⟩
  · simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    have h : ‖p.1‖ * ‖p.2‖ < δ := hp.1
    have hle : a * a ≤ 1 := mul_le_one₀ ha1 ha0 ha1
    nlinarith [mul_le_mul_of_nonneg_right hle (mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2))]
  · simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
    obtain ⟨h1, h2⟩ := hp.2
    have hle : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
    rcases hle.lt_or_eq with hlt | he
    · constructor <;>
        nlinarith [mul_le_mul_of_nonneg_left h1.le (sq_nonneg a),
          mul_le_mul_of_nonneg_left h2.le (sq_nonneg a),
          mul_lt_mul_of_pos_left hc.1 (sub_pos.2 hlt), mul_lt_mul_of_pos_left hc.2 (sub_pos.2 hlt)]
    · constructor <;> nlinarith

/-- A saddle domain about a critical value is connected. -/
theorem isPreconnected_saddleDomain {δ lo hi c : ℝ} (hc : c ∈ Ioo lo hi) (hδ : 0 < δ) :
    IsPreconnected (saddleDomain δ lo hi c) :=
  ((starConvex_saddleDomain hc).isPathConnected ⟨by simpa, by simpa using hc⟩).isConnected.2

section Inverse

variable {δ : ℝ}

/-- The radius of a point is read from the product and difference of the squares of the norms. -/
theorem saddleRadius_norm {x y : ℝ} (hx : 0 ≤ x) :
    saddleRadius (x * y) (x ^ 2 - y ^ 2) = x := by
  rw [saddleRadius, show (x ^ 2 - y ^ 2) ^ 2 + 4 * (x * y) ^ 2 = (x ^ 2 + y ^ 2) ^ 2 by ring,
    sqrt_sq (by positivity)]
  exact (congrArg sqrt (by ring)).trans (sqrt_sq hx)

/-- Off the cocore a point is given by its directions and the difference of the squares. -/
theorem saddlePoint_saddleInverse (hδ : 0 < δ) {p : ℂ × ℂ} (hp : p.1 ≠ 0)
    (h : ‖p.1‖ * ‖p.2‖ < δ) :
    saddlePoint δ (‖p.1‖ ^ 2 - ‖p.2‖ ^ 2) (saddleInverse δ p).1 (saddleInverse δ p).2 = p := by
  have hmem : ‖p.1‖ • p.2 ∈ Metric.ball (0 : ℂ) δ := by
    simpa [norm_smul] using h
  have hsq : squeeze δ (saddleInverse δ p).2 = ‖p.1‖ • p.2 :=
    (OpenPartialHomeomorph.univBall (0 : ℂ) δ).right_inv
      (by rwa [OpenPartialHomeomorph.univBall_target _ hδ])
  have hn : ‖squeeze δ (saddleInverse δ p).2‖ = ‖p.1‖ * ‖p.2‖ := by simp [hsq]
  rw [saddlePoint, hn, saddleRadius_norm (norm_nonneg _), hsq, smul_smul,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hp), one_smul]
  refine Prod.ext ?_ rfl
  show ‖p.1‖ • ((Circle.exp p.1.arg : Circle) : ℂ) = p.1
  rw [Circle.coe_exp, Complex.real_smul, Complex.norm_mul_exp_arg_mul_I]

/-- The directions of a saddle point. -/
theorem saddleInverse_saddlePoint {s : ℝ} {z : Circle} {w : ℂ}
    (h : w ≠ 0 ∨ 0 < s) : saddleInverse δ (saddlePoint δ s z w) = (z, w) := by
  have hr : 0 < saddleRadius ‖squeeze δ w‖ s :=
    saddleRadius_pos (h.imp_left fun h => norm_ne_zero_iff.2 (mt squeeze_eq_zero_iff.1 h))
  have h1 : ‖(saddlePoint δ s z w).1‖ = saddleRadius ‖squeeze δ w‖ s := by
    simp [saddlePoint, abs_of_pos hr, Circle.norm_coe]
  refine Prod.ext ?_ ?_
  · show Circle.exp (saddlePoint δ s z w).1.arg = z
    rw [saddlePoint, Complex.real_smul, Complex.arg_real_mul _ hr, Circle.exp_arg]
  · show (OpenPartialHomeomorph.univBall (0 : ℂ) δ).symm _ = w
    rw [h1, saddlePoint, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) δ).left_inv
      (by simp [OpenPartialHomeomorph.univBall_source])

/-- Exchanging the planes exchanges the two circles and negates the difference of the squares. -/
theorem swap_saddlePoint (hδ : 0 < δ) {s : ℝ} {z : Circle} {w : ℂ} (hw : w ≠ 0) :
    (saddlePoint δ s z w).swap =
      saddlePoint δ (-s) (exchangeCircles (z, w)).1 (exchangeCircles (z, w)).2 := by
  have hm : ‖squeeze δ w‖ ≠ 0 := norm_ne_zero_iff.2 (mt squeeze_eq_zero_iff.1 hw)
  set p := saddlePoint δ s z w with hp
  have hr : 0 < saddleRadius ‖squeeze δ w‖ s := saddleRadius_pos (.inl hm)
  have hprod : ‖p.1‖ * ‖p.2‖ = ‖squeeze δ w‖ := norm_mul_saddlePoint (.inl hw)
  have h2 : p.swap.1 ≠ 0 := fun h => hm (by
    rw [← hprod]
    simp [show p.2 = 0 from h])
  have key : saddleInverse δ p.swap = exchangeCircles (z, w) := by
    have h1 : ‖p.1‖ = saddleRadius ‖squeeze δ w‖ s := by
      simp [hp, saddlePoint, abs_of_pos hr, Circle.norm_coe]
    have hsnd : p.2 = (saddleRadius ‖squeeze δ w‖ s)⁻¹ • squeeze δ w := rfl
    have hk : 0 < δ * (√(1 + ‖w‖ ^ 2))⁻¹ := by positivity
    have harg : p.2.arg = w.arg := by
      rw [hsnd]
      generalize saddleRadius ‖squeeze δ w‖ s = R at hr ⊢
      rw [squeeze_eq hδ, smul_smul, Complex.real_smul,
        Complex.arg_real_mul _ (mul_pos (inv_pos.2 hr) hk)]
    have hmem : ‖p.2‖ • p.1 = squeeze δ ((‖w‖ : ℂ) * z) := by
      rw [show p.1 = saddleRadius ‖squeeze δ w‖ s • (z : ℂ) from rfl, smul_smul, ← h1,
        mul_comm, hprod, squeeze_eq hδ, squeeze_eq hδ, norm_smul, Real.norm_eq_abs, abs_of_pos hk,
        norm_mul, Complex.norm_real, norm_norm, Circle.norm_coe, mul_one, mul_smul,
        Complex.real_smul (x := ‖w‖)]
    refine Prod.ext (by simp [saddleInverse, exchangeCircles, harg]) ?_
    show (OpenPartialHomeomorph.univBall (0 : ℂ) δ).symm (‖p.swap.1‖ • p.swap.2) = _
    rw [Prod.fst_swap, Prod.snd_swap, hmem]
    exact (OpenPartialHomeomorph.univBall (0 : ℂ) δ).left_inv
      (by simp [OpenPartialHomeomorph.univBall_source])
  have hlt : ‖p.swap.1‖ * ‖p.swap.2‖ < δ := by
    rw [Prod.fst_swap, Prod.snd_swap, mul_comm, hprod]
    exact norm_squeeze_lt hδ w
  have := saddlePoint_saddleInverse hδ h2 hlt
  rw [key, show ‖p.swap.1‖ ^ 2 - ‖p.swap.2‖ ^ 2 = -s by
    have := norm_sq_sub_saddlePoint (δ := δ) (z := z) (s := s) (.inl hw)
    simp only [Prod.fst_swap, Prod.snd_swap]; linarith] at this
  exact this.symm

/-- Two saddle points with the same directions lie on one orbit of the linear flow. -/
theorem exists_saddleFlow_saddlePoint {s s' : ℝ} {z : Circle} {w : ℂ}
    (h : w ≠ 0 ∨ 0 < s) (h' : w ≠ 0 ∨ 0 < s') :
    ∃ τ, saddlePoint δ s' z w = saddleFlow τ (saddlePoint δ s z w) := by
  have hr := saddleRadius_pos (h.imp_left fun h => norm_ne_zero_iff.2
    (mt (squeeze_eq_zero_iff (δ := δ)).1 h))
  have hr' := saddleRadius_pos (h'.imp_left fun h => norm_ne_zero_iff.2
    (mt (squeeze_eq_zero_iff (δ := δ)).1 h))
  refine ⟨log (saddleRadius ‖squeeze δ w‖ s / saddleRadius ‖squeeze δ w‖ s'), ?_⟩
  rw [saddleFlow, saddlePoint, saddlePoint, exp_neg, exp_log (div_pos hr hr'), inv_div, smul_smul,
    smul_smul, div_mul_cancel₀ _ hr.ne']
  refine Prod.ext rfl ?_
  show _ • squeeze δ w = _ • squeeze δ w
  congr 1
  field_simp

end Inverse

/-- Along a ray of the fibre a saddle point over the core moves along the cocore. -/
theorem hasDerivAt_saddlePoint {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (z : Circle) {u : ℂ}
    (hu : ‖u‖ = 1) :
    HasDerivAt (fun r : ℝ => saddlePoint δ s z (r • u)) ((0 : ℂ), ((√s)⁻¹ * δ) • u) 0 := by
  set g : ℝ → ℝ := fun r => δ * (√(1 + r ^ 2))⁻¹ * r with hg
  have hsq : ∀ r : ℝ, squeeze δ (r • u) = g r • u := fun r => by
    rw [squeeze_eq hδ, norm_smul, hu, mul_one, Real.norm_eq_abs, sq_abs, smul_smul]
  have hg0 : HasDerivAt g δ 0 := by
    have h1 : HasDerivAt (fun r : ℝ => 1 + r ^ 2) 0 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).const_add 1
    exact ((((h1.sqrt (by simp)).inv (by simp)).const_mul δ).mul
      (hasDerivAt_id (0 : ℝ))).congr_deriv (by simp)
  have hn : ∀ r : ℝ, ‖squeeze δ (r • u)‖ = ‖g r‖ := fun r => by rw [hsq, norm_smul, hu, mul_one]
  have hG : HasDerivAt (fun r => saddleRadius ‖g r‖ s) 0 0 := by
    have h1 : HasDerivAt (fun r => s ^ 2 + 4 * g r ^ 2) 0 0 := by
      simpa [hg] using ((hg0.pow 2).const_mul 4).const_add (s ^ 2)
    have h2 := (((h1.sqrt (by simp [hg, hs.ne'])).const_add s).div_const 2).sqrt
      (by simp [hg, Real.sqrt_sq hs.le]; linarith)
    simpa [saddleRadius, sq_abs] using h2
  have hG0 : saddleRadius ‖g 0‖ s = √s := by
    simp [saddleRadius, hg, Real.sqrt_sq hs.le]
  have h1 := hG.smul_const (z : ℂ)
  have h2 := (hG.inv (hG0 ▸ (Real.sqrt_pos.2 hs).ne')).smul (hg0.smul_const u)
  rw [show (fun r : ℝ => saddlePoint δ s z (r • u)) = fun r =>
    (saddleRadius ‖g r‖ s • (z : ℂ), (saddleRadius ‖g r‖ s)⁻¹ • (g r • u)) from
      funext fun r => by rw [saddlePoint, hn, hsq]]
  refine (h1.prodMk h2).congr_deriv (Prod.ext ?_ ?_)
  · simp
  · have : g 0 = 0 := by simp [hg]
    rw [this, norm_zero] at hG0
    simp [this, hG0, mul_assoc]

/-- The direction of a non-zero complex number varies smoothly. -/
theorem contMDiffAt_exp_arg {u : ℂ} (hu : u ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 1) ∞ (fun w : ℂ => Circle.exp w.arg) u := by
  set z₀ := Circle.exp u.arg
  have hev : (fun w : ℂ => Circle.exp w.arg) =ᶠ[𝓝 u]
      fun w => z₀ * Circle.exp ((Complex.log (w * (z₀⁻¹ : Circle))).im) := by
    filter_upwards [isOpen_ne.mem_nhds hu] with w hw
    rw [Complex.log_im]
    apply Subtype.ext
    simp only [Circle.coe_mul, Circle.coe_exp]
    have h1 := Complex.norm_mul_exp_arg_mul_I (w * (z₀⁻¹ : Circle))
    have h2 := Complex.norm_mul_exp_arg_mul_I w
    rw [norm_mul, Circle.norm_coe, mul_one] at h1
    have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
    refine mul_left_cancel₀ hn ?_
    rw [h2, mul_left_comm, h1, Circle.coe_inv, mul_left_comm,
      mul_inv_cancel₀ (Circle.coe_ne_zero z₀), mul_one]
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have hslit : u * (z₀⁻¹ : Circle) ∈ Complex.slitPlane := by
    have he : u * ((z₀⁻¹ : Circle) : ℂ) = (‖u‖ : ℂ) := by
      rw [Circle.coe_inv]
      conv_lhs => arg 1; rw [← Complex.norm_mul_exp_arg_mul_I u]
      rw [← Circle.coe_exp, mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero z₀), mul_one]
    rw [he]
    exact .inl (by simpa using norm_pos_iff.2 hu)
  have hlog : ContDiffAt ℝ ∞ (fun w : ℂ => (Complex.log (w * (z₀⁻¹ : Circle))).im) u :=
    Complex.imCLM.contDiff.contDiffAt.comp u
      (((Complex.contDiffAt_log hslit).restrict_scalars ℝ).comp u
        (contDiffAt_id.mul contDiffAt_const))
  exact contMDiffAt_const.mul ((contMDiff_circleExp.contMDiffAt).comp u hlog.contMDiffAt)

end Canon

end
