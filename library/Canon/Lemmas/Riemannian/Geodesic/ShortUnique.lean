/-
Short geodesics are determined by their ends.
-/
import Canon.Lemmas.Riemannian.Geodesic.Coordinate
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Short geodesics with the same ends

Let a metric on a convex set of coordinates be at least `m` times the inner product, with first and
second derivatives bounded by `B`.  Its Christoffel symbols are then bounded and Lipschitz, so the
difference of two geodesics with the same ends on `[0, 1]` has second derivative at most a small
multiple of the largest first one if both are slow: they coincide.

* `Riemannian.norm_christoffel_le_of_lower`: a bound of the Christoffel symbols.
* `Riemannian.norm_christoffel_sub_le`: they are Lipschitz.
* `Riemannian.exists_geodesic_eq_of_slow`: two slow geodesics with the same ends coincide.
* `Riemannian.IsGeodesicOn.of_comp`: a curve whose image by a map that pulls a metric back is a
  geodesic is one.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 6

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U K : Set E} {m B : ℝ} {x y : E}

private theorem abs_trilinear_le (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) {c : ℝ} (hD : ‖D‖ ≤ c)
    (a b d : E) : |D a b d| ≤ c * (‖a‖ * ‖b‖ * ‖d‖) :=
  calc |D a b d| ≤ ‖D a‖ * ‖b‖ * ‖d‖ := by
        simpa [Real.norm_eq_abs] using (D a).le_opNorm₂ b d
    _ ≤ c * ‖a‖ * ‖b‖ * ‖d‖ := by gcongr; exact D.le_of_opNorm_le hD a
    _ = _ := by ring

omit [InnerProductSpace ℝ E] in
private theorem norm_le_of_mul_sq_le {w : E} {a : ℝ} (hm : 0 < m) (ha : 0 ≤ a)
    (h : m * ‖w‖ ^ 2 ≤ a * ‖w‖) : ‖w‖ ≤ a / m := by
  rw [le_div_iff₀ hm]
  nlinarith [norm_nonneg w, mul_nonneg hm.le (norm_nonneg w)]

/-- The Christoffel symbols of a metric bounded below are bounded by the first derivatives. -/
theorem norm_christoffel_le_of_lower (hx : (g x).IsInvertible) (hm : 0 < m)
    (hlow : ∀ v, m * ‖v‖ ^ 2 ≤ g x v v) (hB : ‖fderiv ℝ g x‖ ≤ B) (u v : E) :
    ‖christoffel g x u v‖ ≤ 3 * B / (2 * m) * ‖u‖ * ‖v‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  set w := christoffel g x u v with hw
  refine (norm_le_of_mul_sq_le hm (a := 3 / 2 * B * ‖u‖ * ‖v‖) (by positivity) ?_).trans_eq
    (by field_simp)
  refine (hlow w).trans ?_
  show g x w w ≤ _
  nth_rw 1 [hw]
  rw [christoffel, hx.self_apply_inverse, christoffelLower_eq]
  linarith [abs_le.1 (abs_trilinear_le _ hB u v w), abs_le.1 (abs_trilinear_le _ hB v u w),
    abs_le.1 (abs_trilinear_le _ hB w u v)]

/-- **The Christoffel symbols are Lipschitz** where the metric is bounded below and has two
bounded derivatives. -/
theorem norm_christoffel_sub_le (hg : IsMetricOn g U) [FiniteDimensional ℝ E]
    (hK : Convex ℝ K) (hKU : K ⊆ U) (hm : 0 < m) (hlow : ∀ z ∈ K, ∀ v, m * ‖v‖ ^ 2 ≤ g z v v)
    (h1 : ∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ B) (h2 : ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B)
    (hx : x ∈ K) (hy : y ∈ K) (u v : E) :
    ‖christoffel g x u v - christoffel g y u v‖ ≤
      3 * B * (1 + B / m) / (2 * m) * ‖x - y‖ * ‖u‖ * ‖v‖ := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (h1 x hx)
  have hd : ∀ z ∈ K, DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz =>
    ⟨(hg.contDiffAt (hKU hz)).differentiableAt (by simp),
      ((hg.contDiffAt (hKU hz)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)⟩
  have hg0 : ‖g x - g y‖ ≤ B * ‖x - y‖ :=
    hK.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).1) h1 hy hx
  have hg1 : ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ B * ‖x - y‖ :=
    hK.norm_image_sub_le_of_norm_fderiv_le (fun z hz => (hd z hz).2) h2 hy hx
  set z := christoffel g y u v with hz
  set w := christoffel g x u v - z with hw
  have hzb := norm_christoffel_le_of_lower (hg.isInvertible (hKU hy)) hm (hlow y hy) (h1 y hy) u v
  refine (norm_le_of_mul_sq_le hm
    (a := 3 / 2 * B * (1 + B / m) * ‖x - y‖ * ‖u‖ * ‖v‖) (by positivity) ?_).trans_eq
    (by field_simp)
  refine (hlow x hx w).trans ?_
  have e : g x w w = christoffelLower g x u v w - christoffelLower g y u v w -
      (g x - g y) z w := by
    have ha : g x (christoffel g x u v) = christoffelLower g x u v :=
      (hg.isInvertible (hKU hx)).self_apply_inverse _
    have hb : g y z = christoffelLower g y u v := (hg.isInvertible (hKU hy)).self_apply_inverse _
    calc g x w w = g x (christoffel g x u v) w - g x z w := by simp [hw]
      _ = _ := by rw [ha, sub_apply, sub_apply, hb]; ring
  have b : |(g x - g y) z w| ≤ B * ‖x - y‖ * (3 * B / (2 * m) * ‖u‖ * ‖v‖) * ‖w‖ := by
    rw [← Real.norm_eq_abs]
    refine ((g x - g y).le_opNorm₂ z w).trans ?_
    gcongr
  rw [e, christoffelLower_eq, christoffelLower_eq]
  have t := fun a c d => abs_le.1 (abs_trilinear_le _ hg1 a c d)
  simp only [sub_apply] at t b
  obtain ⟨b1, -⟩ := abs_le.1 b
  have key : B * ‖x - y‖ * (3 * B / (2 * m) * ‖u‖ * ‖v‖) * ‖w‖ +
      3 / 2 * (B * ‖x - y‖ * (‖u‖ * ‖v‖ * ‖w‖)) =
      3 / 2 * B * (1 + B / m) * ‖x - y‖ * ‖u‖ * ‖v‖ * ‖w‖ := by
    field_simp
    ring
  simp only [sub_apply]
  linarith [t u v w, t v u w, t w u v]

variable [FiniteDimensional ℝ E]

/-- **Slow geodesics with the same ends coincide.** There is a speed below which two geodesics
that stay on `[0, 1]` in a convex set where the metric is at least `m` and has two derivatives
bounded by `B`, and have the same ends, are equal there, with their velocities. -/
theorem exists_geodesic_eq_of_slow (hm : 0 < m) (B : ℝ) :
    ∃ v₀ > 0, ∀ (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U K : Set E), IsMetricOn g U → Convex ℝ K → K ⊆ U →
      (∀ z ∈ K, ∀ v, m * ‖v‖ ^ 2 ≤ g z v v) → (∀ z ∈ K, ‖fderiv ℝ g z‖ ≤ B) →
      (∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ B) →
      ∀ (c d : ℝ → E) (J J' : Set ℝ), IsGeodesicOn g U c J → IsGeodesicOn g U d J' →
        Icc 0 1 ⊆ J → Icc 0 1 ⊆ J' → MapsTo c (Icc 0 1) K → MapsTo d (Icc 0 1) K →
        (∀ t ∈ Icc (0 : ℝ) 1, ‖deriv c t‖ ≤ v₀) → (∀ t ∈ Icc (0 : ℝ) 1, ‖deriv d t‖ ≤ v₀) →
        c 0 = d 0 → c 1 = d 1 →
        EqOn c d (Icc 0 1) ∧ EqOn (deriv c) (deriv d) (Icc 0 1) := by
  set B' := max B 0
  set L₀ := 3 * B' / (2 * m)
  set L₁ := 3 * B' * (1 + B' / m) / (2 * m)
  set v₀ := min 1 (1 / (2 * (L₁ + 2 * L₀) + 2)) with hv₀
  have hB' : 0 ≤ B' := le_max_right _ _
  have hL₀ : 0 ≤ L₀ := by positivity
  have hL₁ : 0 ≤ L₁ := by positivity
  have hv0 : 0 < v₀ := lt_min one_pos (by positivity)
  have hsmall : L₁ * v₀ ^ 2 + 2 * L₀ * v₀ < 1 := by
    have h1 : v₀ ≤ 1 := min_le_left _ _
    have h2 : v₀ * (2 * (L₁ + 2 * L₀) + 2) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hL₁ hv0.le)]
  refine ⟨v₀, hv0, fun g U K hg hK hKU hlow h1 h2 c d J J' hc hd hJ hJ' hcK hdK hcv hdv h0 h1' => ?_⟩
  set w' : ℝ → E := fun t => deriv c t - deriv d t
  set S : ℝ → E := fun t => -christoffel g (c t) (deriv c t) (deriv c t) -
    -christoffel g (d t) (deriv d t) (deriv d t)
  have hI : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc 0 1
  have hw : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => c s - d s) (w' t) (Icc 0 1) t :=
    fun t ht => ((hc.hasDerivAt t (hJ ht)).sub (hd.hasDerivAt t (hJ' ht))).hasDerivWithinAt
  have hw' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt w' (S t) (Icc 0 1) t := fun t ht =>
    ((hc.hasDerivAt_deriv t (hJ ht)).sub (hd.hasDerivAt_deriv t (hJ' ht))).hasDerivWithinAt
  obtain ⟨τ, hτ, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (fun t ht => (hw' t ht).continuousWithinAt.norm : ContinuousOn (fun t => ‖w' t‖) (Icc 0 1))
  set M := ‖w' τ‖
  have hM : 0 ≤ M := norm_nonneg _
  have hdist : ∀ t ∈ Icc (0 : ℝ) 1, ‖c t - d t‖ ≤ M := fun t ht => by
    have := hI.norm_image_sub_le_of_norm_hasDerivWithin_le hw (fun s hs => hmax hs)
      (left_mem_Icc.2 zero_le_one) ht
    rw [h0, sub_self, sub_zero, sub_zero, Real.norm_of_nonneg ht.1] at this
    exact this.trans (mul_le_of_le_one_right hM ht.2)
  have hS : ∀ t ∈ Icc (0 : ℝ) 1, ‖S t‖ ≤ (L₁ * v₀ ^ 2 + 2 * L₀ * v₀) * M := by
    intro t ht
    set a := deriv c t
    set b := deriv d t
    have hL := norm_christoffel_sub_le hg hK hKU hm hlow (fun z hz => (h1 z hz).trans
      (le_max_left B 0)) (fun z hz => (h2 z hz).trans (le_max_left B 0)) (hcK ht) (hdK ht) a a
    have hb := fun p q => norm_christoffel_le_of_lower (hg.isInvertible (hKU (hdK ht))) hm
      (hlow _ (hdK ht)) ((h1 _ (hdK ht)).trans (le_max_left B 0)) p q
    have e : S t = -((christoffel g (c t) a a - christoffel g (d t) a a) +
        (christoffel g (d t) (a - b) a + christoffel g (d t) b (a - b))) := by
      simp only [S, ← christoffelCLM_apply, map_sub, sub_apply, a, b]
      abel
    have hab : ‖a - b‖ ≤ M := hmax ht
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans ((add_le_add hL ((norm_add_le _ _).trans
      (add_le_add (hb (a - b) a) (hb b (a - b))))).trans ?_)
    calc L₁ * ‖c t - d t‖ * ‖a‖ * ‖a‖ +
          (L₀ * ‖a - b‖ * ‖a‖ + L₀ * ‖b‖ * ‖a - b‖)
        ≤ L₁ * M * v₀ * v₀ + (L₀ * M * v₀ + L₀ * v₀ * M) := by
          gcongr
          exacts [hdist t ht, hcv t ht, hcv t ht, hcv t ht, hdv t ht]
      _ = _ := by ring
  set C := (L₁ * v₀ ^ 2 + 2 * L₀ * v₀) * M
  have hC : 0 ≤ C := by positivity
  have hmean : ‖w' τ‖ ≤ C := by
    have hd' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => c s - d s - s • w' τ)
        (w' t - w' τ) (Icc 0 1) t := fun t ht => by
      simpa using (hw t ht).fun_sub ((hasDerivWithinAt_id t _).smul_const (w' τ))
    have hb : ∀ t ∈ Icc (0 : ℝ) 1, ‖w' t - w' τ‖ ≤ C := fun t ht => by
      refine (hI.norm_image_sub_le_of_norm_hasDerivWithin_le hw' hS hτ ht).trans
        (mul_le_of_le_one_right hC ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ht.1, ht.2, hτ.1, hτ.2]
    simpa [h0, h1'] using hI.norm_image_sub_le_of_norm_hasDerivWithin_le hd' hb
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
  have hM0 : M = 0 := by
    have : M ≤ (L₁ * v₀ ^ 2 + 2 * L₀ * v₀) * M := hmean
    nlinarith
  refine ⟨fun t ht => sub_eq_zero.1 (norm_le_zero_iff.1 ((hdist t ht).trans hM0.le)),
    fun t ht => sub_eq_zero.1 (norm_le_zero_iff.1 ?_)⟩
  exact (show ‖w' t‖ ≤ M from hmax ht).trans hM0.le

/-- **Geodesics come back along local isometries.** A twice differentiable curve whose image by a
map that pulls a metric back is a geodesic is a geodesic, and the velocities correspond. -/
theorem IsGeodesicOn.of_comp {g' : E → E →L[ℝ] E →L[ℝ] ℝ} {U' : Set E} {τ : E → E} {c : ℝ → E}
    {J : Set ℝ} (hg : IsMetricOn g U) (hg' : IsMetricOn g' U') (hJ : IsOpen J)
    (hc : ContDiffOn ℝ 2 c J) (hcU : MapsTo c J U) (hτ : ∀ t ∈ J, ContDiffAt ℝ 2 τ (c t))
    (hp : ∀ t ∈ J, PullsBackNear g g' τ (c t)) (h : IsGeodesicOn g' U' (τ ∘ c) J) :
    IsGeodesicOn g U c J ∧ ∀ t ∈ J, deriv (τ ∘ c) t = fderiv ℝ τ (c t) (deriv c t) := by
  obtain ⟨hc1, hc2⟩ := (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) hJ).1 hc
  have hd : ∀ t ∈ J, HasDerivAt c (deriv c t) t := fun t ht =>
    ((hc1 t ht).differentiableAt (hJ.mem_nhds ht)).hasDerivAt
  have hτd : ∀ t ∈ J, HasDerivAt (τ ∘ c) (fderiv ℝ τ (c t) (deriv c t)) t := fun t ht =>
    ((hτ t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  refine ⟨⟨hJ, hcU, hd, fun t ht => ?_⟩, fun t ht => (hτd t ht).deriv⟩
  have hdd : HasDerivAt (deriv c) (deriv (deriv c) t) t :=
    (((hc2.2.differentiableOn one_ne_zero) t ht).differentiableAt (hJ.mem_nhds ht)).hasDerivAt
  refine hdd.congr_deriv ?_
  have hτ2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (c t)) (c t) :=
    (((hτ t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have e := ((hτ2.comp_hasDerivAt t (hd t ht)).clm_apply hdd).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => (hτd s hs).deriv)
  have e' := e.unique (h.hasDerivAt_deriv t ht)
  rw [(hτd t ht).deriv] at e'
  simp only [Function.comp_apply] at e'
  refine eq_neg_of_add_eq_zero_left
    (injective_fderiv_of_pullsBack hg (hcU ht) (hp t ht) ?_)
  rw [map_add, map_zero,
    fderiv_christoffel hg hg' (hcU ht) (h.mem t ht) (hτ t ht) (hp t ht)]
  linear_combination (norm := abel) e'

end Riemannian
