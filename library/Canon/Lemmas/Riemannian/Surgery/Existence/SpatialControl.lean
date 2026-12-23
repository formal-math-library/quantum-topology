/-
Curvature control on balls from the gradient bound of canonical neighbourhoods.
-/
import Canon.Lemmas.Riemannian.Ball
import Canon.Lemmas.Riemannian.Entropy.Sobolev
import Canon.Lemmas.Riemannian.Global.ChartFormula
import Canon.Lemmas.Riemannian.Surgery.Existence.CanonicalNeighbourhood

/-!
# Curvature control on balls

Where a function `f` is at least `Q > 0` and satisfies `|df|² ≤ C f³`, the function `f^(-1/2)` is
Lipschitz with constant `√C / 2`. Hence `f` stays within a factor `4` of its value at the centre
on balls of radius comparable to `(C Q)^(-1/2)`. With canonical neighbourhoods this applies to the
scalar curvature.

* `Riemannian.Global.abs_mfderiv_le`: the Cauchy–Schwarz inequality for a differential.
* `Riemannian.Surgery.le_four_mul_of_gradInner_le`, `div_four_le_of_gradInner_le`: the two bounds;
  `le_four_mul_of_gradInner_le_on_ball` needs the bound of the gradient on the ball only.
* `Riemannian.Surgery.scal_le_four_mul_of_hasCanonicalNeighbourhoods`,
  `div_four_le_scal_of_hasCanonicalNeighbourhoods`: for the scalar curvature.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Manifold MeasureTheory

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The Cauchy–Schwarz inequality for the differential of a function. -/
theorem Global.abs_mfderiv_le {f : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (v : TangentSpace (𝓡 n) x) :
    @abs ℝ _ _ (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v) ≤
      √(Global.gradInner g f f x) * √(g.inner x v v) := by
  have h := Coord.fderiv_sq_le_gradInner_mul
    (isMetricOn_chartMetric g (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x))
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source (mem_chart_source _ x))
    (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) v
  rw [LocalModels.chartMetric_chartAt g.inner x] at h
  have he : mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x v =
      fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) v :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L v)
      (LocalModels.mfderiv_eq_fderiv_comp_symm (X := M) hf)
  refine (congrArg (fun a : ℝ => |a|) he).le.trans ?_
  rw [← Real.sqrt_mul (Global.gradInner_self_nonneg g f x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt h

namespace Surgery

variable {g} {f : M → ℝ} {C Q s : ℝ} {x z : M}

/-- **Bound from above on a ball.** If `|df|² ≤ C f³` on the ball where
`f ≥ Q`, and `f x ≤ Q`, then
`f ≤ 4 Q` at distance less than `1 / (√C √Q)` from `x`. -/
theorem le_four_mul_of_gradInner_le_on_ball (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hgrad : ∀ y ∈ ball g x s, Q ≤ f y → Global.gradInner g f f y ≤ C * f y ^ 3) (hx : f x ≤ Q)
    (hz : z ∈ ball g x s) (hs : √C * s * √Q ≤ 1) : f z ≤ 4 * Q := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨γ, hγ0, hγ1, hγ, hlen⟩ := exists_lt_of_riemannianEDist_lt hz
  by_contra! hbig
  have hc : ContinuousOn (f ∘ γ) (Icc 0 1) := hf.continuous.comp_continuousOn hγ.continuousOn
  obtain ⟨a, ⟨ha01, haQ⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left).exists_isGreatest
    (s := Icc (0 : ℝ) 1 ∩ (f ∘ γ) ⁻¹' Iic Q)
    ⟨0, left_mem_Icc.2 zero_le_one, by simpa [hγ0] using hx⟩
  simp only [mem_preimage, mem_Iic, Function.comp_apply] at haQ
  have ha1 : a < 1 := lt_of_le_of_ne ha01.2 fun h => by
    rw [h, hγ1] at haQ
    linarith
  have hgt : ∀ t ∈ Ioc a 1, Q < f (γ t) := fun t ht => lt_of_not_ge fun hle =>
    ht.1.not_ge (hmax ⟨⟨ha01.1.trans ht.1.le, ht.2⟩, hle⟩)
  have hsub : Icc a 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ha01.1
  have haQ' : f (γ a) = Q := by
    refine le_antisymm haQ (le_of_not_gt fun hlt => ?_)
    obtain ⟨t, ht, htQ⟩ := intermediate_value_Ioo ha1.le (hc.mono hsub)
      ⟨hlt, show Q < f (γ 1) by rw [hγ1]; linarith⟩
    exact (hgt t ⟨ht.1, ht.2.le⟩).ne' htQ
  have hge : ∀ t ∈ Icc a 1, Q ≤ f (γ t) := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact (h ▸ haQ').ge
    · exact (hgt t ⟨h, ht.2⟩).le
  have hpos : ∀ t ∈ Icc a 1, 0 < f (γ t) := fun t ht => hQ.trans_le (hge t ht)
  set ψ := fun t => (√(f (γ t)))⁻¹ with hψ
  have hfγ : ContDiffOn ℝ 1 (f ∘ γ) (Icc a 1) :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (hγ.mono hsub))
  have hψ1 : ContDiffOn ℝ 1 ψ (Icc a 1) :=
    (hfγ.sqrt fun t ht => (hpos t ht).ne').inv fun t ht => (Real.sqrt_pos.2 (hpos t ht)).ne'
  have hle : ‖ψ 1 - ψ a‖ₑ ≤ ENNReal.ofReal (√C / 2) * ENNReal.ofReal s := by
    refine (enorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hψ1 ha1.le).trans ?_
    refine le_trans ?_ (mul_le_mul' le_rfl ((pathELength_mono (I := 𝓡 n) (γ := γ) ha01.1 le_rfl).trans
      hlen.le))
    rw [pathELength_eq_lintegral_mfderivWithin_Icc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc a 1) t :=
      (uniqueDiffOn_Icc ha1 t ht).uniqueMDiffWithinAt
    have hc' := mfderiv_comp_mfderivWithin t ((hf (γ t)).mdifferentiableAt one_ne_zero)
      ((hγ.mono hsub t ht).mdifferentiableWithinAt one_ne_zero) hu
    set w := mfderivWithin 𝓘(ℝ, ℝ) (𝓡 n) γ (Icc a 1) t 1 with hw
    set d : ℝ := derivWithin (f ∘ γ) (Icc a 1) t with hd
    have hdle : |d| ≤ √C * (f (γ t) * √(f (γ t))) * √(g.inner (γ t) w w) := by
      rw [hd, ← fderivWithin_derivWithin, ← mfderivWithin_eq_fderivWithin, hc']
      refine (Global.abs_mfderiv_le g ((hf (γ t)).mdifferentiableAt one_ne_zero) w).trans ?_
      have hin : γ t ∈ ball g x s := lt_of_le_of_lt
        ((riemannianEDist_le_pathELength (hγ.mono (Icc_subset_Icc_right (hsub ht).2)) hγ0 rfl
          (hsub ht).1).trans (pathELength_mono le_rfl (hsub ht).2)) hlen
      refine mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt (hgrad _ hin (hge t ht))).trans_eq ?_)
        (Real.sqrt_nonneg _)
      rw [Real.sqrt_mul hC, show f (γ t) ^ 3 = f (γ t) ^ 2 * f (γ t) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hpos t ht).le]
    have hy := hpos t ht
    have hsy : 0 < √(f (γ t)) := Real.sqrt_pos.2 hy
    have hder : HasDerivWithinAt ψ (-(d / (2 * √(f (γ t)))) / √(f (γ t)) ^ 2) (Icc a 1) t :=
      (((hfγ.differentiableOn one_ne_zero) t ht).hasDerivWithinAt.sqrt hy.ne').inv hsy.ne'
    rw [hder.derivWithin (uniqueDiffOn_Icc ha1 t ht), Real.enorm_eq_ofReal_abs,
      enorm_tangentSpace_eq g, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_div, abs_neg, abs_div, abs_of_pos (show 0 < 2 * √(f (γ t)) by positivity),
      abs_of_pos (show 0 < √(f (γ t)) ^ 2 by positivity), div_le_iff₀ (by positivity),
      div_le_iff₀ (by positivity)]
    refine hdle.trans_eq ?_
    rw [Real.sq_sqrt hy.le]
    ring
  have hs0 : 0 ≤ s := le_of_lt (ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hlen))
  rw [← ENNReal.ofReal_mul (by positivity), Real.enorm_eq_ofReal_abs,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hQ' : 0 < √Q := Real.sqrt_pos.2 hQ
  have hb : 2 * √Q < √(f z) := by
    rw [show 2 * √Q = √(4 * Q) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact Real.sqrt_lt_sqrt (by positivity) hbig
  have h1 : (√(f z))⁻¹ < (2 * √Q)⁻¹ := inv_strictAnti₀ (by positivity) hb
  have h2 : ψ a - ψ 1 ≤ √C / 2 * s := (le_abs_self _).trans ((abs_sub_comm _ _).trans_le hle)
  simp only [hψ, hγ1, haQ', mul_inv] at h2 h1
  have h3 : (√Q)⁻¹ * √Q = 1 := inv_mul_cancel₀ hQ'.ne'
  nlinarith

/-- The bound from above with the bound of the gradient everywhere. -/
theorem le_four_mul_of_gradInner_le (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) (hC : 0 ≤ C) (hQ : 0 < Q)
    (hgrad : ∀ y, Q ≤ f y → Global.gradInner g f f y ≤ C * f y ^ 3) (hx : f x ≤ Q)
    (hz : z ∈ ball g x s) (hs : √C * s * √Q ≤ 1) : f z ≤ 4 * Q :=
  le_four_mul_of_gradInner_le_on_ball hf hC hQ (fun y _ => hgrad y) hx hz hs

/-- **Bound from below on a ball.** If `|df|² ≤ C f³` where `f ≥ P`, and `Q ≤ f x` with `4 P < Q`,
then `Q / 4 ≤ f` at distance less than `2 / (√C √Q)` from `x`. -/
theorem div_four_le_of_gradInner_le (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 f) (hC : 0 ≤ C) {P : ℝ}
    (hP : 0 < P) (hPQ : 4 * P < Q)
    (hgrad : ∀ y, P ≤ f y → Global.gradInner g f f y ≤ C * f y ^ 3) (hx : Q ≤ f x)
    (hz : z ∈ ball g x s) (hs : √C * s * √Q ≤ 2) : Q / 4 ≤ f z := by
  by_contra! hlt
  have hs0 : 0 ≤ s := le_of_lt (ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hz))
  have hz' : x ∈ ball g z s := by
    let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    exact (riemannianEDist_comm.trans_lt hz :)
  have hm : max (f z) P < Q / 4 := max_lt hlt (by linarith)
  have hsq : 2 * √(max (f z) P) ≤ √Q := by
    rw [show √Q = √(4 * (Q / 4)) by ring_nf, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) zero_le_two
  have h := le_four_mul_of_gradInner_le hf hC (lt_max_of_lt_right hP)
    (fun y hy => hgrad y ((le_max_right _ _).trans hy)) (le_max_left _ _) hz'
    (by nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (Real.sqrt_nonneg C) hs0)])
  linarith

section

open Coord (Space)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [IsManifold (𝓡 3) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
  {ε r : ℝ} {x z : M}

/-- **The scalar curvature on a ball, from above.** With canonical neighbourhoods at scale `r`,
from `R x ≤ Q`, `Q ≥ r⁻²`, follows `R ≤ 4 Q` at distance less than `1 / (√C √Q)` from `x`. -/
theorem scal_le_four_mul_of_hasCanonicalNeighbourhoods (h : HasCanonicalNeighbourhoods g ε C r)
    (hC : 0 ≤ C) (hQ : 0 < Q) (hQr : (r ^ 2)⁻¹ ≤ Q) (hx : Global.scal g x ≤ Q)
    (hz : z ∈ ball g x s) (hs : √C * s * √Q ≤ 1) : Global.scal g z ≤ 4 * Q :=
  le_four_mul_of_gradInner_le ((Global.contMDiff_scal (g := g)).of_le (by simp)) hC hQ
    (fun y hy => (h y (hQr.trans hy)).2.1) hx hz hs

/-- **The scalar curvature on a ball, from below.** With canonical neighbourhoods at scale `r`,
from `R x ≥ Q > 4 r⁻²` follows `R ≥ Q / 4` at distance less than `2 / (√C √Q)` from `x`. -/
theorem div_four_le_scal_of_hasCanonicalNeighbourhoods (h : HasCanonicalNeighbourhoods g ε C r)
    (hC : 0 ≤ C) (hr : r ≠ 0) (hQr : 4 * (r ^ 2)⁻¹ < Q) (hx : Q ≤ Global.scal g x)
    (hz : z ∈ ball g x s) (hs : √C * s * √Q ≤ 2) : Q / 4 ≤ Global.scal g z :=
  div_four_le_of_gradInner_le ((Global.contMDiff_scal (g := g)).of_le (by simp)) hC (by positivity) hQr
    (fun y hy => (h y hy).2.1) hx hz hs

end

end Surgery

end Riemannian
