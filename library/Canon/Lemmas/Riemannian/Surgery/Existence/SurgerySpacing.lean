/-
The time between two surgeries.
-/
import Canon.Lemmas.Riemannian.Geometrisation.FlowMonotone
import Canon.Lemmas.Riemannian.HamiltonIvey.Consequences
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# The times of surgery are `c / Θ` apart

For pinched metrics `|Ric|` is bounded by the scalar curvature, so at a maximum of `R` along a
Ricci flow `∂R/∂t ≤ 162 Θ²` while `|R| ≤ Θ`. So `R` needs the time `1 / (326 Θ)` to rise from
`Θ / 2` to `Θ`, whatever the canonical neighbourhoods.

* `Riemannian.HamiltonIvey.IsPinched.two_mul_ricNormSq_le`: the bound of the reaction.
* `Riemannian.Surgery.one_le_mul_sub_mul_threshold`: the spacing.
-/

open scoped Manifold ContDiff
open Bundle Set Function
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **The reaction of the scalar curvature of a pinched metric.** -/
theorem HamiltonIvey.IsPinched.two_mul_ricNormSq_le
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {t : ℝ} (h : IsPinched g t) (ht : 0 ≤ t) (x : M) :
    2 * Global.ricNormSq g x ≤
      18 * (2 * |Global.scal g x| + Real.exp 4) ^ 2 := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 3)) x
  have hx := mem_chart_source (EuclideanSpace ℝ (Fin 3)) x
  set R := Global.scal g x with hR
  have hK : ∀ v : TangentSpace (𝓡 3) x, v ≠ 0 → defectAt g x v ≤ |R| + Real.exp 4 := fun v hv => by
    have h1 := h.defectAt_le ht one_pos x v hv
    rw [one_mul, inv_one, show (3 : ℝ) + 1 = 4 by norm_num] at h1
    have h2 : Real.exp 4 / (1 + t) ≤ Real.exp 4 :=
      div_le_self (Real.exp_pos 4).le (by linarith)
    linarith [max_le (le_abs_self R) (abs_nonneg R)]
  have hK' := (forall_defectAt_iff g he hx (P := (· ≤ |R| + Real.exp 4))).1 hK
  obtain ⟨d, hsum, hsq, hd⟩ := exists_ricci_eigenvalues (isMetricOn_chartMetric g he)
    ((chartAt (EuclideanSpace ℝ (Fin 3)) x).map_source hx)
  rw [show Global.ricNormSq g x = _ from hsq]
  have hp : ∀ p, 2 * d p - R ≤ |R| + Real.exp 4 := fun p => by
    obtain ⟨w, hw, hw'⟩ := hd p
    rw [hR, Global.scal_eq g he hx, ← hw']
    exact hK' w hw
  rw [← Global.scal_eq g he hx, ← hR] at hsum
  rw [Fin.sum_univ_three] at hsum ⊢
  have ha := le_abs_self R
  have hb := neg_abs_le R
  have key : ∀ p, d p ^ 2 ≤ 3 * (2 * |R| + Real.exp 4) ^ 2 := fun p => by
    have hlo : -(2 * |R| + Real.exp 4) ≤ d p := by
      fin_cases p <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        linarith [hp 0, hp 1, hp 2, Real.exp_pos 4]
    have hhi : d p ≤ 2 * |R| + Real.exp 4 := by linarith [hp p, Real.exp_pos 4]
    nlinarith [mul_nonneg (sub_nonneg.2 hhi) (neg_le_iff_add_nonneg.1 hlo),
      sq_nonneg (2 * |R| + Real.exp 4)]
  linarith [key 0, key 1, key 2]

namespace Surgery

/-- **The spacing of the surgeries.** A pinched Ricci flow on `[a, b]` with `|R| ≤ Θ`, `R ≤ Θ / 2`
at `a` and `R = Θ` somewhere at `b` lasts for at least `1 / (326 Θ)`. -/
theorem one_le_mul_sub_mul_threshold [CompactSpace M]
    {g : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)} {a b Θ : ℝ} (ha : 0 ≤ a)
    (h : IsRicciFlowOn g (Icc a b)) (hpinch : ∀ t ∈ Icc a b, HamiltonIvey.IsPinched (g t) t)
    (hΘ : Real.exp 4 ≤ Θ) (hle : ∀ t ∈ Icc a b, ∀ x, Global.scal (g t) x ≤ Θ)
    (hhalf : ∀ x, Global.scal (g a) x ≤ Θ / 2) (htop : ∃ x, Global.scal (g b) x = Θ) :
    1 ≤ 326 * (b - a) * Θ := by
  obtain ⟨x, hx⟩ := htop
  obtain ⟨s, hs, -⟩ := h.nontrivial
  have hab : a ≤ b := hs.1.trans hs.2
  have hΘ0 : 0 < Θ := (Real.exp_pos 4).trans_le hΘ
  by_contra hcon
  rw [not_le] at hcon
  have hlow : ∀ t ∈ Icc a b, ∀ y, -Θ ≤ Global.scal (g t) y := fun t ht y => by
    have h1 : -3 ≤ -3 / (1 + t) := by
      rw [le_div_iff₀ (by linarith [ht.1])]
      linarith [ht.1]
    linarith [((hpinch t ht) y).1, Real.add_one_le_exp (4 : ℝ)]
  set η := Θ * (1 - 326 * (b - a) * Θ) / 2 with hη
  have hη0 : 0 < η := by
    rw [hη]
    exact div_pos (mul_pos hΘ0 (by linarith)) two_pos
  set L := 163 * Θ ^ 2 with hL
  have hkey := MaximumPrinciple.lt_of_touching (a := a) (b := b)
    (u := fun t y => -Global.scal (g t) y)
    (u' := fun t y => -(Global.lap (g t) (Global.scal (g t)) y + 2 * Global.ricNormSq (g t) y))
    (φ := fun t => -(Θ / 2 + η + L * (t - a))) (φ' := fun _ => -L)
    (continuousOn_neg.comp h.continuousOn_scal fun _ _ => mem_univ _) (by fun_prop)
    (fun t ht y => ((h.hasDerivWithinAt_scal (Ioc_subset_Icc_self ht) y).mono
      (Icc_subset_Icc_right ht.2)).neg)
    (fun t ht => ((((hasDerivAt_id t).sub_const a).const_mul L).const_add
      (Θ / 2 + η)).neg.hasDerivWithinAt.congr_deriv (by simp))
    (fun y => by
      simp only [sub_self, mul_zero, add_zero]
      linarith [hhalf y])
    (fun t ht y _ hmax => by
      have hmax' : ∀ z, Global.scal (g t) z ≤ Global.scal (g t) y := fun z => by
        linarith [hmax z]
      have hlap : Global.lap (g t) (Global.scal (g t)) y ≤ 0 :=
        (Global.pd_eq_zero_and_lap_nonpos_of_isMax (g t) (chart_mem_atlas _ y)
          (mem_chart_source _ y)
          ((Global.contDiffOn_comp_symm (chart_mem_atlas _ y)
            (Global.contMDiff_scal (g t))).of_le (WithTop.coe_le_coe.2 le_top))
          (fun z hz => by
            simp only [Function.comp_apply]
            rw [(chartAt (EuclideanSpace ℝ (Fin 3)) y).left_inv hz]) hmax').2
      have ht' := Ioc_subset_Icc_self ht
      have hric := (hpinch t ht').two_mul_ricNormSq_le (ha.trans ht'.1) y
      have habs : |Global.scal (g t) y| ≤ Θ := abs_le.2 ⟨hlow t ht' y, hle t ht' y⟩
      have hsq : (2 * |Global.scal (g t) y| + Real.exp 4) ^ 2 ≤ (3 * Θ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith [pow_pos hΘ0 2])
    (right_mem_Icc.2 hab) x
  simp only [hx] at hkey
  rw [hη, hL] at hkey
  linarith

end Surgery

end Riemannian
