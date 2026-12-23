/-
The relative bound of the curvature at a controlled point.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.BallBack
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.GlobalBound
import Canon.Lemmas.Riemannian.Geometrisation.LongTime.ParabolicControl.Continuity
import Canon.Lemmas.Riemannian.Surgery.Existence.PathControl
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The relative bound of the curvature

Let `x` be a point of the last stage of a history whose trajectory for the time `τ₀ r²` has
canonical neighbourhoods, at every point of distance at most `2 (A + 6) r` where `R ≥ K₁ r⁻²`, and
let `R x ≤ K₁ r⁻²`.  If `r` is small against `√t` and large against the scale of surgery, then
`R ≤ K₂(A) r⁻²` on the ball of radius `A r` about `x`.

* `Riemannian.exists_path_concat`: paths are joined without gaining length or values.
* `Riemannian.Surgery.History.exists_scal_le_of_canonicalBack`: the bound.

Route: a neck joined to `x` by a path of curvature at most `Λ R z` keeps a bound of this order for
a time of order `1 / (Λ R z)`, by the control along paths, so curvature is bounded at bounded
distance (Perelman II.6.3 (c)).
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 4

namespace Riemannian

open Coord (Space)

section Concat

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (𝓡 n) ∞ M]

/-- Two paths with a common end are joined to one whose values are theirs and whose length is at
most the sum of their lengths. -/
theorem exists_path_concat
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x))
    {γ₁ γ₂ : ℝ → M} (h₁ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ₁ (Icc 0 1))
    (h₂ : ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ₂ (Icc 0 1)) (h : γ₁ 1 = γ₂ 0) :
    ∃ γ : ℝ → M, ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 γ (Icc 0 1) ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
      (∀ p, γ p ∈ γ₁ '' Icc 0 1 ∪ γ₂ '' Icc 0 1) ∧
      (letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
      Manifold.pathELength (𝓡 n) γ 0 1 ≤
        Manifold.pathELength (𝓡 n) γ₁ 0 1 + Manifold.pathELength (𝓡 n) γ₂ 0 1) := by
  let _ : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  set η : ℝ → ℝ → ℝ := fun c t => Real.smoothTransition (3 * t - c) with hη
  have hηI : ∀ c t, η c t ∈ Icc (0 : ℝ) 1 := fun c t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hηd : ∀ c, ContDiff ℝ 1 (η c) := fun c =>
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hηm : ∀ c, Monotone (η c) := fun c a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have hs : ∀ (c : ℝ) {σ : ℝ → M}, ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 σ (Icc 0 1) →
      ContMDiff 𝓘(ℝ) (𝓡 n) 1 (σ ∘ η c) := fun c σ hσ =>
    hσ.comp_contMDiff (hηd c).contMDiff (hηI c)
  have hlen : ∀ (c : ℝ) {σ : ℝ → M}, ContMDiffOn 𝓘(ℝ) (𝓡 n) 1 σ (Icc 0 1) →
      ∀ {a b : ℝ}, a ≤ b → η c a = 0 → η c b = 1 →
      Manifold.pathELength (𝓡 n) (σ ∘ η c) a b = Manifold.pathELength (𝓡 n) σ 0 1 :=
    fun c σ hσ a b hab ha hb => by
      rw [Manifold.pathELength_comp_of_monotoneOn hab ((hηm c).monotoneOn _)
        ((hηd c).differentiable one_ne_zero).differentiableOn, ha, hb]
      rw [ha, hb]
      exact hσ.mdifferentiableOn one_ne_zero
  have h10 : η 0 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h11 : η 0 (1 / 2) = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have h20 : η 2 (1 / 2) = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
  have h21 : η 2 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  set γ := piecewise (Iic (1 / 2)) (γ₁ ∘ η 0) (γ₂ ∘ η 2) with hγ
  have hglue : (γ₁ ∘ η 0) =ᶠ[𝓝 (1 / 2)] (γ₂ ∘ η 2) := by
    filter_upwards [Ioo_mem_nhds (show (1 : ℝ) / 3 < 1 / 2 by norm_num)
      (show (1 : ℝ) / 2 < 2 / 3 by norm_num)] with t ht
    rw [Function.comp_apply, Function.comp_apply, hη]
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith [ht.1]),
      Real.smoothTransition.zero_of_nonpos (by linarith [ht.2]), h]
  refine ⟨γ, (ContMDiff.piecewise_Iic (hs 0 h₁) (hs 2 h₂) hglue).contMDiffOn, ?_, ?_, fun p => ?_,
    ?_⟩
  · rw [hγ, piecewise_eq_of_mem _ _ _ (show (0 : ℝ) ∈ Iic (1 / 2) by norm_num),
      Function.comp_apply, h10]
  · rw [hγ, piecewise_eq_of_notMem _ _ _ (show (1 : ℝ) ∉ Iic (1 / 2) by norm_num),
      Function.comp_apply, h21]
  · rcases le_or_gt p (1 / 2) with hp | hp
    · refine Or.inl ⟨η 0 p, hηI 0 p, ?_⟩
      rw [hγ, piecewise_eq_of_mem _ _ _ (mem_Iic.2 hp), Function.comp_apply]
    · refine Or.inr ⟨η 2 p, hηI 2 p, ?_⟩
      rw [hγ, piecewise_eq_of_notMem _ _ _ (show p ∉ Iic (1 / 2 : ℝ) from not_le.2 hp),
        Function.comp_apply]
  · rw [← Manifold.pathELength_add (b := (1 : ℝ) / 2) (by norm_num) (by norm_num),
      ← hlen 0 h₁ (by norm_num) h10 h11, ← hlen 2 h₂ (by norm_num) h20 h21]
    refine le_of_eq (congrArg₂ (· + ·) (Manifold.pathELength_congr fun t ht => ?_)
      (Manifold.pathELength_congr_Ioo fun t ht => ?_))
    · exact piecewise_eq_of_mem _ _ _ (mem_Iic.2 ht.2)
    · exact piecewise_eq_of_notMem _ _ _ (not_le.2 ht.1)

end Concat

namespace Surgery

universe u

namespace History

/-- **The relative bound of the curvature.** Canonical neighbourhoods about the trajectory of a
point `x` with `R x ≤ K₁ r⁻²` spread the bound: `R ≤ K₂(A) r⁻²` on the ball of radius `A r`, if
`r` is small against `√t` and large against the scale of surgery. -/
theorem exists_scal_le_of_canonicalBack :
    ∃ ε₀ > 0, ∀ ε C A K₁ τ₀ : ℝ, 0 < ε → ε ≤ ε₀ → 1 ≤ C → 0 < A → 1 ≤ K₁ → 0 < τ₀ →
      ∃ rbar > 0, ∃ K₂, ∃ δ₀ > 0, ∃ θ > 0, ∀ {P : SurgeryParams}, 0 < P.δ → P.δ ≤ δ₀ → 0 < P.h →
        ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P →
        ∀ {x : S.space.carrier} {r : ℝ}, 0 < r → r ≤ rbar * √S.finish → P.h ≤ θ * r →
        Global.scal (S.metric S.finish) x ≤ K₁ / r ^ 2 →
        H.ForallBack (fun S' v z => S'.start < v →
          ∀ y ∈ ball (S'.metric v) z (2 * (A + 6) * r), K₁ / r ^ 2 ≤ Global.scal (S'.metric v) y →
            IsCanonicalAt (S'.metric v) ε C y) (S.finish - τ₀ * r ^ 2) x →
        ∀ y ∈ ball (S.metric S.finish) x (A * r),
          Global.scal (S.metric S.finish) y ≤ K₂ / r ^ 2 := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_scal_le_at_bounded_distance.{u}
  obtain ⟨ε₁, hε₁, hneck⟩ := exists_scal_le_two_mul_of_neckCentre.{u}
  obtain ⟨δ₀, hδ₀, c, hc, hold⟩ := History.exists_not_isNewAt_of_scalLEBack.{u}
  refine ⟨min ε₀ (ε₁ / 2), lt_min hε₀ (by positivity),
    fun ε C A K₁ τ₀ hε hεε hC hA hK₁ hτ₀ => ?_⟩
  set c₁ := C + (216 + 36 * Real.exp 4) with hc₁
  have hc₁0 : 1 ≤ c₁ := by linarith [Real.exp_pos 4]
  set τ : ℝ → ℝ := fun Λ => min τ₀ (1 / (4 * max Λ 1 * c₁)) with hτdef
  obtain ⟨K, hK, Φ, hbd⟩ := hmain ε C (A * √K₁) hε (hεε.trans (min_le_left _ _)) hC τ
    fun Λ => lt_min hτ₀ (by positivity)
  set rbar := √(1 / (2 * (τ₀ + |Φ| + 1))) with hrbar
  refine ⟨rbar, by positivity, K * K₁, δ₀, hδ₀, √(c / (8 * K * K₁)), by positivity,
    fun {P} hδ hδle hh {S H} h {x r} hr hrt hhr hx hcan y hy => ?_⟩
  set g₀ := S.metric S.finish with hg₀
  set Q := K₁ / r ^ 2 with hQdef
  have hQ : 0 < Q := by positivity
  have hsQ : √Q = √K₁ / r := by
    rw [hQdef, Real.sqrt_div' _ (sq_nonneg r), Real.sqrt_sq hr.le]
  have hK₁' : 1 ≤ √K₁ := Real.one_le_sqrt.2 hK₁
  have hdiv : ∀ a : ℝ, 0 ≤ a → a / √Q ≤ a * r := fun a ha => by
    rw [hsQ, div_div_eq_mul_div]
    exact div_le_self (mul_nonneg ha hr.le) hK₁'
  have hAr : (A * √K₁ + 1) / √Q ≤ (A + 1) * r := by
    rw [add_div, add_mul, hsQ, div_div_eq_mul_div]
    refine add_le_add (le_of_eq (by field_simp)) ?_
    rw [← hsQ]
    exact hdiv 1 zero_le_one
  have hfin : 0 < S.finish := by
    by_contra hle
    rw [Real.sqrt_eq_zero'.2 (not_lt.1 hle), mul_zero] at hrt
    linarith
  have hr2 : 2 * (τ₀ + |Φ| + 1) * r ^ 2 ≤ S.finish := by
    have h1 := pow_le_pow_left₀ hr.le hrt 2
    rw [mul_pow, Real.sq_sqrt hfin.le, hrbar, Real.sq_sqrt (by positivity)] at h1
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h1
    linarith
  have hτr : 0 ≤ τ₀ * r ^ 2 := by positivity
  have hΦr : 0 ≤ |Φ| * r ^ 2 := by positivity
  have hr0 : 0 < r ^ 2 := by positivity
  have hKr : 1 / r ^ 2 ≤ Q := div_le_div_of_nonneg_right hK₁ (sq_nonneg r)
  have hQt : |Φ| + 1 ≤ Q * (1 + S.finish) := by
    refine le_trans ?_ (mul_le_mul hKr (by linarith : S.finish ≤ 1 + S.finish) hfin.le hQ.le)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hnow : ∀ z ∈ ball g₀ x ((A + 1) * r), Q ≤ Global.scal g₀ z → IsCanonicalAt g₀ ε C z := by
    have h1 := hcan.last (sub_le_self _ hτr) (right_mem_Icc.2 S.start_lt_finish.le)
      S.start_lt_finish
    exact fun z hz => h1 z (ball_subset_ball (mul_le_mul_of_nonneg_right (by linarith) hr.le) hz)
  rw [mul_div_assoc]
  refine hbd h hQ hx (le_trans (by linarith [le_abs_self Φ]) hQt)
    (fun z hz hQz _ => hnow z (ball_subset_ball hAr hz) hQz) ?_ y ?_
  swap
  · rw [hsQ, div_div_eq_mul_div]
    refine ball_subset_ball (le_of_eq ?_) hy
    field_simp
  intro z _ hzn hQz Λ hΛ hΛK γ hγ hγ0 hγ1 hlen hγR w hw
  set R := Global.scal g₀ z
  have hε2 : 2 * ε ≤ ε₁ := by linarith [hεε.trans (min_le_right ε₀ (ε₁ / 2))]
  have hR : 0 < R := hQ.trans_le hQz
  have hball := fun w hw => (hneck g₀ (w := w) hε2 hzn hw).2
  let _ : RiemannianBundle (fun x : S.space.carrier => TangentSpace (𝓡 3) x) :=
    ⟨g₀.toRiemannianMetric⟩
  obtain ⟨σ, hσ0, hσ1, hσ, hσlen⟩ := Manifold.exists_lt_of_riemannianEDist_lt hw
  obtain ⟨ρ, hρ, hρ0, hρ1, hρv, hρlen⟩ := exists_path_concat g₀ hγ hσ (hγ1.trans hσ0.symm)
  set Q' := 2 * Λ * R with hQ'
  have hQ'0 : 0 < Q' := by positivity
  have hσR : ∀ p ∈ Icc (0 : ℝ) 1, Global.scal g₀ (σ p) ≤ 2 * R := fun p hp => hball _ <|
    (Manifold.riemannianEDist_le_pathELength (hσ.mono (Icc_subset_Icc_right hp.2)) hσ0 rfl
      hp.1).trans_lt ((Manifold.pathELength_mono le_rfl hp.2).trans_lt hσlen)
  have hρR : ∀ p ∈ Icc (0 : ℝ) 1, Global.scal g₀ (ρ p) ≤ Q' := fun p _ => by
    rcases hρv p with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
    · rw [← hqp]
      exact (hγR q hq).trans (by rw [hQ']; linarith [mul_pos (one_pos.trans_le hΛ) hR])
    · rw [← hqp]
      exact (hσR q hq).trans (by rw [hQ']; linarith [le_mul_of_one_le_left hR.le hΛ])
  have hsR : √Q ≤ √R := Real.sqrt_le_sqrt hQz
  have hρL : Manifold.pathELength (𝓡 3) ρ 0 1 < ENNReal.ofReal ((A + 5) * r) := by
    refine (hρlen.trans_lt (ENNReal.add_lt_add hlen hσlen)).trans_le ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 3 / √R ≤ 3 * r :=
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hQ) hsR).trans
        (hdiv 3 (by norm_num))
    linarith
  -- the time
  have hτle : τ Λ / R ≤ τ₀ * r ^ 2 := by
    refine (div_le_div_of_nonneg_right (min_le_left _ _) hR.le).trans ?_
    rw [div_le_iff₀ hR, mul_assoc]
    refine le_mul_of_one_le_right hτ₀.le ?_
    have := mul_le_mul_of_nonneg_left (hKr.trans hQz) (sq_nonneg r)
    rwa [mul_one_div_cancel (by positivity : r ^ 2 ≠ 0)] at this
  have hτ₀r : τ₀ * r ^ 2 ≤ S.finish / 2 := by linarith
  set s := S.finish - τ Λ / R with hs
  have hs0 : 0 ≤ s := by linarith
  have hτpos : 0 < τ Λ / R := div_pos (lt_min hτ₀ (by positivity)) hR
  have hQQ : Q ≤ Q' := by rw [hQ']; linarith [le_mul_of_one_le_left hR.le hΛ]
  have hQ's : 1 ≤ Q' * (1 + s) := by
    refine le_trans ?_ (mul_le_mul (hKr.trans hQQ) (by linarith : S.finish / 2 ≤ 1 + s)
      (by linarith) hQ'0.le)
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    linarith
  have hQh : 2 * Q' < c * (P.h ^ 2)⁻¹ := by
    have h1 := pow_le_pow_left₀ hh.le hhr 2
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      at h1
    rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
    have h2 : 2 * Q' * P.h ^ 2 ≤ 4 * (K * Q) * P.h ^ 2 :=
      mul_le_mul_of_nonneg_right (by rw [hQ']; linarith) (sq_nonneg _)
    have h3 : 4 * (K * Q) * P.h ^ 2 * r ^ 2 = 4 * K * K₁ * P.h ^ 2 := by
      rw [hQdef]; field_simp
    refine lt_of_mul_lt_mul_right ?_ hr0.le
    linarith [(mul_le_mul_of_nonneg_right h2 hr0.le).trans_eq h3, mul_pos hc hr0]
  have hsmall : (C + (216 + 36 * Real.exp 4)) * Q' * (S.finish - s) ≤ 1 / 2 := by
    rw [← hc₁, hs, sub_sub_cancel]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (min_le_right _ _) hR.le)
      (by positivity)).trans (le_of_eq ?_)
    rw [max_eq_left hΛ, hQ']
    field_simp
    ring
  have hrate := h.scalLEBack_of_path (C := C) (L := (A + 5) * r) (by linarith) hQ'0 hs0 hQ's
    (by linarith) hsmall hρ hρL hρR ?_
    fun p _ u _ hback => hold hδ hδle h (by positivity) hQh hback
  · refine ((hσ1 ▸ hρ1) ▸ hrate 1 (right_mem_Icc.2 zero_le_one)).mono fun t _ => ?_
    rw [hQ']
    linarith
  · intro u hu hback
    rw [hρ0.trans hγ0] at hback ⊢
    refine valueBack_mono (fun S' u' z' hz' hu' y' hy' hQy => ?_)
      ((hcan.mono_time (by linarith [hu.1] : S.finish - τ₀ * r ^ 2 ≤ u)).valueBack h
        hback.isUnscathed ⟨le_rfl, hu.2.le⟩)
    exact (hz' hu' y' (ball_subset_ball (by linarith) hy') (hQQ.trans hQy)).2.2

end History

end Surgery

end Riemannian
