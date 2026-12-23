import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeBand
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A field through both ends of an edge

A field tangent to the spheres about the origin keeps the function of the placed sphere along an
edge except in small balls about its two saddles, where that function rises outwards; in two thin
shells about their levels it is so small that it moves nothing across the balls.

## Main definitions

* `Canon.BridgeSphere.IsEdgeField`.

## Main results

* `Canon.BridgeSphere.exists_isEdgeField`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The field `w` keeps `F` on the open set `O`, which has no knot and holds the middle of the
placed edge and what is within `D` of the rest of its closure outside the two `ρ`-balls; with the
unit position it never lowers `F` where `F` rises outwards; in each shell `[l, r₁]`, `[r₂, u]` its
paths move by at most `D`. -/
structure IsEdgeField (M : Knot) (φ : AmbientIsotopy) (F : E → ℝ) (σ τ : E) (A : Set E)
    (w : E → E) (O : Set E) (ρ D l r₁ a r₂ u : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  perp : ∀ y, ⟪y, w y⟫ = 0
  isOpen : IsOpen O
  bounds : 0 < l ∧ l < ‖φ.toFun 1 σ‖ ∧ ‖φ.toFun 1 σ‖ < r₁ ∧ r₁ < a ∧ a < r₂ ∧
    r₂ < ‖φ.toFun 1 τ‖ ∧ ‖φ.toFun 1 τ‖ < u
  radius : 0 < D ∧ D ≤ ρ / 2
  exact : ∀ y ∈ O, w y = crossingField F y ∧ fderiv ℝ F y (levelGrad F y) ≠ 0 ∧
    y ∉ φ.toFun 1 '' range M.curve
  rate : ∀ y, 0 ≤ fderiv ℝ F y y → 0 ≤ fderiv ℝ F y (‖y‖⁻¹ • y + w y)
  middle : ∀ z ∈ A, ‖φ.toFun 1 z‖ ∈ Icc r₁ r₂ → φ.toFun 1 z ∈ O
  thick : ∀ z ∈ closure A, ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 σ) →
    ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 τ) → ∀ y, dist y (φ.toFun 1 z) ≤ D → y ∈ O
  far : ∀ y : E, (‖y‖ ≤ r₁ → ρ ≤ dist y (φ.toFun 1 τ)) ∧ (r₂ ≤ ‖y‖ → ρ ≤ dist y (φ.toFun 1 σ))
  balls : ∀ y, y ∈ closedBall (φ.toFun 1 σ) (4 * ρ) ∪ closedBall (φ.toFun 1 τ) (4 * ρ) →
    0 < fderiv ℝ F y y ∧ y ∉ φ.toFun 1 '' range M.curve
  others : (∃ z ∈ A, ‖φ.toFun 1 z‖ < r₁ ∧ 5 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 σ)) ∧
    ∃ z ∈ A, r₂ < ‖φ.toFun 1 z‖ ∧ 5 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 τ)
  drift : ∀ c : ℝ → E, ∀ J : Set ℝ, J = Icc l r₁ ∨ J = Icc r₂ u →
    (∀ r ∈ J, ‖c r‖ = r ∧ HasDerivAt c (r⁻¹ • c r + w (c r)) r) →
    ∀ r ∈ J, ∀ r' ∈ J, dist (c r) (c r') ≤ D

/-- A path with speed at most `B` moves by at most `B` times the time. -/
lemma dist_le_of_speed {c c' : ℝ → E} {p q B : ℝ} (hd : ∀ r ∈ Icc p q, HasDerivAt c (c' r) r)
    (hB : ∀ r ∈ Icc p q, ‖c' r‖ ≤ B) {r r' : ℝ} (hr : r ∈ Icc p q) (hr' : r' ∈ Icc p q) :
    dist (c r) (c r') ≤ B * |r - r'| := by
  rw [dist_eq_norm, ← Real.norm_eq_abs]
  exact (convex_Icc p q).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hd z hz).hasDerivWithinAt) hB hr' hr

/-- A path whose speed is `1 + B₀` on one of two adjacent intervals of lengths `a` and `b`, and
`1 + B₁` on the other, moves by at most twice `(1 + B₀) a + (1 + B₁) b`. -/
lemma dist_le_of_two_speeds {c c' : ℝ → E} {p₀ q₀ p₁ q₁ z B₀ B₁ D : ℝ}
    (hz₀ : z ∈ Icc p₀ q₀) (hz₁ : z ∈ Icc p₁ q₁)
    (hd : ∀ r, r ∈ Icc p₀ q₀ ∨ r ∈ Icc p₁ q₁ → HasDerivAt c (c' r) r)
    (h₀ : ∀ r ∈ Icc p₀ q₀, ‖c' r‖ ≤ B₀) (h₁ : ∀ r ∈ Icc p₁ q₁, ‖c' r‖ ≤ B₁)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hD₀ : B₀ * (q₀ - p₀) ≤ D / 2) (hD₁ : B₁ * (q₁ - p₁) ≤ D / 2)
    {r r' : ℝ} (hr : r ∈ Icc p₀ q₀ ∨ r ∈ Icc p₁ q₁) (hr' : r' ∈ Icc p₀ q₀ ∨ r' ∈ Icc p₁ q₁) :
    dist (c r) (c r') ≤ D := by
  have key : ∀ v, v ∈ Icc p₀ q₀ ∨ v ∈ Icc p₁ q₁ → dist (c v) (c z) ≤ D / 2 := by
    rintro v (hv | hv)
    · refine (dist_le_of_speed (fun x hx => hd x (Or.inl hx)) h₀ hv hz₀).trans
        (le_trans (mul_le_mul_of_nonneg_left ?_ hB₀) hD₀)
      exact abs_le.2 ⟨by linarith [hv.1, hz₀.2], by linarith [hv.2, hz₀.1]⟩
    · refine (dist_le_of_speed (fun x hx => hd x (Or.inr hx)) h₁ hv hz₁).trans
        (le_trans (mul_le_mul_of_nonneg_left ?_ hB₁) hD₁)
      exact abs_le.2 ⟨by linarith [hv.1, hz₁.2], by linarith [hv.2, hz₁.1]⟩
  linarith [dist_triangle (c r) (c z) (c r'), key r hr, key r' hr', dist_comm (c z) (c r')]

variable {M : Knot} {φ : AmbientIsotopy} {σ τ : E} {A : Set E} {F : E → ℝ}

/-- Near a non-degenerate end of an edge there is no knot, the height rises into the side where
`F` is positive, and its level holds another point of the closure outside a ball. -/
lemma exists_endBall (hF : ContDiff ℝ ∞ F) {p : E} (hpA : p ∈ closure A)
    (hfree : ∀ t, M.curve t ∉ closure A) (hpos : 0 < fderiv ℝ F (φ.toFun 1 p) (φ.toFun 1 p))
    (hother : ∃ z ∈ closure A, radialHeight φ z = radialHeight φ p ∧ z ≠ p) :
    ∃ ρ₀ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      (∀ y ∈ closedBall (φ.toFun 1 p) (4 * ρ),
        0 < fderiv ℝ F y y ∧ y ∉ φ.toFun 1 '' range M.curve) ∧
      ∃ z ∈ closure A, ‖φ.toFun 1 z‖ = ‖φ.toFun 1 p‖ ∧
        6 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 p) := by
  obtain ⟨z, hz, hzg, hzp⟩ := hother
  have hk : IsClosed (φ.toFun 1 '' range M.curve) :=
    ((M.1.isCompact_range_curve _).image (φ.smooth_at 1).continuous).isClosed
  have hnk : φ.toFun 1 p ∉ φ.toFun 1 '' range M.curve := by
    rintro ⟨_, ⟨t, rfl⟩, he⟩
    exact hfree t (by rwa [φ.injective_at 1 he])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id).continuous.continuousAt
      |>.eventually (lt_mem_nhds hpos)).and (hk.isOpen_compl.eventually_mem hnk))
  have hd : 0 < dist (φ.toFun 1 z) (φ.toFun 1 p) :=
    dist_pos.2 fun e => hzp (φ.injective_at 1 e)
  refine ⟨min (η / 8) (dist (φ.toFun 1 z) (φ.toFun 1 p) / 6), by positivity,
    fun ρ hρ hρle => ⟨fun y hy => hball y ?_, z, hz,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hzg, ?_⟩⟩
  · rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    linarith [hρle.trans (min_le_left _ _)]
  · linarith [hρle.trans (min_le_right (η / 8) (dist (φ.toFun 1 z) (φ.toFun 1 p) / 6))]

/-- One near a compact set in an open set where `F` is regular and no knot is, with the bound of
its product with the field. -/
lemma exists_boundedCutoff (hF : ContDiff ℝ ∞ F) {K : Set E} (hK : IsCompact K)
    (hKU : K ⊆ {y | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} ∩
      (φ.toFun 1 '' range M.curve)ᶜ) :
    ∃ (ξ : E → ℝ) (C : ℝ), ContDiff ℝ ∞ ξ ∧
      tsupport ξ ⊆ {y | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} ∩
        (φ.toFun 1 '' range M.curve)ᶜ ∧
      (∀ᶠ y in 𝓝ˢ K, ξ y = 1) ∧ (∀ y, ξ y ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ C ∧
      ∀ y, ξ y * ‖crossingField F y‖ ≤ C := by
  obtain ⟨ξ, hξ, hξc, hξs, hξ1, hξI⟩ := exists_cutoff_of_isCompact hK
    ((isOpen_levelGrad_pos hF).1.inter
      ((M.1.isCompact_range_curve _).image (φ.smooth_at 1).continuous).isClosed.isOpen_compl) hKU
  obtain ⟨C, hC⟩ := (hξc.smul_right (f' := crossingField F)).exists_bound_of_continuous
    (contDiff_smul_crossingField hF hξ (hξs.trans inter_subset_left)).continuous
  refine ⟨ξ, C, hξ, hξs, hξ1, hξI, (norm_nonneg _).trans (hC 0), fun y => ?_⟩
  have h := (norm_smul (ξ y) (crossingField F y)) ▸ hC y
  rwa [Real.norm_eq_abs, abs_of_nonneg (hξI y).1] at h

/-- Two cutoffs, the second one times a cutoff in the radius, combine to one, with a field
bounded by the sum. -/
lemma exists_combinedField (hF : ContDiff ℝ ∞ F) {ξ₀ ξ₁ lam : E → ℝ} {C₀ C₁ : ℝ}
    {U : Set E} (hU : U ⊆ {y | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)})
    (h₀ : ContDiff ℝ ∞ ξ₀) (h₁ : ContDiff ℝ ∞ ξ₁) (hl : ContDiff ℝ ∞ lam)
    (hs₀ : tsupport ξ₀ ⊆ U) (hs₁ : tsupport ξ₁ ⊆ U) (hI₀ : ∀ y, ξ₀ y ∈ Icc (0 : ℝ) 1)
    (hI₁ : ∀ y, ξ₁ y ∈ Icc (0 : ℝ) 1) (hIl : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (hC₀ : ∀ y, ξ₀ y * ‖crossingField F y‖ ≤ C₀) (hC₁ : ∀ y, ξ₁ y * ‖crossingField F y‖ ≤ C₁) :
    ∃ (w : E → E) (ξ : E → ℝ), ContDiff ℝ ∞ w ∧ (∀ y, w y = ξ y • crossingField F y) ∧
      (∀ y, ξ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y, ξ₀ y = 1 ∨ lam y = 1 ∧ ξ₁ y = 1 → ξ y = 1) ∧
      (∀ y, ξ y ≠ 0 → y ∈ U) ∧ ∀ y, ‖w y‖ ≤ C₀ + lam y * C₁ := by
  let ξ : E → ℝ := fun y => 1 - (1 - ξ₀ y) * (1 - lam y * ξ₁ y)
  have hξI : ∀ y, ξ y ∈ Icc (0 : ℝ) 1 ∧ ξ y ≤ ξ₀ y + lam y * ξ₁ y := fun y => by
    have h1 := hI₀ y
    have h2 := mul_nonneg (hIl y).1 (hI₁ y).1
    have h3 := mul_le_one₀ (hIl y).2 (hI₁ y).1 (hI₁ y).2
    have h4 : 0 ≤ (1 - ξ₀ y) * (1 - lam y * ξ₁ y) :=
      mul_nonneg (by linarith [h1.2]) (by linarith)
    have h5 : (1 - ξ₀ y) * (1 - lam y * ξ₁ y) ≤ 1 :=
      mul_le_one₀ (by linarith [h1.1]) (by linarith) (by linarith)
    refine ⟨⟨by simp only [ξ]; linarith, by simp only [ξ]; linarith⟩, ?_⟩
    simp only [ξ]
    nlinarith [mul_nonneg h1.1 h2]
  have hξne : ∀ y, ξ y ≠ 0 → y ∈ U := fun y hy => by
    by_cases h1 : ξ₀ y = 0
    · have h2 : ξ₁ y ≠ 0 := fun h0 => hy (by simp [ξ, h1, h0])
      exact hs₁ (subset_tsupport _ (mem_support.2 h2))
    · exact hs₀ (subset_tsupport _ (mem_support.2 h1))
  have hξs : tsupport ξ ⊆ {y | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} := by
    refine (closure_minimal (t := tsupport ξ₀ ∪ tsupport ξ₁) (fun y hy => ?_)
      ((isClosed_tsupport _).union (isClosed_tsupport _))).trans
      (union_subset (hs₀.trans hU) (hs₁.trans hU))
    by_contra hn
    rw [mem_union, not_or] at hn
    exact hy (by simp [ξ, image_eq_zero_of_notMem_tsupport hn.1,
      image_eq_zero_of_notMem_tsupport hn.2])
  refine ⟨fun y => ξ y • crossingField F y, ξ, contDiff_smul_crossingField hF
    (contDiff_const.sub ((contDiff_const.sub h₀).mul (contDiff_const.sub (hl.mul h₁)))) hξs,
    fun y => rfl, fun y => (hξI y).1, fun y hy => ?_, hξne, fun y => ?_⟩
  · rcases hy with h | ⟨h, h'⟩
    · simp [ξ, h]
    · simp [ξ, h, h']
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hξI y).1.1]
    calc ξ y * ‖crossingField F y‖ ≤ (ξ₀ y + lam y * ξ₁ y) * ‖crossingField F y‖ :=
          mul_le_mul_of_nonneg_right (hξI y).2 (norm_nonneg _)
      _ ≤ C₀ + lam y * C₁ := by
        nlinarith [mul_le_mul_of_nonneg_left (hC₁ y) (hIl y).1, hC₀ y]

/-- A smooth cutoff in the radius: zero off `(b, c)` and one on `[b + ν, c - ν]`. -/
lemma exists_shellCutoff {b c ν : ℝ} (hb : 0 ≤ b) (hν : 0 < ν) (hc : b + 2 * ν ≤ c) :
    ∃ lam : E → ℝ, ContDiff ℝ ∞ lam ∧ (∀ y, lam y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, ‖y‖ ≤ b ∨ c ≤ ‖y‖ → lam y = 0) ∧
      ∀ y, ‖y‖ ∈ Icc (b + ν) (c - ν) → lam y = 1 := by
  have hd1 : 0 < (b + ν) ^ 2 - b ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) hb two_ne_zero)
  have hd2 : 0 < c ^ 2 - (c - ν) ^ 2 :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  refine ⟨fun y => Real.smoothTransition ((‖y‖ ^ 2 - b ^ 2) / ((b + ν) ^ 2 - b ^ 2)) *
      Real.smoothTransition ((c ^ 2 - ‖y‖ ^ 2) / (c ^ 2 - (c - ν) ^ 2)), ?_, fun y => ?_,
    fun y hy => ?_, fun y hy => ?_⟩
  · exact (Real.smoothTransition.contDiff.comp
      (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_norm_sq ℝ)).div_const _))
  · exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  · rcases hy with hy | hy
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (pow_le_pow_left₀ (norm_nonneg _) hy 2)) hd1.le)) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (pow_le_pow_left₀ (by linarith) hy 2)) hd2.le))
  · have h1 := pow_le_pow_left₀ (show 0 ≤ b + ν by linarith) hy.1 2
    have h2 := pow_le_pow_left₀ (norm_nonneg y) hy.2 2
    simp only
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hd1).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div hd2).2 (by linarith)), one_mul]

/-- The radius of the balls about the two ends, with a cutoff that is one near the rest of the
placed closure of the edge and within `D` of it. -/
lemma exists_endRadius {o : ℝ} (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A)
    (hσj : IsJoin (radialHeight φ) σ) (hτj : IsJoin (fun x => -radialHeight φ x) τ)
    (hfree : ∀ t, M.curve t ∉ closure A) (ho : o ≠ 0) (hFdef : F = fun z => o * insideFun φ z)
    (hσp : 0 < fderiv ℝ F (φ.toFun 1 σ) (φ.toFun 1 σ))
    (hτp : 0 < fderiv ℝ F (φ.toFun 1 τ) (φ.toFun 1 τ)) :
    ∃ (ρ D C₀ : ℝ) (ξ₀ : E → ℝ) (O₀ : Set E), 0 < D ∧ D ≤ ρ / 2 ∧
      16 * ρ ≤ ‖φ.toFun 1 τ‖ - ‖φ.toFun 1 σ‖ ∧ ContDiff ℝ ∞ ξ₀ ∧
      tsupport ξ₀ ⊆ {y | y ≠ 0 ∧ 0 < fderiv ℝ F y (levelGrad F y)} ∩
        (φ.toFun 1 '' range M.curve)ᶜ ∧
      (∀ y, ξ₀ y ∈ Icc (0 : ℝ) 1) ∧ 0 ≤ C₀ ∧ (∀ y, ξ₀ y * ‖crossingField F y‖ ≤ C₀) ∧
      IsOpen O₀ ∧ (∀ y ∈ O₀, ξ₀ y = 1) ∧
      (∀ z ∈ closure A, ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 σ) →
        ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 τ) → ∀ y, dist y (φ.toFun 1 z) ≤ D → y ∈ O₀) ∧
      (∀ y, y ∈ closedBall (φ.toFun 1 σ) (4 * ρ) ∪ closedBall (φ.toFun 1 τ) (4 * ρ) →
        0 < fderiv ℝ F y y ∧ y ∉ φ.toFun 1 '' range M.curve) ∧
      (∃ z ∈ closure A, ‖φ.toFun 1 z‖ = ‖φ.toFun 1 σ‖ ∧
        6 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 σ)) ∧
      ∃ z ∈ closure A, ‖φ.toFun 1 z‖ = ‖φ.toFun 1 τ‖ ∧
        6 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 τ) := by
  have hF : ContDiff ℝ ∞ F := hFdef ▸ contDiff_const.mul (contDiff_insideFun φ)
  have hgc := (contDiff_radialHeight φ).continuous
  have hφ : Continuous (φ.toFun 1) := (φ.smooth_at 1).continuous
  obtain ⟨z₁, hz₁, hz₁g, hz₁ne⟩ := exists_ne_mem_closure_level hgc hσj
    (fun x hx => he.of_mem hx) he.isPreconnected
    (fun x hx h1 h2 => he.mem_of_mem_closure hx h1 h2) (fun x hx => he.eventually_mem hgc hx)
    he.mem_lower he.lt
  obtain ⟨z₂, hz₂, hz₂g, hz₂ne⟩ := exists_ne_mem_closure_level (c := -radialHeight φ σ)
    hgc.neg hτj
    (fun x hx => ⟨(he.of_mem hx).1, neg_lt_neg (he.of_mem hx).2.2, neg_lt_neg (he.of_mem hx).2.1⟩)
    he.isPreconnected
    (fun x hx h1 h2 => he.mem_of_mem_closure hx (neg_lt_neg_iff.1 h2) (neg_lt_neg_iff.1 h1))
    (fun x hx => he.eventually_mem hgc hx) he.mem_upper (neg_lt_neg he.lt)
  obtain ⟨ρσ, hρσ0, hρσ⟩ := exists_endBall (M := M) hF he.mem_lower hfree hσp
    ⟨z₁, hz₁, hz₁g, hz₁ne⟩
  obtain ⟨ρτ, hρτ0, hρτ⟩ := exists_endBall (M := M) hF he.mem_upper hfree hτp
    ⟨z₂, hz₂, neg_inj.1 hz₂g, hz₂ne⟩
  have hst : ‖φ.toFun 1 σ‖ < ‖φ.toFun 1 τ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) he.lt
  set ρ := min (min ρσ ρτ) ((‖φ.toFun 1 τ‖ - ‖φ.toFun 1 σ‖) / 16) with hρdef
  have hρ : 0 < ρ := lt_min (lt_min hρσ0 hρτ0) (by linarith)
  obtain ⟨hbσ, hy₁⟩ := hρσ ρ hρ ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hbτ, hy₂⟩ := hρτ ρ hρ ((min_le_left _ _).trans (min_le_right _ _))
  set K : Set E := φ.toFun 1 '' closure A \ (ball (φ.toFun 1 σ) ρ ∪ ball (φ.toFun 1 τ) ρ)
  have hK : IsCompact K := (he.isCompact_closure.image hφ).diff (isOpen_ball.union isOpen_ball)
  obtain ⟨ξ₀, C₀, hξ, hξs, hξ1, hξI, hC0, hC⟩ := exists_boundedCutoff (M := M) (φ := φ) hF hK (by
    rintro _ ⟨⟨x, hx, rfl⟩, hnot⟩
    refine ⟨hFdef ▸ fderiv_levelGrad_pos_of_notMem h.ne_zero ho (he.of_mem_closure hgc hx).1
      fun hc => ?_, ?_⟩
    · rcases he.critical_closure hgc h.injOn hx hc with rfl | rfl
      exacts [hnot (Or.inl (mem_ball_self hρ)), hnot (Or.inr (mem_ball_self hρ))]
    · rintro ⟨_, ⟨v, rfl⟩, e⟩
      exact hfree v (by rwa [φ.injective_at 1 e]))
  obtain ⟨O₀, hO₀, hKO, hO1⟩ := eventually_nhdsSet_iff_exists.1 hξ1
  obtain ⟨ε₁, hε₁, hthick⟩ := hK.exists_cthickening_subset_open hO₀ hKO
  refine ⟨ρ, min ε₁ (ρ / 2), C₀, ξ₀, O₀, lt_min hε₁ (half_pos hρ), min_le_right _ _, ?_, hξ, hξs,
    hξI, hC0, hC, hO₀, hO1, fun z hz h1 h2 y hy => ?_, fun y hy => hy.elim (hbσ y) (hbτ y), hy₁,
    hy₂⟩
  · have : ρ ≤ (‖φ.toFun 1 τ‖ - ‖φ.toFun 1 σ‖) / 16 := min_le_right _ _
    linarith
  · refine hthick (mem_cthickening_of_dist_le y (φ.toFun 1 z) ε₁ _ ⟨⟨z, hz, rfl⟩, ?_⟩
      (hy.trans (min_le_left _ _)))
    rintro (h' | h') <;> rw [Metric.mem_ball] at h' <;> linarith

/-- An edge free of the knot, with the height rising at both ends into the side where `o` times
the function of the placed sphere is positive, has a field through both. -/
theorem exists_isEdgeField {o : ℝ} (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A)
    (hσj : IsJoin (radialHeight φ) σ) (hτj : IsJoin (fun x => -radialHeight φ x) τ)
    (hfree : ∀ t, M.curve t ∉ closure A) (ho : o ≠ 0) (hFdef : F = fun z => o * insideFun φ z)
    (hσp : 0 < fderiv ℝ F (φ.toFun 1 σ) (φ.toFun 1 σ))
    (hτp : 0 < fderiv ℝ F (φ.toFun 1 τ) (φ.toFun 1 τ))
    {a : ℝ} (ha1 : ‖φ.toFun 1 σ‖ < a) (ha2 : a < ‖φ.toFun 1 τ‖) :
    ∃ w O ρ D l r₁ r₂ u, IsEdgeField M φ F σ τ A w O ρ D l r₁ a r₂ u := by
  obtain ⟨ρ, D, C₀, ξ₀, O₀, hD, hDρ, hρst, hξ₀, hξ₀s, hξ₀I, hC0, hC₀, hO₀, hO₀1, hthick, hball,
    hy₁, hy₂⟩ := exists_endRadius h he hσj hτj hfree ho hFdef hσp hτp
  have hF : ContDiff ℝ ∞ F := hFdef ▸ contDiff_const.mul (contDiff_insideFun φ)
  have hgc := (contDiff_radialHeight φ).continuous
  have hφ : Continuous (φ.toFun 1) := (φ.smooth_at 1).continuous
  set s := ‖φ.toFun 1 σ‖
  set t := ‖φ.toFun 1 τ‖
  have hs0 : 0 < s := norm_pos_iff.2 (h.ne_zero σ (norm_of_mem_sphereCritical hσj.1))
  set m := min (min ((t - s) / 16) (s / 2)) (min ((a - s) / 4) ((t - a) / 4))
  have hm : 0 < m :=
    lt_min (lt_min (by linarith) (half_pos hs0)) (lt_min (by linarith) (by linarith))
  have hm1 : m ≤ (t - s) / 16 := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ s / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ (a - s) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hm4 : m ≤ (t - a) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set δ := min (D / (4 * (1 + C₀))) m
  have hδ : 0 < δ := lt_min (by positivity) hm
  have hδD : (1 + C₀) * (2 * δ) ≤ D / 2 := by
    have h1 : δ ≤ D / (4 * (1 + C₀)) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hδm : δ ≤ m := min_le_right _ _
  -- the cutoff on the middle band
  obtain ⟨ξ₁, C₁, hξ₁, hξ₁s, hξ₁1, hξ₁I, hC10, hC₁⟩ := exists_boundedCutoff (M := M) (φ := φ) hF
    (K := φ.toFun 1 '' (closure A ∩ {x | ‖φ.toFun 1 x‖ ∈ Icc (s + δ / 2) (t - δ / 2)}))
    ((he.isCompact_closure.inter_right (isClosed_Icc.preimage hφ.norm)).image hφ) (by
    rintro _ ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    refine ⟨hFdef ▸ fderiv_levelGrad_pos_of_notMem h.ne_zero ho (he.of_mem_closure hgc hx).1
      fun hc => ?_, ?_⟩
    · rcases he.critical_closure hgc h.injOn hx hc with rfl | rfl <;> linarith
    · rintro ⟨_, ⟨v, rfl⟩, e⟩
      exact hfree v (by rwa [φ.injective_at 1 e]))
  set ν := min (δ / 2) (D / (2 * (1 + C₀ + C₁)))
  have hν : 0 < ν := lt_min (half_pos hδ) (by positivity)
  have hνD : (1 + C₀ + C₁) * ν ≤ D / 2 := by
    have h1 : ν ≤ D / (2 * (1 + C₀ + C₁)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hνδ : ν ≤ δ / 2 := min_le_left _ _
  obtain ⟨lam, hlam, hlamI, hlam0, hlam1⟩ := exists_shellCutoff (b := s + δ) (c := t - δ)
    (ν := ν / 2) (by linarith) (half_pos hν) (by linarith)
  obtain ⟨w, ξ, hw, hwξ, hξI, hξ1, hξne, hwB⟩ := exists_combinedField hF inter_subset_left
    hξ₀ hξ₁ hlam hξ₀s hξ₁s hξ₀I hξ₁I hlamI hC₀ hC₁
  have hone : ∀ y, ξ y = 1 → w y = crossingField F y ∧ fderiv ℝ F y (levelGrad F y) ≠ 0 ∧
      y ∉ φ.toFun 1 '' range M.curve := fun y hy => by
    have hU := hξne y (by rw [hy]; exact one_ne_zero)
    exact ⟨by rw [hwξ, hy, one_smul], hU.1.2.ne', hU.2⟩
  refine ⟨w, interior {y | ξ y = 1}, ρ, D, s - δ, s + δ + ν, t - δ - ν, t + δ, hw,
    fun y => by rw [hwξ, inner_smul_right, inner_crossingField, mul_zero], isOpen_interior, ?_,
    ⟨hD, hDρ⟩, fun y hy => hone y (show y ∈ {y | ξ y = 1} from interior_subset hy), fun y hy => ?_, fun z hz hzn => ?_,
    fun z hz h1 h2 y hy => mem_interior_iff_mem_nhds.2 (eventually_of_mem
      (hO₀.mem_nhds (hthick z hz h1 h2 y hy)) fun x hx => hξ1 x (Or.inl (hO₀1 x hx))),
    fun y => ⟨fun hy => ?_, fun hy => ?_⟩, hball, ⟨?_, ?_⟩, fun c J hJ hc r hr r' hr' => ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [hwξ, fderiv_add_crossingField (ξ y) (or_iff_not_imp_left.2 fun h0 => (hξne y h0).1.2.ne')]
    exact mul_nonneg (by linarith [(hξI y).2]) (div_nonneg hy (norm_nonneg y))
  · refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_nhdsSet_iff_forall.1 hξ₁1 _ (mem_image_of_mem _
        (show z ∈ closure A ∩ _ from ⟨subset_closure hz, ⟨by linarith [hzn.1],
          by linarith [hzn.2]⟩⟩)),
      continuous_norm.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
        (show s + δ + ν / 2 < ‖φ.toFun 1 z‖ by linarith [hzn.1])
        (show ‖φ.toFun 1 z‖ < t - δ - ν / 2 by linarith [hzn.2]))] with y h1 h2
    exact hξ1 y (Or.inr ⟨hlam1 y (Ioo_subset_Icc_self h2), h1⟩)
  · rw [dist_comm, dist_eq_norm]
    linarith [norm_sub_norm_le (φ.toFun 1 τ) y]
  · rw [dist_eq_norm]
    linarith [norm_sub_norm_le y (φ.toFun 1 σ)]
  · obtain ⟨z, hz, hzn, hzd⟩ := hy₁
    obtain ⟨v, ⟨hvd, hvs⟩, hvA⟩ := mem_closure_iff_nhds.1 hz _
      (inter_mem (hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by linarith : 0 < ρ)))
        (hφ.norm.continuousAt.preimage_mem_nhds (Iio_mem_nhds
          (show ‖φ.toFun 1 z‖ < s + δ + ν by rw [hzn]; linarith))))
    replace hvs : ‖φ.toFun 1 v‖ < s + δ + ν := hvs
    replace hvd : dist (φ.toFun 1 v) (φ.toFun 1 z) < ρ := hvd
    refine ⟨v, hvA, hvs, ?_⟩
    linarith [dist_triangle (φ.toFun 1 z) (φ.toFun 1 v) (φ.toFun 1 σ), hvd,
      dist_comm (φ.toFun 1 z) (φ.toFun 1 v)]
  · obtain ⟨z, hz, hzn, hzd⟩ := hy₂
    obtain ⟨v, ⟨hvd, hvs⟩, hvA⟩ := mem_closure_iff_nhds.1 hz _
      (inter_mem (hφ.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (by linarith : 0 < ρ)))
        (hφ.norm.continuousAt.preimage_mem_nhds (Ioi_mem_nhds
          (show t - δ - ν < ‖φ.toFun 1 z‖ by rw [hzn]; linarith))))
    replace hvs : t - δ - ν < ‖φ.toFun 1 v‖ := hvs
    replace hvd : dist (φ.toFun 1 v) (φ.toFun 1 z) < ρ := hvd
    refine ⟨v, hvA, hvs, ?_⟩
    linarith [dist_triangle (φ.toFun 1 z) (φ.toFun 1 v) (φ.toFun 1 τ), hvd,
      dist_comm (φ.toFun 1 z) (φ.toFun 1 v)]
  · have hsp : ∀ v ∈ J, ‖v⁻¹ • c v + w (c v)‖ ≤ 1 + C₀ + lam (c v) * C₁ := fun v hv => by
      have hv0 : 0 ≤ v := (hc v hv).1 ▸ norm_nonneg _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, (hc v hv).1, norm_inv, Real.norm_eq_abs, abs_of_nonneg hv0]
      linarith [hwB (c v), inv_mul_le_one (a := v)]
    have hfast : ∀ v ∈ J, ‖v⁻¹ • c v + w (c v)‖ ≤ 1 + C₀ + C₁ := fun v hv => by
      nlinarith [hsp v hv, (hlamI (c v)).2]
    have hslow : ∀ v ∈ J, v ≤ s + δ ∨ t - δ ≤ v → ‖v⁻¹ • c v + w (c v)‖ ≤ 1 + C₀ :=
      fun v hv hvs => by
        have h1 := hsp v hv
        rwa [hlam0 _ (by rwa [(hc v hv).1]), zero_mul, add_zero] at h1
    rcases hJ with rfl | rfl
    · have hsub : ∀ v, v ∈ Icc (s - δ) (s + δ) ∨ v ∈ Icc (s + δ) (s + δ + ν) →
          v ∈ Icc (s - δ) (s + δ + ν) := fun v hv => by
        rcases hv with hv | hv <;> constructor <;> linarith [hv.1, hv.2]
      have hin : ∀ v ∈ Icc (s - δ) (s + δ + ν),
          v ∈ Icc (s - δ) (s + δ) ∨ v ∈ Icc (s + δ) (s + δ + ν) := fun v hv =>
        (le_total v (s + δ)).imp (fun h => ⟨hv.1, h⟩) fun h => ⟨h, hv.2⟩
      exact dist_le_of_two_speeds (z := s + δ) (B₀ := 1 + C₀) (B₁ := 1 + C₀ + C₁)
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (fun v hv => (hc v (hsub v hv)).2)
        (fun v hv => hslow v (hsub v (Or.inl hv)) (Or.inl hv.2))
        (fun v hv => hfast v (hsub v (Or.inr hv))) (by linarith) (by linarith)
        (le_of_eq_of_le (by ring) hδD) (le_of_eq_of_le (by ring) hνD) (hin r hr) (hin r' hr')
    · have hsub : ∀ v, v ∈ Icc (t - δ) (t + δ) ∨ v ∈ Icc (t - δ - ν) (t - δ) →
          v ∈ Icc (t - δ - ν) (t + δ) := fun v hv => by
        rcases hv with hv | hv <;> constructor <;> linarith [hv.1, hv.2]
      have hin : ∀ v ∈ Icc (t - δ - ν) (t + δ),
          v ∈ Icc (t - δ) (t + δ) ∨ v ∈ Icc (t - δ - ν) (t - δ) := fun v hv =>
        (le_total (t - δ) v).imp (fun h => ⟨h, hv.2⟩) fun h => ⟨hv.1, h⟩
      exact dist_le_of_two_speeds (z := t - δ) (B₀ := 1 + C₀) (B₁ := 1 + C₀ + C₁)
        ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (fun v hv => (hc v (hsub v hv)).2)
        (fun v hv => hslow v (hsub v (Or.inl hv)) (Or.inr hv.1))
        (fun v hv => hfast v (hsub v (Or.inr hv))) (by linarith) (by linarith)
        (le_of_eq_of_le (by ring) hδD) (le_of_eq_of_le (by ring) hνD) (hin r hr) (hin r' hr')

end Canon.BridgeSphere

end
