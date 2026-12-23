/-
Two discs that are removed from the torus.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.HomologyCylinder.HoledTorusModel
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Canon.Published3.Surface.OneHoledTorus

/-!
# Two discs that are removed from the torus

The model of the one-holed torus that the homology cylinders use omits a round disc in the two
angles, instead of a product of two arcs.

## Main results

* `Published3.Links.HoledTorusModel.exists_homeomorph`: a homeomorphism of the torus, homotopic to
  the identity, carries the one-holed torus onto this model.
-/

open HeegaardFloer Metric Set StandardSurface.TorusChain.Genus
open scoped Real

namespace Published3.Links.HoledTorusModel

/-- The points of the circle at distance less than `1` from `1` have angles between `-π / 3` and
`π / 3`. -/
theorem dist_one_lt_one_iff (u : Circle) : dist u 1 < 1 ↔ |(u : ℂ).arg| < π / 3 := by
  have h0 : dist u 1 = ‖(u : ℂ) - 1‖ := Complex.dist_eq u 1
  have h1 : dist u 1 ^ 2 = 2 - 2 * Real.cos |(u : ℂ).arg| := by
    have h2 := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h2
    rw [h0, Complex.sq_norm, Complex.normSq_apply, Real.cos_abs,
      Complex.cos_arg (Circle.coe_ne_zero u), Circle.norm_coe, div_one]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linarith
  rw [← sq_lt_one_iff₀ dist_nonneg, h1, ← Real.strictAntiOn_cos.lt_iff_gt
    ⟨by positivity, by linarith [Real.pi_pos]⟩ ⟨abs_nonneg _, Complex.abs_arg_le_pi _⟩,
    Real.cos_pi_div_three]
  constructor <;> intro h <;> linarith

/-- **A homeomorphism of the torus, homotopic to the identity, carries the one-holed torus onto the
model without a round disc.** -/
theorem exists_homeomorph : ∃ Φ : (Circle × Circle) ≃ₜ (Circle × Circle),
    (⟨Φ, Φ.continuous⟩ : C(Circle × Circle, Circle × Circle)).Homotopic (.id _) ∧
      Φ '' oneHoledTorus = HomologyCylinder.HoledTorus.holed := by
  have hπ := Real.pi_gt_three
  have hπ' := Real.pi_lt_d2
  let ψ : OpenPartialHomeomorph (Circle × Circle) ℂ := AngleTorus.chart (1, 1)
  have hψ : ∀ p, ψ p = ⟨(p.1 : ℂ).arg, (p.2 : ℂ).arg⟩ := fun p => by
    refine (AngleTorus.chart_apply (1, 1) p).trans ?_
    rw [AngleTorus.angleChart_apply, AngleTorus.angleChart_apply, div_one, div_one]
    exact Complex.ext (by simp) (by simp)
  have hsource : ∀ p, ‖ψ p‖ < 2 → p ∈ ψ.source := fun p hp => by
    rw [hψ] at hp
    have h1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans hp.le)).2
    have h2 := (abs_le.1 ((Complex.abs_im_le_norm _).trans hp.le)).2
    have key : ∀ u : Circle, (u : ℂ).arg ≤ 2 → u ∈ (AngleTorus.angleChart 1).source :=
      fun u hu => by
        rw [AngleTorus.mem_angleChart_source, div_one, Complex.mem_slitPlane_iff_arg]
        exact ⟨by linarith, Circle.coe_ne_zero u⟩
    exact ⟨key _ h1, key _ h2⟩
  -- the square of the angles of the disc that the one-holed torus omits
  let s : Set ℂ := Ioo (-(π / 3)) (π / 3) ×ℂ Ioo (-(π / 3)) (π / 3)
  have hs : closure s ⊆ ball 0 2 := fun z hz => by
    rw [Complex.closure_reProdIm, closure_Ioo (by linarith)] at hz
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hz
    rw [mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) zero_le_two, Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith
  have hopen : IsOpen s := isOpen_Ioo.reProdIm isOpen_Ioo
  have hconv : Convex ℝ s := ((convex_Ioo _ _).linear_preimage Complex.reLm).inter
    ((convex_Ioo _ _).linear_preimage Complex.imLm)
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv
    ⟨0, by rw [hopen.interior_eq]; exact ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩⟩
    (isBounded_ball.subset (subset_closure.trans hs))
  rw [hopen.interior_eq] at h1
  obtain ⟨Ψ, hΨ, hΨs⟩ := Jordan.exists_homeomorph_image_ball (γ := h.symm) (r := 1 / 2) (R := 2)
    (by norm_num) (by norm_num) h.symm.continuous.continuousOn h.symm.injective.injOn
    (fun z hz => by
      rw [← h2] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      rw [h.symm_apply_apply]
      exact hs hw)
  rw [← h1, show h.symm '' (h '' s) = s from h.toEquiv.symm_image_image s] at hΨs
  obtain ⟨Φ, hΦ, hΦ1, hΦ2⟩ := ψ.exists_homeomorph_homotopic_id (isCompact_closedBall 0 2)
    (convex_closedBall _ _) (fun z hz => by
      have h3 := mem_closedBall_zero_iff.1 hz
      have h4 := abs_le.1 ((Complex.abs_re_le_norm z).trans h3)
      have h5 := abs_le.1 ((Complex.abs_im_le_norm z).trans h3)
      have h6 : z.re ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
      have h7 : z.im ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
      exact ⟨h6, h7⟩) Ψ (fun z hz => hΨ z (by
        rw [mem_closedBall_zero_iff, not_le] at hz
        exact hz.le))
  have hout : ∀ p, p ∉ oneHoledTorus ↔ ψ p ∈ s := fun p => by
    rw [oneHoledTorus, notMem_compl_iff, mem_ball, Prod.dist_eq, max_lt_iff, hψ]
    exact and_congr ((dist_one_lt_one_iff _).trans abs_lt) ((dist_one_lt_one_iff _).trans abs_lt)
  have hout' : ∀ p, p ∉ HomologyCylinder.HoledTorus.holed ↔ ψ p ∈ ball 0 (1 / 2) := fun p => by
    rw [HomologyCylinder.HoledTorus.mem_holed_iff, not_not, image_disc_ball, mem_ofPred_eq,
      distSqTo_one, mem_ball_zero_iff, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), hψ,
      Complex.sq_norm, Complex.normSq_mk, StandardSurface.distSqOne, sq, sq]
    norm_num
  refine ⟨Φ, hΦ, ?_⟩
  ext p
  obtain ⟨x, rfl⟩ := Φ.surjective p
  rw [Φ.injective.mem_set_image, ← not_iff_not, hout, hout']
  by_cases hx : x ∈ ψ.source
  · rw [(hΦ1 x hx).2, ← hΨs, Ψ.injective.mem_set_image]
  · rw [hΦ2 x hx]
    refine iff_of_false (fun h3 => hx (hsource x ?_)) fun h3 => hx (hsource x ?_)
    · exact mem_ball_zero_iff.1 (hs (subset_closure h3))
    · exact (mem_ball_zero_iff.1 h3).trans (by norm_num)

end Published3.Links.HoledTorusModel
