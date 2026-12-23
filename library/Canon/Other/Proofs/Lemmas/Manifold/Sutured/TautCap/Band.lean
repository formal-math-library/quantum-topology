import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SheetTurn
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.TautCap.Profile

/-!
# The band about the suture of the first piece

Below height one the edge of the first piece is the torus traced by the circles of the tube at
angle `θ` and at the radius at which the squared distance of `exp θ` from one times the height is
the width. The suture is one of these circles.

## Main definitions

* `Canon.Sutured.edgeRadius`, `Canon.Sutured.bandPoint`

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_suture_angle`
* `Canon.Sutured.IsSurfaceExterior.exists_bandPoint`
-/

noncomputable section

open Set Metric Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-! ### Angles -/

theorem exp_ne_one {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) : (Circle.exp θ : ℂ) ≠ 1 := fun h => by
  have h1 := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by simp) ⟨hθ.1.le, hθ.2⟩
    ⟨le_rfl, by positivity⟩ ((Subtype.ext h : Circle.exp θ = 1).trans Circle.exp_zero.symm)
  exact hθ.1.ne' h1

theorem exists_angle {z : ℂ} (hz : ‖z‖ = 1) (h1 : z ≠ 1) :
    ∃ θ ∈ Ioo 0 (2 * π), (Circle.exp θ : ℂ) = z := by
  obtain ⟨h0, h2⟩ := sheetTurn_mem_Ioo z
  exact ⟨2 * π * sheetTurn z, ⟨by positivity, by nlinarith [two_pi_pos]⟩, exp_sheetTurn hz h1⟩

theorem two_sub_cos_pos {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π)) : 0 < 2 - 2 * cos θ := by
  rw [← normSq_exp_sub_one]
  exact Complex.normSq_pos.2 (sub_ne_zero.2 (exp_ne_one hθ))

/-- In one turn the points of squared distance more than `ε / x` from one fill an open interval. -/
theorem lt_mul_iff_mem_edgeAngle {ε x θ : ℝ} (hε : 0 < ε) (hx : 0 < x) (h : ε ≤ 4 * x)
    (hθ : θ ∈ Icc 0 (2 * π)) :
    ε < (2 - 2 * cos θ) * x ↔ θ ∈ Ioo (edgeAngle ε x) (2 * π - edgeAngle ε x) := by
  have hα := edgeAngle_mem_Icc (ε := ε) (x := x)
  have key : ε < (2 - 2 * cos θ) * x ↔ cos θ < cos (edgeAngle ε x) := by
    conv_lhs => rw [← cos_edgeAngle hε hx h, mul_lt_mul_iff_of_pos_right hx]
    constructor <;> intro <;> linarith
  rw [key, mem_Ioo]
  rcases le_total θ π with hθπ | hθπ
  · rw [strictAntiOn_cos.lt_iff_gt ⟨hθ.1, hθπ⟩ hα]
    exact ⟨fun h' => ⟨h', by linarith [hα.2]⟩, fun h' => h'.1⟩
  · rw [← cos_two_pi_sub θ,
      strictAntiOn_cos.lt_iff_gt ⟨by linarith [hθ.2], by linarith⟩ hα]
    exact ⟨fun h' => ⟨by linarith [hα.2], by linarith⟩, fun h' => by linarith [h'.2]⟩

theorem edgeAngle_strictAnti {ε x y : ℝ} (hε : 0 < ε) (hx : 0 < x) (h : ε ≤ 4 * x) (hxy : x < y) :
    edgeAngle ε y < edgeAngle ε x := by
  have hα := edgeAngle_mem_Icc (ε := ε) (x := x)
  have hG : 0 < 2 - 2 * cos (edgeAngle ε x) :=
    pos_of_mul_pos_left ((cos_edgeAngle hε hx h).ge.trans_lt' hε) hx.le
  refine ((lt_mul_iff_mem_edgeAngle hε (hx.trans hxy) (h.trans (by linarith))
    ⟨hα.1, by linarith [hα.2, pi_pos]⟩).1 ?_).1
  exact (cos_edgeAngle hε hx h).ge.trans_lt (mul_lt_mul_of_pos_left hxy hG)

/-! ### The circles of the edge -/

/-- The radius at which the height is the width over the squared distance of `exp θ` from one. -/
def edgeRadius (ε θ : ℝ) : ℝ := sqrt (1 + ε / (2 - 2 * cos θ))

theorem edgeRadius_sq {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 (2 * π)) :
    edgeRadius ε θ ^ 2 = 1 + ε / (2 - 2 * cos θ) := by
  have := two_sub_cos_pos hθ
  exact sq_sqrt (by positivity)

theorem one_lt_edgeRadius {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 (2 * π)) :
    1 < edgeRadius ε θ := by
  have := two_sub_cos_pos hθ
  exact (lt_sqrt zero_le_one).2 (by simp; positivity)

theorem edgeRadius_lt_two {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 (2 * π))
    (h : ε < 2 - 2 * cos θ) : edgeRadius ε θ < 2 := by
  have h1 : ε / (2 - 2 * cos θ) < 1 := (div_lt_one (two_sub_cos_pos hθ)).2 h
  have h2 := edgeRadius_sq hε hθ
  nlinarith [one_lt_edgeRadius hε hθ]

theorem contDiffAt_edgeRadius {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 (2 * π)) :
    ContDiffAt ℝ ∞ (edgeRadius ε) θ := by
  have := two_sub_cos_pos hθ
  exact ContDiffAt.sqrt (contDiffAt_const.add (contDiffAt_const.div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiff_cos.contDiffAt)) this.ne'))
    (ne_of_gt (by positivity))

/-- The point of the circle through the edge at angle `θ`. -/
def bandPoint (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (p : Circle × ℝ) :
    SphereThree :=
  toSphereThree (τ (p.1, (edgeRadius ε p.2 : ℂ) * Circle.exp p.2))

theorem norm_edgeRadius_mul_exp {ε θ : ℝ} (hε : 0 < ε) (hθ : θ ∈ Ioo 0 (2 * π)) :
    ‖(edgeRadius ε θ : ℂ) * Circle.exp θ‖ = edgeRadius ε θ := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    norm_of_nonneg (zero_le_one.trans (one_lt_edgeRadius hε hθ).le)]

namespace IsSurfaceExterior

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E P : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ}
  (hX : IsSurfaceExterior F τ E φ) (hε : 0 < ε) (hP : P.height = E.cutHeight φ ε)
include hX hε hP

theorem bandPoint_spec (z : Circle) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2 * π))
    (h : ε < 2 - 2 * cos θ) :
    bandPoint τ ε (z, θ) ∈ P.edge ∧ E.height (bandPoint τ ε (z, θ)) = ε / (2 - 2 * cos θ) ∧
      φ (bandPoint τ ε (z, θ)) = Circle.exp θ := by
  have hn := norm_edgeRadius_mul_exp hε hθ
  have hG := two_sub_cos_pos hθ
  have hr := one_lt_edgeRadius hε hθ
  have hn2 : ‖(edgeRadius ε θ : ℂ) * Circle.exp θ‖ < 2 :=
    hn.trans_lt (edgeRadius_lt_two hε hθ h)
  have hn1 : 1 / 2 < ‖(edgeRadius ε θ : ℂ) * Circle.exp θ‖ := by linarith
  have hH : E.height (bandPoint τ ε (z, θ)) = ε / (2 - 2 * cos θ) := by
    rw [bandPoint, hX.height_tube z _ hn2, hn, edgeRadius_sq hε hθ,
      add_sub_cancel_left]
  have hA : φ (bandPoint τ ε (z, θ)) = Circle.exp θ := by
    rw [bandPoint, hX.angle_tube z _ hn1 hn2, hn]
    exact mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 (zero_lt_one.trans hr).ne')
  refine ⟨?_, hH, hA⟩
  show P.height _ = 0
  rw [hP, Piece.cutHeight, Piece.cutGauge, hA, normSq_exp_sub_one, hH,
    mul_div_cancel₀ _ hG.ne', sub_self]

/-- Below height one the edge is made of band points. -/
theorem exists_bandPoint {x : SphereThree} (hx : x ∈ P.edge) (h1 : E.height x < 1) :
    ∃ z θ, θ ∈ Ioo 0 (2 * π) ∧ ε < 2 - 2 * cos θ ∧ bandPoint τ ε (z, θ) = x := by
  have he : Piece.cutGauge φ x * E.height x = ε :=
    sub_eq_zero.1 ((congrFun hP x).symm.trans (show P.height x = 0 from hx))
  have hpos : 0 < E.height x := pos_of_mul_pos_right (he ▸ hε) (Complex.normSq_nonneg _)
  obtain ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := not_not.1 fun h => h1.not_ge (hX.one_le_height x h)
  rw [mem_ball_zero_iff] at hw
  rw [comp_apply] at he hpos h1 ⊢
  rw [hX.height_tube z w hw] at he hpos h1
  have hw1 : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hA := hX.angle_tube z w (by linarith) hw
  have hn : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by positivity)]
  obtain ⟨θ, hθ, hexp⟩ := exists_angle hn fun h => by
    rw [Piece.cutGauge, hA, h, sub_self, map_zero, zero_mul] at he
    exact hε.ne he
  rw [Piece.cutGauge, hA, ← hexp, normSq_exp_sub_one] at he
  have hG := two_sub_cos_pos hθ
  refine ⟨z, θ, hθ, by nlinarith, ?_⟩
  have hr : edgeRadius ε θ = ‖w‖ := by
    rw [edgeRadius, ← he, mul_div_cancel_left₀ _ hG.ne', add_sub_cancel,
      sqrt_sq (norm_nonneg w)]
  rw [bandPoint, hr, hexp, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (by positivity))]

variable (hε' : ε < 1 / 300)
  (hsg : ∀ x ∈ P.edge, (0 < P.sign x ↔ 0 < E.cutSign φ x) ∧
    (P.sign x = 0 ↔ E.cutSign φ x = 0))
include hε' hsg

omit hε hP hε' hsg in
theorem cutSign_eq (x : SphereThree) :
    E.cutSign φ x = 2 * Complex.normSq (φ x - 1) - E.height x * (φ x).im := by
  rw [Piece.cutSign, Piece.cutGauge, hX.sign_eq x, mul_comm]

/-- The suture lies at one angle in the upper half, where the squared distance from one is more
than four times the width. -/
theorem exists_suture_angle {w₀ : ℂ} (h₁ : 1 < ‖w₀‖) (h₂ : ‖w₀‖ < 2)
    (hsut : P.sutures = range fun z => toSphereThree (τ (z, w₀))) :
    ∃ θ₀ ∈ Ioo 0 π, 4 * ε < 2 - 2 * cos θ₀ ∧
      2 * (2 - 2 * cos θ₀) - ε / (2 - 2 * cos θ₀) * sin θ₀ = 0 ∧
      P.sutures = range fun z => bandPoint τ ε (z, θ₀) := by
  set x := toSphereThree (τ (1, w₀))
  obtain ⟨hxe, hxs⟩ : x ∈ P.edge ∧ P.sign x = 0 := hsut.ge ⟨1, rfl⟩
  have hh : 0 < E.height x := by
    rw [hX.height_tube _ _ h₂]
    nlinarith
  have hs : 2 * Complex.normSq (φ x - 1) - E.height x * (φ x).im = 0 :=
    (hX.cutSign_eq x).symm.trans ((hsg x hxe).2.1 hxs)
  have he : Complex.normSq (φ x - 1) * E.height x = ε :=
    sub_eq_zero.1 ((congrFun hP x).symm.trans (show P.height x = 0 from hxe))
  have hn : ‖φ x‖ = 1 := hX.isSheet.norm_eq_one x hh.le
  obtain ⟨him, h4, hlt⟩ := suture_bounds hn hε hε' hh he hs
  obtain ⟨z, θ, hθ, hεθ, hb⟩ := hX.exists_bandPoint hε hP hxe (by linarith)
  obtain ⟨-, hH, hA⟩ := hX.bandPoint_spec hε hP z hθ hεθ
  rw [hb] at hH hA
  rw [hA, normSq_exp_sub_one] at h4 hs
  rw [hA, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at him
  rw [hH, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at hs
  have hπ : θ < π := by
    by_contra! hc
    have h0 := sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith) (by linarith [hθ.2])
    rw [sin_sub_pi] at h0
    linarith
  obtain ⟨-, hw⟩ := Prod.ext_iff.1 (hX.isOpenEmbedding.injective (toSphereThree_injective hb))
  exact ⟨θ, ⟨hθ.1, hπ⟩, h4, hs,
    hsut.trans (congrArg (fun w => range fun z => toSphereThree (τ (z, w))) hw.symm)⟩

end IsSurfaceExterior

end Canon.Sutured

end
