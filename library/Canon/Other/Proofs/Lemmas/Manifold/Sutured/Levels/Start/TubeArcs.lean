import Mathlib.Analysis.SpecialFunctions.Sqrt
import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.CollarExistence
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.SurfaceExterior

/-!
# The edge of the cut exterior in the tube

Near the knot the edge of the cut exterior consists, over each point of the core, of one arc. It is
parametrised by the cotangent `t` of half the angle, so that its height is `ε (1 + t²) / 4`, and
the suture function vanishes at the one `t` with `ε t (1 + t²) = 16`.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_edgeArc_eq`: the edge below a height is on the arcs.
* `Canon.Sutured.IsSurfaceExterior.cutSign_edgeArc_eq_zero_iff`: the suture on an arc.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- The unit number of angle `a` with `t = cot (a / 2)`. -/
def cotDirection (t : ℝ) : ℂ := ⟨(t ^ 2 - 1) / (1 + t ^ 2), 2 * t / (1 + t ^ 2)⟩

/-- The point of parameter `t` on the arc of the cut edge of width `ε` over a point of the
core. -/
def edgeArc (τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) (θ : Circle) (t : ℝ) :
    SphereThree :=
  toSphereThree (τ (θ, (√(1 + ε * (1 + t ^ 2) / 4) : ℝ) * cotDirection t))

theorem norm_cotDirection (t : ℝ) : ‖cotDirection t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [cotDirection]
  field_simp
  ring

theorem normSq_cotDirection_sub_one (t : ℝ) :
    Complex.normSq (cotDirection t - 1) = 4 / (1 + t ^ 2) := by
  rw [normSq_sub_one_eq (norm_cotDirection t)]
  simp only [cotDirection]
  field_simp
  ring

/-- Every unit number but one is a direction. -/
theorem exists_cotDirection_eq {u : ℂ} (hu : ‖u‖ = 1) (h1 : u ≠ 1) :
    ∃ t, cotDirection t = u := by
  have hn : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hre : 1 - u.re ≠ 0 := fun h => h1 (by
    refine Complex.ext (by rw [Complex.one_re]; linarith) ?_
    rw [Complex.one_im]
    nlinarith)
  have hden : (1 - u.re) ^ 2 + u.im ^ 2 = 2 * (1 - u.re) := by nlinarith
  have hsum : (1 - u.re) * (1 + (u.im / (1 - u.re)) ^ 2) = 2 := by
    field_simp
    linear_combination hden
  refine ⟨u.im / (1 - u.re), Complex.ext ?_ ?_⟩ <;>
    simp only [cotDirection] <;> rw [div_eq_iff (by positivity)]
  · linear_combination hsum
  · have h : u.im / (1 - u.re) * (1 - u.re) = u.im := div_mul_cancel₀ _ hre
    linear_combination (u.im / (1 - u.re)) * -hsum + (1 + (u.im / (1 - u.re)) ^ 2) * h

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {ε : ℝ} {θ : Circle} {t : ℝ}

theorem IsSurfaceExterior.continuous_edgeArc (hX : IsSurfaceExterior F τ E φ) (ε : ℝ) :
    Continuous (uncurry (edgeArc τ ε)) := by
  have hd : Continuous cotDirection :=
    (Complex.equivRealProdCLM.symm.continuous.comp
      ((((continuous_id.pow 2).sub continuous_const).div
        (continuous_const.add (continuous_id.pow 2))
        fun t => (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)).prodMk
      ((continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
        fun t => (by positivity : (1 : ℝ) + t ^ 2 ≠ 0)))).congr fun t => Complex.ext rfl rfl
  have hf : Continuous (toSphereThree ∘ τ) :=
    contMDiff_toSphereThree.continuous.comp hX.contMDiff.continuous
  exact hf.comp (continuous_fst.prodMk ((Complex.continuous_ofReal.comp (by fun_prop)).mul
    (hd.comp continuous_snd)))

/-- The radius of a point of the arcs. -/
theorem norm_edgeArc_radius (ε t : ℝ) :
    ‖((√(1 + ε * (1 + t ^ 2) / 4) : ℝ) : ℂ) * cotDirection t‖ = √(1 + ε * (1 + t ^ 2) / 4) := by
  rw [norm_mul, norm_cotDirection, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

namespace IsSurfaceExterior

variable (hX : IsSurfaceExterior F τ E φ) (hε : 0 < ε) (ht : ε * (1 + t ^ 2) ≤ 4)
include hX hε ht

/-- The height and the value of the sheet map on the arcs. -/
theorem height_edgeArc :
    E.height (edgeArc τ ε θ t) = ε * (1 + t ^ 2) / 4 ∧ φ (edgeArc τ ε θ t) = cotDirection t := by
  have hpos : 1 ≤ 1 + ε * (1 + t ^ 2) / 4 := by
    have : 0 ≤ ε * (1 + t ^ 2) := by positivity
    linarith
  have hs := Real.sq_sqrt (zero_le_one.trans hpos)
  have hn := norm_edgeArc_radius ε t
  have h1 : 1 ≤ √(1 + ε * (1 + t ^ 2) / 4) := Real.one_le_sqrt.2 hpos
  have h2 : √(1 + ε * (1 + t ^ 2) / 4) < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith
  refine ⟨?_, ?_⟩
  · rw [edgeArc, hX.height_tube _ _ (by rw [hn]; exact h2), hn, hs, add_sub_cancel_left]
  · rw [edgeArc, hX.angle_tube _ _ (by rw [hn]; linarith) (by rw [hn]; exact h2), hn,
      mul_div_cancel_left₀ _
        (by exact_mod_cast (show √(1 + ε * (1 + t ^ 2) / 4) ≠ 0 by positivity))]

/-- The arcs lie on the edge of the cut. -/
theorem cutHeight_edgeArc : E.cutHeight φ ε (edgeArc τ ε θ t) = 0 := by
  obtain ⟨h1, h2⟩ := hX.height_edgeArc hε ht (θ := θ)
  rw [Piece.cutHeight, Piece.cutGauge, h1, h2, normSq_cotDirection_sub_one]
  field_simp
  ring

/-- The suture function on the arcs. -/
theorem cutSign_edgeArc :
    E.cutSign φ (edgeArc τ ε θ t) = (16 - ε * t * (1 + t ^ 2)) / (2 * (1 + t ^ 2)) := by
  obtain ⟨h1, h2⟩ := hX.height_edgeArc hε ht (θ := θ)
  rw [Piece.cutSign, Piece.cutGauge, h1, h2, normSq_cotDirection_sub_one, hX.sign_eq]
  simp only [cotDirection]
  field_simp
  ring

/-- On an arc the suture function vanishes only at the parameter `t` with `ε t (1 + t²) = 16`. -/
theorem cutSign_edgeArc_eq_zero_iff {t₀ : ℝ} (h₀ : ε * t₀ * (1 + t₀ ^ 2) = 16) :
    E.cutSign φ (edgeArc τ ε θ t) = 0 ↔ t = t₀ := by
  rw [hX.cutSign_edgeArc hε ht, div_eq_zero_iff, or_iff_left (by positivity), sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by rw [h, h₀]⟩
  have h' : (t - t₀) * (1 + t ^ 2 + t * t₀ + t₀ ^ 2) = 0 :=
    mul_left_cancel₀ hε.ne' (by linear_combination -h - h₀)
  refine sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_right ?_)
  nlinarith [sq_nonneg (t + t₀), sq_nonneg t, sq_nonneg t₀]

end IsSurfaceExterior

/-- Below a height at most one the edge of the cut lies on the arcs. -/
theorem IsSurfaceExterior.exists_edgeArc_eq (hX : IsSurfaceExterior F τ E φ) (hε : 0 < ε)
    {c : ℝ} (hc : c ≤ 1) {x : SphereThree} (hx : E.cutHeight φ ε x = 0) (hxc : E.height x < c) :
    ∃ θ t, ε * (1 + t ^ 2) < 4 * c ∧ edgeArc τ ε θ t = x := by
  obtain ⟨⟨θ, w⟩, ⟨-, hw⟩, rfl⟩ := not_not.1 fun h =>
    (hX.one_le_height x h).not_gt (hxc.trans_le hc)
  rw [mem_ball_zero_iff] at hw
  have he : Piece.cutGauge φ (toSphereThree (τ (θ, w))) * E.height (toSphereThree (τ (θ, w))) = ε :=
    sub_eq_zero.1 hx
  have hh : 0 < E.height (toSphereThree (τ (θ, w))) :=
    pos_of_mul_pos_right (he ▸ hε) (Complex.normSq_nonneg _)
  have hheight := hX.height_tube θ w hw
  have hw1 : 1 < ‖w‖ := by nlinarith [norm_nonneg w]
  have hφ := hX.angle_tube θ w (by linarith) hw
  have hu : ‖w / (‖w‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  obtain ⟨t, ht⟩ := exists_cotDirection_eq hu fun h => by
    rw [Piece.cutGauge, hφ, h, sub_self, map_zero, zero_mul] at he
    exact hε.ne he
  rw [Piece.cutGauge, hφ, ← ht, normSq_cotDirection_sub_one] at he
  have heq : ε * (1 + t ^ 2) / 4 = ‖w‖ ^ 2 - 1 := by
    rw [← hheight, ← he]
    field_simp
  have hlt : ‖w‖ ^ 2 - 1 < c := hheight ▸ hxc
  refine ⟨θ, t, by linarith, ?_⟩
  rw [edgeArc, heq, add_sub_cancel, Real.sqrt_sq (norm_nonneg w), ht,
    mul_div_cancel₀ _ (by exact_mod_cast (show ‖w‖ ≠ 0 by linarith))]
  rfl

end Canon.Sutured

end
