/-
The one-holed torus as a surface for marked points.
-/
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Coordinates
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Piece
import Canon.Lemmas.Surface.Marked.Closed

/-!
# The one-holed torus

The one-holed torus `BordismPresentation.OneHoledTorus.Body` is connected, its boundary is one
circle, and it is neither a sphere nor a disc: the circle of its first coordinate is a retract.
-/

open Set Metric
open scoped Manifold

noncomputable section

namespace MarkedModel

open BordismPresentation BordismPresentation.OneHoledTorus

/-- The boundary of the one-holed torus is connected. -/
theorem isConnected_boundary_oneHoledTorus : IsConnected ((𝓡∂ 2).boundary Body) :=
  image_chart_outer ▸ ((isConnected_sphere (by simp [Complex.rank_real_complex]) 0
    zero_le_two).image _ (continuousOn_chart.mono outer_subset))

/-- The point of the one-holed torus with coordinates `u` and `-1`. -/
def longitude (u : Circle) : Body :=
  ⟨(u, -1), torusEqn_eq_zero.2 ⟨u.norm_coe, by simp⟩, by
    have h := (abs_le.1 (abs_circle_re_le u)).2
    simp only [level, Complex.neg_re, Complex.one_re]
    linarith⟩

theorem continuous_longitude : Continuous longitude := by
  unfold longitude
  fun_prop

/-- A point of the one-holed torus is joined to the point with the same first coordinate `u` and
second coordinate `-1`: turn the second coordinate away from `1`. -/
theorem joined_longitude (x : Body) : Joined x (longitude (toTorus x).1) := by
  obtain ⟨h1, h2⟩ := torusEqn_eq_zero.1 x.2.1
  obtain ⟨ψ, hψ, hcos⟩ : ∃ ψ : ℝ, Complex.exp (ψ * Complex.I) = -1 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      Real.cos (Complex.arg (x : ℂ × ℂ).2 + t * (ψ - Complex.arg (x : ℂ × ℂ).2)) ≤
        (x : ℂ × ℂ).2.re := by
    set φ := Complex.arg (x : ℂ × ℂ).2 with hφ
    have hre : (x : ℂ × ℂ).2.re = Real.cos φ := by
      rw [hφ, Complex.cos_arg (by rw [← norm_ne_zero_iff, h2]; exact one_ne_zero), h2, div_one]
    have h3 := Complex.neg_pi_lt_arg (x : ℂ × ℂ).2
    have h4 := Complex.arg_le_pi (x : ℂ × ℂ).2
    rw [hre]
    rcases le_total 0 φ with h | h
    · refine ⟨Real.pi, Complex.exp_pi_mul_I, fun t ht => ?_⟩
      exact Real.cos_le_cos_of_nonneg_of_le_pi h (by nlinarith [ht.2]) (by nlinarith [ht.1])
    · refine ⟨-Real.pi, by simp [Complex.exp_neg, Complex.exp_pi_mul_I], fun t ht => ?_⟩
      rw [← Real.cos_neg φ, ← Real.cos_neg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (neg_nonneg.2 h) (by nlinarith [ht.2])
        (by nlinarith [ht.1])
  refine ⟨⟨⟨fun t => ⟨((x : ℂ × ℂ).1, Complex.exp (((Complex.arg (x : ℂ × ℂ).2 +
    t * (ψ - Complex.arg (x : ℂ × ℂ).2) : ℝ) : ℂ) * Complex.I)),
    torusEqn_eq_zero.2 ⟨h1, Complex.norm_exp_ofReal_mul_I _⟩, ?_⟩, ?_⟩, ?_, ?_⟩⟩
  · have h3 := hcos t t.2
    have h4 : 0 ≤ level x := x.2.2
    unfold level at h4 ⊢
    rw [Complex.exp_ofReal_mul_I_re]
    linarith
  · fun_prop
  · refine Subtype.ext (Prod.ext rfl ?_)
    have h3 := Complex.norm_mul_exp_arg_mul_I (x : ℂ × ℂ).2
    rw [h2] at h3
    simpa using h3
  · refine Subtype.ext (Prod.ext rfl ?_)
    simpa [longitude] using hψ

/-- The one-holed torus is connected. -/
theorem connectedSpace_oneHoledTorus : ConnectedSpace Body := by
  have : PathConnectedSpace Body := ⟨⟨longitude 1⟩, fun x y =>
    (joined_longitude x).trans (((PathConnectedSpace.joined _ _).map continuous_longitude).trans
      (joined_longitude y).symm)⟩
  infer_instance

/-- The one-holed torus is not simply connected. -/
theorem not_simplyConnectedSpace_oneHoledTorus : ¬ SimplyConnectedSpace Body := by
  intro h
  have hf : Continuous fun x : Body => (toTorus x).1 :=
    continuous_fst.comp contMDiff_toTorus.continuous
  refine Circle.not_simplyConnectedSpace (simply_connected_iff_paths_homotopic'.2
    ⟨?_, fun {x y} p q => ?_⟩)
  · infer_instance
  · exact ((SimplyConnectedSpace.paths_homotopic (p.map continuous_longitude)
      (q.map continuous_longitude)).map ⟨_, hf⟩)

/-- The one-holed torus is not a sphere. -/
theorem not_nonempty_oneHoledTorus_homeomorph_sphere :
    ¬ Nonempty (Body ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Manifold3.not_nonempty_homeomorph_sphere not_simplyConnectedSpace_oneHoledTorus

/-- The one-holed torus is not a disc. -/
theorem not_nonempty_oneHoledTorus_homeomorph_closedBall :
    ¬ Nonempty (Body ≃ₜ closedBall (0 : ℂ) 1) :=
  not_nonempty_homeomorph_closedBall not_simplyConnectedSpace_oneHoledTorus

end MarkedModel

end
