/-
The holonomy along the knot of the square cut by a diagonal: its canonical lift is `-1` for
every hyperbolic structure with shear parameters and every closed curve under the knot.
-/
import Canon.Lemmas.Teichmuller.FaceLifts
import Canon.Lemmas.Teichmuller.SquareCircle
import Canon.Lemmas.Teichmuller.Umlaufsatz
import Canon.Teichmuller.Shear

/-!
# The holonomy along the knot of the square

The knot over the loop of the square cut by a diagonal (`Teichmuller.squareKnot`) lies over an
embedded circle inside one face.  Every closed curve under this knot runs once around this
circle.  For a hyperbolic structure with shear parameters the face lifts to the covering
space, so the curve lifts to a closed curve, and the developing map, which is injective on the
lifted face, turns this lift into a simple closed regular curve of the hyperbolic plane.  The
tangent of such a curve makes one full turn (`Teichmuller.IsTangentLift.eq_neg_one`), so the
canonical lift of the holonomy is `-1`, of trace `-2`, whatever the structure, the covering
space and the parametrisation.

## Main results

* `Teichmuller.squareKnot_curve`: a closed curve under the knot of the square is a simple
  closed curve with the points of the loop.
* `Teichmuller.IsHolonomyLift.eq_neg_one_of_squareKnot`: the canonical lift of the holonomy
  along such a curve is `-1`.
-/

open UpperHalfPlane Topology Set
open scoped Manifold ContDiff MatrixGroups

namespace Teichmuller

/-- A closed curve under the knot over the loop of the square is continuous, of period `1`, has
its points on the loop, and has no double point: two parameters with the same point differ by an
integer.  The knot is a single vertical band of height `2` over an embedded circle, so two
strands of a curve under it cannot pass over the same point at different heights. -/
theorem squareKnot_curve {L : Type*} {γ : ℝ → Surface.IdealRealization squareSide}
    (h : Skein.StatedTangle.IsVerticalKnot (squareKnot L) γ) :
    Continuous γ ∧ Function.Periodic γ 1 ∧ (∀ t, ∃ u, γ t = squareLoop u) ∧
      ∀ t t', γ t = γ t' → ∃ k : ℤ, t' = t + k := by
  obtain ⟨η, r, hp, hT, -⟩ := h
  have hb := hp.1.1
  have hr : 0 < |r| := abs_pos.2 (Skein.VerticalBandFamily.ne_zero hb)
  have hperη := Skein.VerticalBandFamily.periodic_height hb
  have hset : ∀ (z : Surface.IdealRealization squareSide) (x : ℝ),
      (∃ u, z = squareLoop u ∧ |x| ≤ 1) ↔ ∃ t, z = γ t ∧ |x - η t| ≤ |r| := by
    intro z x
    have h1 : (squareKnot L).1.1 =
        Skein.bandSet (fun _ : Fin 1 => Skein.verticalBand squareLoop (fun _ => 0) 1) := rfl
    have h2 := hT
    rw [h1, Skein.bandSet_verticalBand_fin_one, Skein.bandSet_verticalBand_fin_one] at h2
    have h3 := Set.ext_iff.1 h2 (z, x)
    simpa using h3
  have hrange : ∀ t, ∃ u, γ t = squareLoop u := by
    intro t
    obtain ⟨u, hu, -⟩ := (hset (γ t) (η t)).2 ⟨t, rfl, by simp⟩
    exact ⟨u, hu⟩
  have hfib : ∀ t x, |x| ≤ 1 ↔ ∃ t', γ t = γ t' ∧ |x - η t'| ≤ |r| := by
    intro t x
    obtain ⟨u, hu⟩ := hrange t
    rw [← hset]
    exact ⟨fun hx => ⟨u, hu, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
  have hsep : ∀ t t', γ t = γ t' → η t ≠ η t' → 2 * |r| < |η t - η t'| := by
    intro t t' e hne
    by_contra hle
    push Not at hle
    obtain ⟨k, hk⟩ := Skein.VerticalBandFamily.exists_int_of_curve_eq hb e hle
    apply hne
    have h4 := hperη.int_mul k t
    rw [mul_one] at h4
    rw [hk, h4]
  have hsep' : ∀ t t', γ t = γ t' → η t < η t' → η t + 2 * |r| < η t' := by
    intro t t' e hlt
    rcases lt_abs.1 (hsep t t' e hlt.ne) with h6 | h6 <;> linarith
  have hη : ∀ t, η t = 1 - |r| := by
    intro t
    have htop : η t + |r| ≤ 1 := by
      have h5 := (hfib t (η t + |r|)).2 ⟨t, rfl, by simp⟩
      exact (abs_le.1 h5).2
    have hbot : -1 ≤ η t - |r| := by
      have h5 := (hfib t (η t - |r|)).2 ⟨t, rfl, by simp⟩
      exact (abs_le.1 h5).1
    by_contra hne
    have hlt : η t + |r| < 1 := lt_of_le_of_ne htop fun h6 => hne (by linarith)
    have hε0 : 0 < min |r| (1 - (η t + |r|)) := lt_min hr (by linarith)
    have hε1 : min |r| (1 - (η t + |r|)) ≤ |r| := min_le_left _ _
    have hε2 : min |r| (1 - (η t + |r|)) ≤ 1 - (η t + |r|) := min_le_right _ _
    generalize min |r| (1 - (η t + |r|)) = ε at hε0 hε1 hε2
    obtain ⟨t₁, e₁, h₁⟩ := (hfib t (η t + |r| + ε)).1 (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_le] at h₁
    have hs₁ := hsep' t t₁ e₁ (by linarith [h₁.2])
    have hδ1 : η t₁ - η t - 2 * |r| ≤ ε := by linarith [h₁.1]
    obtain ⟨t₂, e₂, h₂⟩ := (hfib t (η t + |r| + (η t₁ - η t - 2 * |r|) / 2)).1
      (abs_le.2 ⟨by linarith, by linarith⟩)
    rw [abs_le] at h₂
    have hs₂ := hsep' t t₂ e₂ (by linarith [h₂.2])
    have hs₁₂ := hsep' t₂ t₁ (e₂.symm.trans e₁) (by linarith [h₂.1])
    linarith [h₂.2]
  refine ⟨(Skein.VerticalBandFamily.contMDiff_curve hb).continuous,
    Skein.VerticalBandFamily.periodic_curve hb, hrange, fun t t' e => ?_⟩
  exact Skein.VerticalBandFamily.exists_int_of_curve_eq hb e (by
    rw [hη t, hη t', sub_self, abs_zero]
    positivity)

/-- The barycentric coordinates, in the face `0` of the square, of the points of a continuous
map into the circle depend continuously on the parameter. -/
theorem continuous_trianglePlaneCoord {A : Type*} [TopologicalSpace A] {z : A → ℂ}
    (hz : Continuous z) (h : ∀ a, ∃ u, z a = squareCircle u) :
    Continuous fun a => trianglePlaneCoord (z a) := by
  have hx : Continuous fun a => (z a).re := Complex.continuous_re.comp hz
  have hy : Continuous fun a => (z a).im := Complex.continuous_im.comp hz
  have hs : Continuous fun a => Real.sqrt ((1 + (z a).re) * -(z a).re) :=
    Real.continuous_sqrt.comp ((continuous_const.add hx).mul hx.neg)
  have hq : ∀ a, 1 + ((z a).im - Real.sqrt ((1 + (z a).re) * -(z a).re)) ≠ 0 := by
    intro a
    obtain ⟨u, hu⟩ := h a
    rw [hu]
    obtain ⟨h1, h2, h3⟩ := squareCircle_bounds u
    have h4 : Real.sqrt ((1 + (squareCircle u : ℂ).re) * -(squareCircle u : ℂ).re) ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      nlinarith [sq_nonneg ((squareCircle u : ℂ).re + 1 / 2)]
    intro h5
    linarith
  have hd : Continuous fun a => 1 + ((z a).im - Real.sqrt ((1 + (z a).re) * -(z a).re)) :=
    continuous_const.add (hy.sub hs)
  unfold trianglePlaneCoord
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hx.neg.div hd hq
  · exact (continuous_const.add hx).div hd hq

/-- **The holonomy along the knot of the square.**  For every hyperbolic structure on the
square cut by a diagonal that has shear parameters, on any universal covering space, and for
every closed curve under the knot over the loop, the canonical lift of the holonomy along the
curve is `-1`.  The curve has a closed lift to the covering space, in a lift of the face, which the
developing map sends injectively to a simple closed curve of the hyperbolic plane. -/
theorem IsHolonomyLift.eq_neg_one_of_squareKnot {X : Type*} [TopologicalSpace X]
    {π : X → Surface.IdealRealization squareSide} {dev : X → ℍ}
    {γ : ℝ → Surface.IdealRealization squareSide} {L : Type*}
    (hK : Skein.StatedTangle.IsVerticalKnot (squareKnot L) γ) {x : Fin 5 → ℝ}
    (hx : IsShearCoordinates squareTriangulation π dev x) {M : SL(2, ℝ)}
    (hM : IsHolonomyLift π dev γ M) : M = -1 := by
  obtain ⟨hγc, hγp, hrange, hsimple⟩ := squareKnot_curve hK
  obtain ⟨⟨-, hcov, hsurj⟩, -, -, -, hfaces, -⟩ := hx
  obtain ⟨y₀, hy₀⟩ := Surface.isConnected_idealTriangle.nonempty
  obtain ⟨a, ha⟩ := hsurj (squareTriangulation.faceMap 0 ⟨y₀, hy₀⟩)
  obtain ⟨J, ⟨hJc, hJ⟩, -⟩ := exists_isFaceLift squareTriangulation hcov 0 ⟨y₀, hy₀⟩ ha
  obtain ⟨g, hg⟩ := hfaces 0 J ⟨hJc, hJ⟩
  have hdJ : Function.Injective fun y => dev (J y) := fun y y' h => hg.1 (by simp only [h])
  -- the curve in the plane of barycentric coordinates of the face `0`
  have hqc : Continuous fun t => trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ) :=
    continuous_trianglePlaneCoord
      (UpperHalfPlane.continuous_coe.comp ((continuous_squareDev 1 one_pos).comp hγc)) fun t => by
        obtain ⟨u, hu⟩ := hrange t
        exact ⟨u, by rw [hu, squareDev_squareLoop]⟩
  have hqu : ∀ t u, γ t = squareLoop u →
      trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ) = circleCurve u := by
    intro t u hu
    rw [hu, squareDev_squareLoop]
    rfl
  have hmem : ∀ t, Surface.planeToTriangle
      (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)) ∈ Surface.idealTriangle := by
    intro t
    obtain ⟨u, hu⟩ := hrange t
    rw [hqu t u hu]
    exact Surface.planeToTriangle_mem_of_pos (circleCurve_spec u).1
  have hface : ∀ t, squareTriangulation.faceMap 0
      ⟨Surface.planeToTriangle (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)), hmem t⟩ =
        γ t := by
    intro t
    obtain ⟨u, hu⟩ := hrange t
    have e : (⟨Surface.planeToTriangle (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)),
        hmem t⟩ : Surface.idealTriangle) = ⟨Surface.planeToTriangle (circleCurve u),
        Surface.planeToTriangle_mem_of_pos (circleCurve_spec u).1⟩ :=
      Subtype.ext (congrArg Surface.planeToTriangle (hqu t u hu))
    rw [e, hu, squareLoop_eq]
    rfl
  -- a closed lift of the curve, in the lifted face
  have hκ'c : Continuous fun t => J ⟨Surface.planeToTriangle
      (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)), hmem t⟩ :=
    hJc.comp ((Surface.continuous_planeToTriangle.comp hqc).subtype_mk _)
  have hκ'π : ∀ t, π (J ⟨Surface.planeToTriangle
      (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)), hmem t⟩) = γ t := fun t =>
    (hJ _).trans (hface t)
  have hκ'p : ∀ t, J ⟨Surface.planeToTriangle
      (trianglePlaneCoord (squareDev 1 one_pos (γ (t + 1)) : ℂ)), hmem (t + 1)⟩ =
      J ⟨Surface.planeToTriangle (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)), hmem t⟩ := by
    intro t
    simp only [hγp t]
  have hinj : InjOn (fun t => dev (J ⟨Surface.planeToTriangle
      (trianglePlaneCoord (squareDev 1 one_pos (γ t) : ℂ)), hmem t⟩)) (Ico 0 1) := by
    intro s hs t ht e
    have e' : γ s = γ t := by rw [← hface s, ← hface t, hdJ e]
    obtain ⟨k, hk⟩ := hsimple s t e'
    have hk0 : k = 0 := by
      have h1 : |(k : ℝ)| < 1 := by
        have h2 : (k : ℝ) = t - s := by linarith
        rw [h2, abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [hk0] at hk
    simpa using hk.symm
  exact IsHolonomyLift.eq_neg_one_of_simple_lift hM hκ'c hκ'π hκ'p hinj

end Teichmuller
