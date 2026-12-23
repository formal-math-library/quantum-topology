/-
The meridian of the solid torus around the circle `w = 0` of real projective three-space bounds a
disc: the relation `(0, 1)_T + A² + A⁻² = 0` under the torus chart.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.TorusChart
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.TorusThreaded
import Canon.Lemmas.Skein.TorusCrossing
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Manifold.SphereIsometry
import Canon.Lemmas.Manifold.LeftInverse
import Canon.Lemmas.WRT.CliffordTwist

/-!
# The meridian relation in projective space

The torus chart `Skein.RP3.torusChart` maps the thickened torus onto the complement of the two
circles `w = 0` and `z = 0` of projective space.  The curve of slope `(0, 1)` of the torus, the
circle `l = 1`, is a meridian of the solid torus around `w = 0`: at a level `t` it is the circle
`m ↦ [cos θ, 0, sin θ · m⁻¹]`, which bounds the flat disc `[x₀, 0, x₂, x₃]`, `x₀ > 0`, on the side
`t → -∞`.  The vertical band over it is a flat annulus in this disc.  So for a framed link `L` of
the thickened torus, the image of `L` stacked above the meridian is the image of `L` together
with a trivial framed knot, and the induced map of skein modules kills
`x * ((0, 1)_T + A² + A⁻²)` for every `x`.

The disc is seen in the chart `Skein.RP3.discChart`: the inverse stereographic projection of
`p / 16`, turned so that the origin goes to a point of the circle `w = 0`, followed by the
projection of the sphere.  In it the meridian at the level `Skein.RP3.meridianLevel r` is the
circle of radius `16 r` of the plane `p 2 = 0`, so the band between the levels of `r = 1 / 16` and
`r = 1 / 8` is the standard flat annulus, and the standard cube stays in the open solid torus
`|w| < |z|`, away from the image of everything above the level `0`.

## Main results

* `Skein.isTrivialUnion_of_bijective_mfderiv`: a framed link together with the image of the
  standard flat annulus under a map of `ℝ³` with invertible differentials, injective on the
  standard cube, whose image of the cube misses the link, is a union with a trivial framed knot,
  whether the map preserves orientation or reverses it.
* `Skein.RP3.discChart`, `Skein.RP3.image_torusChart_meridian`: the meridian chart, and the
  meridian band as the image of the standard flat annulus.
* `Skein.RP3.map_torusChart_mul_meridian`: the meridian relation.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The reflection `(x, y, z) ↦ (x, -y, z)` is an involution. -/
theorem ballReflection_ballReflection (p : EuclideanSpace ℝ (Fin 3)) :
    ballReflection (ballReflection p) = p := by
  rw [ballReflection_apply, ballReflection_apply]
  ext k
  fin_cases k <;> simp

/-- The reflection `(x, y, z) ↦ (x, -y, z)` maps the standard cube onto itself. -/
theorem image_ballReflection_standardBall : ballReflection '' standardBall = standardBall := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ballReflection_mem_standardBall hp
  · intro p hp
    exact ⟨ballReflection p, ballReflection_mem_standardBall hp, ballReflection_ballReflection p⟩

/-- The reflection `(x, y, z) ↦ (x, -y, z)` maps the standard flat annulus into itself. -/
theorem ballReflection_mem_standardAnnulus {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ standardAnnulus) : ballReflection p ∈ standardAnnulus := by
  obtain ⟨h2, h1, h4⟩ := hp
  rw [ballReflection_apply]
  refine ⟨by simpa using h2, ?_, ?_⟩
  · simpa using h1
  · simpa using h4

/-- The reflection `(x, y, z) ↦ (x, -y, z)` maps the standard flat annulus onto itself. -/
theorem image_ballReflection_standardAnnulus :
    ballReflection '' standardAnnulus = standardAnnulus := by
  apply Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    exact ballReflection_mem_standardAnnulus hp
  · intro p hp
    exact ⟨ballReflection p, ballReflection_mem_standardAnnulus hp,
      ballReflection_ballReflection p⟩

/-- **A trivial framed knot beside a link, whatever the orientation.**  Let `φ` be a smooth map
of `ℝ³` into the oriented manifold `M` whose differential is invertible at every point and which
is injective on the standard cube.  If the image of the cube misses the framed link `L`, then `L`
together with the image of the standard flat annulus is the union of `L` with a trivial framed
knot: if `φ` reverses orientation, it becomes an oriented coordinate ball after the reflection
`(x, y, z) ↦ (x, -y, z)`, which maps the cube and the annulus onto themselves. -/
theorem isTrivialUnion_of_bijective_mfderiv {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hbij : ∀ x, Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x))
    (hinj : InjOn φ standardBall) {L L' : FramedLink I M}
    (hd : Disjoint (φ '' standardBall) (L : Set M))
    (hL' : (L' : Set M) = (L : Set M) ∪ φ '' standardAnnulus) : IsTrivialUnion o L L' := by
  have hprop : ∀ o' : Manifold.Orientation I M,
      (Manifold.Orientation.euclidean 3).PreservesAt o' φ 0 →
        (Manifold.Orientation.euclidean 3).Preserves o' φ := fun o' h x =>
    h.of_isPreconnected isPreconnected_univ (fun y _ => (hφ y).of_le (by simp))
      (fun y _ => hbij y) (mem_univ 0) (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with h | h
  · exact ⟨φ, ⟨hφ, hprop o h, hinj⟩, hd, hL'⟩
  · have hrev : (Manifold.Orientation.euclidean 3).Preserves (-o) φ := hprop (-o) h
    have hball : IsOrientedBall o (φ ∘ ballReflection) := by
      refine ⟨hφ.comp ballReflection.contDiff.contMDiff, fun x => ?_, ?_⟩
      · have hd1 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ (ballReflection x) :=
          hφ.mdifferentiableAt (by simp)
        have hd2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ballReflection x :=
          (ballReflection.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
        have h1 : (-(Manifold.Orientation.euclidean 3)).PreservesAt o φ (ballReflection x) :=
          Manifold.Orientation.preservesAt_neg_left_iff.2 (hrev _)
        exact h1.comp (preserves_neg_ballReflection x) hd1 hd2
      · intro p hp q hq hpq
        exact ballReflection.injective
          (hinj (ballReflection_mem_standardBall hp) (ballReflection_mem_standardBall hq) hpq)
    refine ⟨φ ∘ ballReflection, hball, ?_, ?_⟩
    · rw [image_comp, image_ballReflection_standardBall]
      exact hd
    · rw [image_comp, image_ballReflection_standardAnnulus]
      exact hL'

end Generic

end Skein

namespace Skein.RP3

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The permutation `0 ↦ 2, 1 ↦ 3, 2 ↦ 1, 3 ↦ 0` of the four coordinates. -/
def polePerm : Equiv.Perm (Fin 4) where
  toFun := ![2, 3, 1, 0]
  invFun := ![3, 2, 0, 1]
  left_inv := by decide
  right_inv := by decide

/-- The isometry `(y₀, y₁, y₂, y₃) ↦ (y₃, y₂, y₀, y₁)` of `ℝ⁴`: it carries the pole
`(0, 0, 0, 1)` of the stereographic projection to the point `(1, 0, 0, 0)` of the circle
`w = 0`. -/
def poleTurn : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ polePerm

/-- The isometry `Skein.RP3.poleTurn` in coordinates. -/
theorem poleTurn_apply (y : EuclideanSpace ℝ (Fin 4)) :
    poleTurn y = !₂[y 3, y 2, y 0, y 1] := by
  ext i
  fin_cases i <;> simp [poleTurn, polePerm]

/-- The unit vector of the meridian chart at the point `p` of `ℝ³`: the inverse stereographic
projection of `p / 16`, turned so that the origin goes to `(-1, 0, 0, 0)`. -/
def discVec (p : EuclideanSpace ℝ (Fin 3)) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Manifold.sphereEquiv poleTurn (Knot.stereoInv ((1 / 16 : ℝ) • p))

/-- The meridian chart of projective space: a coordinate ball around the point `[1, 0, 0, 0]`
of the circle `w = 0`, in which the plane `p 2 = 0` is the meridian disc `[x₀, 0, x₂, x₃]` of
the solid torus around that circle. -/
def discChart (p : EuclideanSpace ℝ (Fin 3)) : Space :=
  Manifold3.projectiveCover (discVec p)

/-- The squared norm of `p / 16`. -/
def discNorm (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2) / 256

/-- The squared norm of `p / 16` is not negative. -/
theorem discNorm_nonneg (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ discNorm p := by
  unfold discNorm
  positivity

/-- The unit vector of the meridian chart in coordinates: with `N = ‖p / 16‖²` it is
`(N - 1, p 2 / 8, p 0 / 8, p 1 / 8) / (N + 1)`. -/
theorem coe_discVec (p : EuclideanSpace ℝ (Fin 3)) :
    (discVec p : EuclideanSpace ℝ (Fin 4)) =
      !₂[(discNorm p - 1) / (discNorm p + 1), p 2 / 8 / (discNorm p + 1),
        p 0 / 8 / (discNorm p + 1), p 1 / 8 / (discNorm p + 1)] := by
  have hN : ‖(1 / 16 : ℝ) • p‖ ^ 2 = discNorm p := by
    rw [Knot.norm_sq_eq_sum_three]
    simp only [discNorm, PiLp.smul_apply, smul_eq_mul]
    ring
  unfold discVec
  rw [Manifold.coe_sphereEquiv, poleTurn_apply, Knot.stereoInv_apply, hN]
  ext i
  fin_cases i <;> simp <;> ring

/-- On the standard cube the squared norm of `p / 16` is at most `27 / 256`. -/
theorem discNorm_le {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    discNorm p ≤ 27 / 256 := by
  have h : ∀ k, p k ^ 2 ≤ 9 := fun k => by
    have := abs_le.1 (hp k)
    nlinarith [this.1, this.2]
  unfold discNorm
  linarith [h 0, h 1, h 2]

/-- The meridian chart is smooth. -/
theorem contMDiff_discChart : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ discChart :=
  (Manifold3.contMDiff_projectiveCover.of_le le_top).comp
    (((Manifold.contMDiff_sphereEquiv (n := 3) poleTurn).of_le le_top).comp
      (Knot.contMDiff_stereoInv.comp (contDiff_const_smul (1 / 16 : ℝ)).contMDiff))

/-- The meridian chart is injective on the standard cube. -/
theorem injOn_discChart : InjOn discChart standardBall := by
  intro p hp q hq h
  have hp1 := discNorm_le hp
  have hq1 := discNorm_le hq
  have hp0 := discNorm_nonneg p
  have hq0 := discNorm_nonneg q
  rcases Manifold3.projectiveCover_eq_iff.1 h with h1 | h1
  · have h2 : (1 / 16 : ℝ) • q = (1 / 16 : ℝ) • p :=
      Knot.stereoInv_injective ((Manifold.sphereEquiv poleTurn).injective h1)
    exact (smul_right_injective _ (by norm_num : (1 / 16 : ℝ) ≠ 0) h2).symm
  · exfalso
    have h2 := congrArg (fun y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (y : EuclideanSpace ℝ (Fin 4)) 0) h1
    simp only [coe_neg_sphere, PiLp.neg_apply, coe_discVec] at h2
    have h3 : (discNorm q - 1) / (discNorm q + 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    have h4 : (discNorm p - 1) / (discNorm p + 1) < 0 :=
      div_neg_of_neg_of_pos (by linarith) (by linarith)
    simp at h2
    linarith

/-- In the standard cube the meridian chart takes values in the open solid torus `|w| < |z|`. -/
theorem discVec_inner {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) :
    (discVec p : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (discVec p : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 <
      (discVec p : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (discVec p : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 := by
  have hp1 := discNorm_le hp
  have hp0 := discNorm_nonneg p
  have h : ∀ k, p k ^ 2 ≤ 9 := fun k => by
    have := abs_le.1 (hp k)
    nlinarith [this.1, this.2]
  have hpos : 0 < discNorm p + 1 := by linarith
  rw [coe_discVec]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  have e : ∀ u : ℝ, (u / (discNorm p + 1)) ^ 2 = u ^ 2 / (discNorm p + 1) ^ 2 :=
    fun u => div_pow _ _ _
  rw [e, e, e, e, ← add_div, ← add_div, div_lt_div_iff_of_pos_right (by positivity)]
  nlinarith [h 0, h 1, h 2, sq_nonneg (p 2 / 8)]

/-- The differential of the meridian chart is invertible at every point. -/
theorem bijective_mfderiv_discChart (p : EuclideanSpace ℝ (Fin 3)) :
    Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) discChart p) := by
  set G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => (1 / 16 : ℝ) • p
    with hG
  have hGd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G p :=
    (contDiff_const_smul (n := ∞) (1 / 16 : ℝ)).contMDiff.mdifferentiableAt (by simp)
  have hGb : Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) G p) := by
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => (1 / 16 : ℝ) • q)
        ((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p :=
      (hasFDerivAt_id p).const_smul (1 / 16 : ℝ)
    have hb : Bijective fun v : EuclideanSpace ℝ (Fin 3) => (1 / 16 : ℝ) • v :=
      ⟨smul_right_injective _ (by norm_num), fun w => ⟨(16 : ℝ) • w, by simp [smul_smul]⟩⟩
    rw [hG, hd.fderiv]
    exact hb
  have hS : MDifferentiableAt (𝓡 3) (𝓡 3) Knot.stereoInv (G p) :=
    Knot.contMDiff_stereoInv.mdifferentiableAt (by simp)
  have h1d : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Knot.stereoInv ∘ G) p :=
    hS.comp p hGd
  have h1 : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) (Knot.stereoInv ∘ G) p) := by
    rw [mfderiv_comp p hS hGd]
    exact (Knot.mfderiv_stereoInv_bijective (G p)).comp hGb
  have h2 : Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      (Manifold.sphereDiffeomorph (n := 3) poleTurn ∘ (Knot.stereoInv ∘ G)) p) :=
    Manifold.bijective_mfderiv_comp_diffeomorph (by simp) _ h1d h1
  have h2d : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3)
      (Manifold.sphereDiffeomorph (n := 3) poleTurn ∘ (Knot.stereoInv ∘ G)) p :=
    ((Manifold.sphereDiffeomorph (n := 3) poleTurn).mdifferentiable (by simp) _).comp p h1d
  have hP : MDifferentiableAt (𝓡 3) (𝓡 3) Manifold3.projectiveCover (discVec p) :=
    Manifold3.contMDiff_projectiveCover.mdifferentiableAt (by simp)
  obtain ⟨B, hB, -⟩ := Manifold3.preserves_projectiveCover (discVec p)
  have hPb : Bijective (mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (discVec p)) := by
    have : ⇑(mfderiv (𝓡 3) (𝓡 3) Manifold3.projectiveCover (discVec p)) = ⇑B :=
      funext fun v => (hB v).symm
    rw [this]
    exact B.bijective
  have h3 : discChart = Manifold3.projectiveCover ∘
      (Manifold.sphereDiffeomorph (n := 3) poleTurn ∘ (Knot.stereoInv ∘ G)) := rfl
  rw [h3, mfderiv_comp (f := Manifold.sphereDiffeomorph (n := 3) poleTurn ∘ (Knot.stereoInv ∘ G))
    p hP h2d]
  exact hPb.comp h2

/-- The real and imaginary parts of a point of the unit circle. -/
theorem circle_re_sq_add_im_sq (a : Circle) : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe a
  rw [Complex.normSq_apply] at h
  rw [sq, sq]
  exact h

/-- The unit vector over the point `[cos θ · a, sin θ · b]`. -/
theorem coe_unitize_torusVec (θ : ℝ) (a b : Circle) :
    (unitize (torusVec θ a b) : EuclideanSpace ℝ (Fin 4)) = torusVec θ a b :=
  coe_unitize_of_norm_eq_one (norm_torusVec θ a b)

/-- Above the level `0` the colatitude is larger than `π / 4`: the cosine is smaller than the
sine. -/
theorem cos_sq_angle_lt_sin_sq {t : ℝ} (ht : 0 < t) :
    Real.cos (angle t) ^ 2 < Real.sin (angle t) ^ 2 := by
  have h1 : Real.cos (2 * angle t) = -Real.sin (Real.arctan t) := by
    have : 2 * angle t = Real.arctan t + Real.pi / 2 := by
      unfold angle
      ring
    rw [this, Real.cos_add_pi_div_two]
  have h2 : Real.cos (2 * angle t) = Real.cos (angle t) ^ 2 - Real.sin (angle t) ^ 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]
    ring
  have h3 : 0 < Real.sin (Real.arctan t) := Real.sin_arctan_pos.2 ht
  linarith

/-- Above the level `0` the torus chart takes values in the open solid torus `|z| < |w|`. -/
theorem unitize_torusVec_outer {t : ℝ} (ht : 0 < t) (a b : Circle) :
    (unitize (torusVec (angle t) a b) : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (unitize (torusVec (angle t) a b) : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 <
      (unitize (torusVec (angle t) a b) : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (unitize (torusVec (angle t) a b) : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
  rw [coe_unitize_torusVec]
  have ha := circle_re_sq_add_im_sq a
  have hb := circle_re_sq_add_im_sq b
  have h := cos_sq_angle_lt_sin_sq ht
  simp only [torusVec]
  simp
  nlinarith [ha, hb, h]


/-- The level of the torus chart at which the meridian of the solid torus around the circle
`w = 0` is the circle of radius `r` of the meridian disc, in the coordinate of the inverse
stereographic projection. -/
def meridianLevel (r : ℝ) : ℝ :=
  Real.tan (4 * Real.arctan r - Real.pi / 2)

/-- The arctangent of the level of a radius `r` between `0` and `1`. -/
theorem arctan_meridianLevel {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    Real.arctan (meridianLevel r) = 4 * Real.arctan r - Real.pi / 2 := by
  unfold meridianLevel
  have ha0 : 0 < Real.arctan r := Real.arctan_pos.2 h0
  have ha1 : Real.arctan r < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono h1
  exact Real.arctan_tan (by linarith) (by linarith)

/-- At the level of the radius `r` the colatitude of the torus chart is `2 arctan r`. -/
theorem angle_meridianLevel {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    angle (meridianLevel r) = 2 * Real.arctan r := by
  unfold angle
  rw [arctan_meridianLevel h0 h1]
  ring

/-- The cosine of `2 arctan r` is `(1 - r²) / (1 + r²)`. -/
theorem cos_two_arctan (r : ℝ) : Real.cos (2 * Real.arctan r) = (1 - r ^ 2) / (1 + r ^ 2) := by
  have h : (0 : ℝ) < 1 + r ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- The sine of `2 arctan r` is `2 r / (1 + r²)`. -/
theorem sin_two_arctan (r : ℝ) : Real.sin (2 * Real.arctan r) = 2 * r / (1 + r ^ 2) := by
  have h : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have hs0 : 0 < √(1 + r ^ 2) := Real.sqrt_pos.2 h
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  field_simp
  rw [Real.sq_sqrt h.le]

/-- The point of the meridian disc at the distance `16 r` from the centre, in the direction
opposite to `b`. -/
def discPoint (r : ℝ) (b : Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(16 * r * (b : ℂ).re), -(16 * r * (b : ℂ).im), 0]

/-- The point `Skein.RP3.discPoint r b` has the norm `16 r`. -/
theorem discNorm_discPoint (r : ℝ) (b : Circle) : discNorm (discPoint r b) = r ^ 2 := by
  have hb := circle_re_sq_add_im_sq b
  unfold discNorm discPoint
  simp
  nlinarith [hb]

/-- The meridian chart on the meridian disc, in the torus chart: the circle of radius `16 r` is
the meridian `l = 1` at the level `meridianLevel r`. -/
theorem discChart_discPoint {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (b : Circle) :
    discChart (discPoint r b) = torusChart ((1, b⁻¹), meridianLevel r) := by
  have hs : circleSqrt 1 = 1 := by
    unfold circleSqrt
    simp
  unfold discChart torusChart point
  simp only [hs, one_div, inv_inv]
  rw [angle_meridianLevel h0 h1, ← Manifold3.projectiveCover_neg]
  congr 1
  apply Subtype.ext
  rw [coe_neg_sphere, coe_unitize_torusVec, coe_discVec, discNorm_discPoint]
  have h : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h' : (0 : ℝ) < r ^ 2 + 1 := by positivity
  unfold torusVec
  ext i
  fin_cases i <;> simp [discPoint, cos_two_arctan, sin_two_arctan] <;> field_simp <;> ring


/-- For a radius `r` between `0` and `1` the angle `4 arctan r - π / 2` lies between `-π / 2` and
`π / 2`, where the tangent is increasing. -/
theorem arctan_mem_of_mem_Ioo {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    4 * Real.arctan r - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have ha0 : 0 < Real.arctan r := Real.arctan_pos.2 hr.1
  have ha1 : Real.arctan r < Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_strictMono hr.2
  exact ⟨by linarith, by linarith⟩

/-- The level is an increasing function of the radius. -/
theorem strictMonoOn_meridianLevel : StrictMonoOn meridianLevel (Ioo (0 : ℝ) 1) := by
  intro r hr s hs hrs
  unfold meridianLevel
  exact Real.strictMonoOn_tan (arctan_mem_of_mem_Ioo hr) (arctan_mem_of_mem_Ioo hs)
    (by linarith [Real.arctan_strictMono hrs])

/-- The levels of the radii between `1 / 16` and `1 / 8`. -/
theorem image_meridianLevel_Icc :
    meridianLevel '' Icc (1 / 16 : ℝ) (1 / 8) =
      Icc (meridianLevel (1 / 16)) (meridianLevel (1 / 8)) := by
  have hsub : Icc (1 / 16 : ℝ) (1 / 8) ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have h16 : (1 / 16 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h8 : (1 / 8 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  apply Subset.antisymm
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨strictMonoOn_meridianLevel.monotoneOn h16 (hsub hr) hr.1,
      strictMonoOn_meridianLevel.monotoneOn (hsub hr) h8 hr.2⟩
  · intro t ht
    have hb1 := Real.neg_pi_div_two_lt_arctan t
    have hb2 := Real.arctan_lt_pi_div_two t
    have hα : Real.arctan (Real.tan (Real.pi / 8 + Real.arctan t / 4)) =
        Real.pi / 8 + Real.arctan t / 4 :=
      Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hl : meridianLevel (Real.tan (Real.pi / 8 + Real.arctan t / 4)) = t := by
      unfold meridianLevel
      rw [hα]
      have : 4 * (Real.pi / 8 + Real.arctan t / 4) - Real.pi / 2 = Real.arctan t := by ring
      rw [this, Real.tan_arctan]
    have h1 : Real.arctan (meridianLevel (1 / 16)) ≤ Real.arctan t :=
      Real.arctan_strictMono.monotone ht.1
    have h2 : Real.arctan t ≤ Real.arctan (meridianLevel (1 / 8)) :=
      Real.arctan_strictMono.monotone ht.2
    rw [arctan_meridianLevel h16.1 h16.2] at h1
    rw [arctan_meridianLevel h8.1 h8.2] at h2
    refine ⟨Real.tan (Real.pi / 8 + Real.arctan t / 4), ⟨?_, ?_⟩, hl⟩
    · rw [← Real.arctan_strictMono.le_iff_le, hα]
      linarith
    · rw [← Real.arctan_strictMono.le_iff_le, hα]
      linarith

/-- A point of the meridian disc between the radii `16 r = 1` and `16 r = 2` lies in the standard
flat annulus. -/
theorem discPoint_mem_standardAnnulus {r : ℝ} (hr : r ∈ Icc (1 / 16 : ℝ) (1 / 8)) (b : Circle) :
    discPoint r b ∈ standardAnnulus := by
  have hb := circle_re_sq_add_im_sq b
  have h1 : (1 / 16 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr.1 2
  have h2 : r ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hr.1]) hr.2 2
  have e : discPoint r b 0 * discPoint r b 0 + discPoint r b 1 * discPoint r b 1 = 256 * r ^ 2 := by
    simp only [discPoint]
    simp
    nlinarith [hb]
  refine ⟨by simp [discPoint], ?_, ?_⟩
  · rw [e]
    linarith
  · rw [e]
    linarith

/-- Every point of the standard flat annulus is a point of the meridian disc between the radii
`16 r = 1` and `16 r = 2`. -/
theorem exists_discPoint_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardAnnulus) :
    ∃ r ∈ Icc (1 / 16 : ℝ) (1 / 8), ∃ b : Circle, discPoint r b = p := by
  obtain ⟨h2, h1, h4⟩ := hp
  set ρ : ℝ := √(p 0 * p 0 + p 1 * p 1) with hρ
  have hρ2 : ρ ^ 2 = p 0 * p 0 + p 1 * p 1 := Real.sq_sqrt (by linarith)
  have hρn : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ1 : 1 ≤ ρ := by nlinarith [hρ2, hρn]
  have hρ4 : ρ ≤ 2 := by nlinarith [hρ2, hρn]
  have hρ0 : ρ ≠ 0 := by linarith
  have hnorm : ‖(⟨-(p 0 / ρ), -(p 1 / ρ)⟩ : ℂ)‖ = 1 := by
    have : ‖(⟨-(p 0 / ρ), -(p 1 / ρ)⟩ : ℂ)‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      field_simp
      nlinarith [hρ2]
    have h0 : (0 : ℝ) ≤ ‖(⟨-(p 0 / ρ), -(p 1 / ρ)⟩ : ℂ)‖ := norm_nonneg _
    nlinarith [this, h0]
  refine ⟨ρ / 16, ⟨by linarith, by linarith⟩,
    (⟨⟨-(p 0 / ρ), -(p 1 / ρ)⟩, mem_sphere_zero_iff_norm.2 hnorm⟩ : Circle), ?_⟩
  ext i
  fin_cases i
  · simp only [discPoint]
    simp
    field_simp
  · simp only [discPoint]
    simp
    field_simp
  · simp only [discPoint]
    simp
    exact h2.symm

/-- **The meridian band is a flat annulus of the meridian chart.**  The image under the torus
chart of the vertical band over the meridian `l = 1`, between the levels of the radii `1 / 16`
and `1 / 8`, is the image of the standard flat annulus under the meridian chart. -/
theorem image_torusChart_meridian :
    torusChart '' (torusCurve 0 1 ×ˢ Icc (meridianLevel (1 / 16)) (meridianLevel (1 / 8))) =
      discChart '' standardAnnulus := by
  have hsub : Icc (1 / 16 : ℝ) (1 / 8) ⊆ Ioo (0 : ℝ) 1 := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨⟨l, m⟩, t⟩, ⟨⟨z, hz⟩, ht⟩, rfl⟩
    rw [← image_meridianLevel_Icc] at ht
    obtain ⟨r, hr, rfl⟩ := ht
    have hl : l = 1 := by
      have := congrArg Prod.fst hz
      simpa using this.symm
    subst hl
    refine ⟨discPoint r m⁻¹, discPoint_mem_standardAnnulus hr _, ?_⟩
    rw [discChart_discPoint (hsub hr).1 (hsub hr).2, inv_inv]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨r, hr, b, rfl⟩ := exists_discPoint_eq hp
    refine ⟨((1, b⁻¹), meridianLevel r), ⟨⟨b⁻¹, by simp⟩, ?_⟩,
      (discChart_discPoint (hsub hr).1 (hsub hr).2 b).symm⟩
    rw [← image_meridianLevel_Icc]
    exact mem_image_of_mem _ hr


/-- The radius `1 / 8` lies at a level below `0`. -/
theorem meridianLevel_one_div_eight_nonpos : meridianLevel (1 / 8) ≤ 0 := by
  unfold meridianLevel
  have h0 : 0 < Real.arctan (1 / 8) := Real.arctan_pos.2 (by norm_num)
  have h8 : Real.arctan (1 / 8) < 1 / 8 := by
    have h := Real.lt_tan h0 (Real.arctan_lt_pi_div_two _)
    rwa [Real.tan_arctan] at h
  exact Real.tan_nonpos_of_nonpos_of_neg_pi_div_two_le (by linarith [Real.pi_gt_three])
    (by linarith [Real.pi_pos])

/-- The image of the standard cube under the meridian chart misses the image under the torus
chart of the part of the thickened torus above the level `0`. -/
theorem disjoint_discChart_torusChart {S : Set ((Circle × Circle) × ℝ)}
    (hS : ∀ q ∈ S, 0 < q.2) : Disjoint (discChart '' standardBall) (torusChart '' S) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨⟨⟨l, m⟩, t⟩, hq, hpq⟩
  have ht : 0 < t := hS _ hq
  have h1 := discVec_inner hp
  have h2 := unitize_torusVec_outer ht (circleSqrt l) (circleSqrt l / m)
  rcases Manifold3.projectiveCover_eq_iff.1 hpq with h | h
  · have e : (discVec p : EuclideanSpace ℝ (Fin 4)) =
        (unitize (torusVec (angle t) (circleSqrt l) (circleSqrt l / m)) :
          EuclideanSpace ℝ (Fin 4)) := congrArg Subtype.val h
    rw [e] at h1
    linarith
  · have e : (discVec p : EuclideanSpace ℝ (Fin 4)) =
        -(unitize (torusVec (angle t) (circleSqrt l) (circleSqrt l / m)) :
          EuclideanSpace ℝ (Fin 4)) := by
      rw [h]
      rfl
    rw [e] at h1
    simp only [PiLp.neg_apply, neg_sq] at h1
    linarith

section Meridian

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- **T2a.** A meridian of the solid torus around `w = 0`, below any link of the thickened
torus, is a trivial knot. -/
theorem map_torusChart_mul_meridian
    (x : SkeinModule (thickenedOrientation Surface.torusOrientation) R A) :
    SkeinModule.map (thickenedOrientation Surface.torusOrientation) modelOrientation R A torusChart
      (x * (torusThreaded R A (0, 1) + algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) =
      0 := by
  have hj := contMDiff_torusChart
  have hinj := injective_torusChart
  have ho := preserves_torusChart
  refine SkeinModule.induction_on (thickenedOrientation Surface.torusOrientation) R A
    (p := fun x => SkeinModule.map (thickenedOrientation Surface.torusOrientation)
      modelOrientation R A torusChart (x * (torusThreaded R A (0, 1) +
        algebraMap R _ ((A : R) ^ 2 + ((A⁻¹ : Rˣ) : R) ^ 2))) = 0)
    x (fun L => ?_) (fun x y hx hy => ?_) (fun r x hx => ?_)
  · have hcop : IsCoprime (0 : ℤ) 1 := isCoprime_one_right
    have hab : meridianLevel (1 / 16) < meridianLevel (1 / 8) :=
      strictMonoOn_meridianLevel ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    set U : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
      L.stack ∅ with hUdef
    have hU : (U : Set ((Circle × Circle) × ℝ)) =
        Prod.map id Height.up '' (L : Set ((Circle × Circle) × ℝ)) := by
      rw [hUdef, FramedLink.coe_stack, FramedLink.coe_empty, image_empty, union_empty]
    have hUpos : ∀ q ∈ (U : Set ((Circle × Circle) × ℝ)), 0 < q.2 := by
      intro q hq
      rw [hU] at hq
      obtain ⟨q', -, rfl⟩ := hq
      exact Height.up_pos _
    have hmkU : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A L =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A U :=
      (SkeinModule.mk_eq_of_isotopic _ R A (FramedLink.stack_empty_isotopic L)).symm
    set Bd : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
      FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (torusCurve 0 1 ×ˢ Icc (meridianLevel (1 / 16)) (meridianLevel (1 / 8))) with hBddef
    have hBd : (Bd : Set ((Circle × Circle) × ℝ)) =
        torusCurve 0 1 ×ˢ Icc (meridianLevel (1 / 16)) (meridianLevel (1 / 8)) :=
      coe_ofSet_torusCurve_prod_Icc hcop hab
    have hT : torusThreaded R A (0, 1) =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Bd := by
      rw [torusThreaded_of_isCoprime R A hcop]
      exact curveClass_torusCurve_eq_mk R A hcop hab hBd
    have habove : ∀ p ∈ (U : Set ((Circle × Circle) × ℝ)),
        ∀ q ∈ (Bd : Set ((Circle × Circle) × ℝ)), p.1 = q.1 → q.2 < p.2 := by
      intro p hp q hq _
      rw [hBd] at hq
      have h1 := hUpos p hp
      have h2 := hq.2.2
      linarith [meridianLevel_one_div_eight_nonpos]
    have hdisj : Disjoint (U : Set ((Circle × Circle) × ℝ)) (Bd : Set ((Circle × Circle) × ℝ)) :=
      Set.disjoint_left.2 fun p h1 h2 => lt_irrefl _ (habove p h1 p h2 rfl)
    set W : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ) :=
      U.union Bd with hWdef
    have hW : (W : Set ((Circle × Circle) × ℝ)) =
        (U : Set ((Circle × Circle) × ℝ)) ∪ (Bd : Set ((Circle × Circle) × ℝ)) :=
      FramedLink.coe_union hdisj
    have hmul : SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A U *
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A Bd =
        SkeinModule.mk (thickenedOrientation Surface.torusOrientation) R A W :=
      SkeinAlgebra.mk_mul_mk_of_above Surface.torusOrientation R A habove hW
    have hK : ((U.map torusChart : FramedLink (𝓡 3) Space) : Set Space) =
        torusChart '' (U : Set ((Circle × Circle) × ℝ)) := FramedLink.coe_map hj hinj ho U
    have hK' : ((W.map torusChart : FramedLink (𝓡 3) Space) : Set Space) =
        ((U.map torusChart : FramedLink (𝓡 3) Space) : Set Space) ∪
          discChart '' standardAnnulus := by
      rw [FramedLink.coe_map hj hinj ho W, hW, image_union, hBd, image_torusChart_meridian, hK]
    have htriv : IsTrivialUnion modelOrientation (U.map torusChart : FramedLink (𝓡 3) Space)
        (W.map torusChart) :=
      isTrivialUnion_of_bijective_mfderiv contMDiff_discChart bijective_mfderiv_discChart
        injOn_discChart (by rw [hK]; exact disjoint_discChart_torusChart hUpos) hK'
    rw [hmkU, hT, mul_add, hmul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_add,
      map_smul, SkeinModule.map_mk hj hinj ho, SkeinModule.map_mk hj hinj ho,
      SkeinModule.mk_trivialUnion modelOrientation R A htriv, sq, sq, neg_add_cancel]
  · rw [add_mul, map_add, hx, hy, add_zero]
  · refine (congrArg _ (Algebra.smul_mul_assoc
      (A := SkeinModule (thickenedOrientation Surface.torusOrientation) R A) r x _)).trans ?_
    rw [map_smul, hx, smul_zero]

end Meridian

end Skein.RP3
