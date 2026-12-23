/-
The Poincaré sphere `Σ(2, 3, 5)` as surgery on the left-handed trefoil.
-/
import Canon.Lemmas.FloerTheory.PoincareTopology.Proofs.Tube
import Canon.Lemmas.GukovManolescu.TorusPlumbing.Base
import Canon.Lemmas.Kirby.ClosureSurgery
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.TraceManifold
import Canon.Lemmas.Knot.NestedTorusCurves
import Canon.Lemmas.Knot.TrefoilTorusKnot
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold3.Brieskorn
import Canon.Lemmas.Manifold3.TorusKnotSurgery.SumTube
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SurgeryDiffeomorph

/-!
# The Poincaré sphere as surgery on the left-handed trefoil

The Brieskorn manifold `Σ(2, 3, 5)` is surgery on the key chain: on the two axes of the 3-sphere
and on a circle beside the second axis, with the coefficients `1 / 2`, `3` and `5`.  The surgery on
the two axes alone gives the 3-sphere back, by a linear change `(φ, ψ) ↦ (2 ψ - φ, φ - 3 ψ)` of the
angles of the two coordinates.  It carries the third circle to the torus knot `T(-3, 2)`, the
left-handed trefoil, and its solid torus to one with framing `-6`, so that the third coefficient
becomes the framing `-6 + 5 = -1`.

## Main results

* `WRT.PoincareSphere.isSurgeryMap_axisMap`: the surgery on the two axes.
* `WRT.PoincareSphere.exists_trefoil_tube`: the third circle becomes the trefoil.
* `WRT.PoincareSphere.isSurgery_leftTrefoil_iff`: the surgery on the left-handed trefoil with
  framing `-1` is `Σ(2, 3, 5)`.
-/

open scoped Manifold ContDiff
open Metric Module Set Manifold3 Manifold3.UnknotSurgery Knot.SphereTube Plumbing.TorusModel

noncomputable section

namespace WRT.PoincareSphere

/-- The change of the two angles that undoes the surgery on the two axes. -/
def axisMap : S3 → S3 := angleMap (-2) 1 1 2

/-- The matrix of the change of angles has determinant one. -/
theorem axisMap_det : (1 : ℤ) * 1 + 2 * (-2) + 1 = -2 * 1 := by norm_num

/-- The change of angles in coordinates. -/
theorem axisMap_coords {x : S3} {r ρ φ ψ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hz : zS x = r * Complex.exp (φ * Complex.I)) (hw : wS x = ρ * Complex.exp (ψ * Complex.I)) :
    zS (axisMap x) = r * Complex.exp ((2 * ψ - φ : ℝ) * Complex.I) ∧
      wS (axisMap x) = ρ * Complex.exp ((φ - 3 * ψ : ℝ) * Complex.I) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hx : x = tubeMap 0 (φ, Complex.exp ((Real.log (ρ / r) : ℝ) + (ψ : ℂ) * Complex.I)) := by
    refine eq_tubeMap_of_coords hr hz (hw.trans ?_)
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity)]
    push_cast
    field_simp
  have hn := norm_zS_tubeMap 0 (φ, Complex.exp ((Real.log (ρ / r) : ℝ) + (ψ : ℂ) * Complex.I))
  rw [← hx, hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at hn
  have hrho : ∀ t θ : ℝ, rho (t, Complex.exp ((Real.log (ρ / r) : ℝ) + (θ : ℂ) * Complex.I)) =
      rho (φ, Complex.exp ((Real.log (ρ / r) : ℝ) + (ψ : ℂ) * Complex.I)) := fun t θ => by
    simp [rho, Complex.norm_exp]
  rw [hx, axisMap, angleMap_exp, zS_tubeMap, wS_tubeMap, hrho, ← hn]
  constructor
  · congr 3
    push_cast
    ring
  · rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by positivity), Int.cast_zero,
      zero_mul, zero_mul, Complex.exp_zero, one_mul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_div_cancel₀ _ hr.ne']
    congr 3
    push_cast
    ring

/-- The coordinates of the sphere along the pants. -/
theorem coords_sphereCoord {t : ℝ} {v : ℂ} (hv : ‖v‖ < 4) :
    zS (KeyChain.sphereCoord (t, v)) = v / 4 ∧
      wS (KeyChain.sphereCoord (t, v)) =
        (√(1 - (v.re ^ 2 + v.im ^ 2) / 16) : ℝ) * Complex.exp (t * Complex.I) := by
  rw [zS, wS, KeyChain.coe_sphereCoord hv]
  constructor <;> apply Complex.ext <;>
    simp [zCoord, wCoord, KeyChain.coordFun, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]

/-- The exchanged coordinates. -/
theorem coords_coSphereCoord {t : ℝ} {v : ℂ} (hv : ‖v‖ < 4) :
    zS (KeyChain.coSphereCoord (t, v)) =
        (√(1 - (v.re ^ 2 + v.im ^ 2) / 16) : ℝ) * Complex.exp (t * Complex.I) ∧
      wS (KeyChain.coSphereCoord (t, v)) = v / 4 := by
  rw [zS, wS, KeyChain.coe_coSphereCoord hv]
  constructor <;> apply Complex.ext <;>
    simp [zCoord, wCoord, KeyChain.coordFun, Manifold.swapPairs_apply,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- A squashed point in logarithmic coordinates. -/
theorem exists_squash_exp (i : Fin 3) (u : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ,
    KeyChain.squash (KeyChain.factor i) (KeyChain.weight i)
        (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) = c * Complex.exp (θ * Complex.I) :=
  have := KeyChain.factor_pos i
  have := KeyChain.weight_pos i
  ⟨_, by positivity, fun θ => KeyChain.squash_exp _ _ u θ⟩

/-- The real and imaginary part of a number in polar coordinates. -/
theorem re_sq_add_im_sq_polar (c θ : ℝ) :
    ((c : ℂ) * Complex.exp (θ * Complex.I)).re ^ 2 +
      ((c : ℂ) * Complex.exp (θ * Complex.I)).im ^ 2 = c ^ 2 := by
  have h := Complex.sq_norm ((c : ℂ) * Complex.exp (θ * Complex.I))
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Complex.normSq_apply] at h
  rw [h]
  ring

/-- The solid torus around the first axis in logarithmic coordinates. -/
theorem exists_coords_tube_zero (u : ℝ) : ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ t θ : ℝ,
    zS (KeyChain.tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
        r * Complex.exp (t * Complex.I) ∧
      wS (KeyChain.tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
        ρ * Complex.exp (θ * Complex.I) := by
  obtain ⟨c, hc, h⟩ := exists_squash_exp 0 u
  have hlt : ∀ θ : ℝ, ‖(c : ℂ) * Complex.exp (θ * Complex.I)‖ < 4 := fun θ => by
    have := KeyChain.norm_discPoint_lt 0 (0, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
    rwa [KeyChain.discPoint, h, show KeyChain.centre 0 = 0 from rfl, zero_add] at this
  refine ⟨√(1 - c ^ 2 / 16), c / 4, Real.sqrt_pos.2 ?_, by positivity, fun t θ => ?_⟩
  · have := KeyChain.radicand_pos (hlt 0)
    rwa [re_sq_add_im_sq_polar] at this
  · have h1 := coords_coSphereCoord (t := t) (hlt θ)
    rw [re_sq_add_im_sq_polar] at h1
    have h2 : KeyChain.tube 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        KeyChain.coSphereCoord (t, (c : ℂ) * Complex.exp (θ * Complex.I)) := by
      change KeyChain.coSphereCoord (KeyChain.discPoint 0 _) = _
      rw [KeyChain.discPoint, h, show KeyChain.centre 0 = 0 from rfl, zero_add]
    rw [h2]
    refine ⟨h1.1, h1.2.trans ?_⟩
    push_cast
    ring

/-- The solid torus around the second axis in logarithmic coordinates. -/
theorem exists_coords_tube_one (u : ℝ) : ∃ r ρ : ℝ, 0 < r ∧ 0 < ρ ∧ ∀ t θ : ℝ,
    zS (KeyChain.tube 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
        r * Complex.exp (θ * Complex.I) ∧
      wS (KeyChain.tube 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))) =
        ρ * Complex.exp (t * Complex.I) := by
  obtain ⟨c, hc, h⟩ := exists_squash_exp 1 u
  have hlt : ∀ θ : ℝ, ‖(c : ℂ) * Complex.exp (θ * Complex.I)‖ < 4 := fun θ => by
    have := KeyChain.norm_discPoint_lt 1 (0, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I))
    rwa [KeyChain.discPoint, h, show KeyChain.centre 1 = 0 from rfl, zero_add] at this
  refine ⟨c / 4, √(1 - c ^ 2 / 16), by positivity, Real.sqrt_pos.2 ?_, fun t θ => ?_⟩
  · have := KeyChain.radicand_pos (hlt 0)
    rwa [re_sq_add_im_sq_polar] at this
  · have h1 := coords_sphereCoord (t := t) (hlt θ)
    rw [re_sq_add_im_sq_polar] at h1
    have h2 : KeyChain.tube 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        KeyChain.sphereCoord (t, (c : ℂ) * Complex.exp (θ * Complex.I)) := by
      change KeyChain.sphereCoord (KeyChain.discPoint 1 _) = _
      rw [KeyChain.discPoint, h, show KeyChain.centre 1 = 0 from rfl, zero_add]
    rw [h2]
    refine ⟨h1.1.trans ?_, h1.2⟩
    push_cast
    ring

/-- The first axis in coordinates. -/
theorem coords_link_zero (t : ℝ) :
    zS (KeyChain.link 0 t) = Complex.exp (t * Complex.I) ∧ wS (KeyChain.link 0 t) = 0 := by
  have h := coords_coSphereCoord (t := t) (v := 0) (by simp)
  have h2 : KeyChain.link 0 t = KeyChain.coSphereCoord (t, 0) := by
    change KeyChain.coSphereCoord (KeyChain.discPoint 0 _) = _
    rw [KeyChain.discPoint, KeyChain.squash_zero, add_zero, show KeyChain.centre 0 = 0 from rfl]
  rw [h2]
  simpa using h

/-- The second axis in coordinates. -/
theorem coords_link_one (t : ℝ) :
    zS (KeyChain.link 1 t) = 0 ∧ wS (KeyChain.link 1 t) = Complex.exp (t * Complex.I) := by
  have h := coords_sphereCoord (t := t) (v := 0) (by simp)
  have h2 : KeyChain.link 1 t = KeyChain.sphereCoord (t, 0) := by
    change KeyChain.sphereCoord (KeyChain.discPoint 1 _) = _
    rw [KeyChain.discPoint, KeyChain.squash_zero, add_zero, show KeyChain.centre 1 = 0 from rfl]
  rw [h2]
  simpa using h

/-- A point without second coordinate lies on the first axis. -/
theorem eq_link_zero {x : S3} (hw : wS x = 0) : KeyChain.link 0 (zS x).arg = x := by
  have h1 : ‖zS x‖ ^ 2 + ‖wS x‖ ^ 2 = 1 := norm_sq_coords x
  have h2 : ‖zS x‖ = 1 := by
    rw [hw, norm_zero] at h1
    nlinarith [norm_nonneg (zS x)]
  have h3 := Complex.norm_mul_exp_arg_mul_I (zS x)
  rw [h2, Complex.ofReal_one, one_mul] at h3
  exact ext_zS_wS ((coords_link_zero _).1.trans h3) ((coords_link_zero _).2.trans hw.symm)

/-- A point without first coordinate lies on the second axis. -/
theorem eq_link_one {x : S3} (hz : zS x = 0) : KeyChain.link 1 (wS x).arg = x := by
  have h1 : ‖zS x‖ ^ 2 + ‖wS x‖ ^ 2 = 1 := norm_sq_coords x
  have h2 : ‖wS x‖ = 1 := by
    rw [hz, norm_zero] at h1
    nlinarith [norm_nonneg (wS x)]
  have h3 := Complex.norm_mul_exp_arg_mul_I (wS x)
  rw [h2, Complex.ofReal_one, one_mul] at h3
  exact ext_zS_wS ((coords_link_one _).1.trans hz.symm) ((coords_link_one _).2.trans h3)

/-- The complement of the two axes. -/
theorem mem_complement_axes (x : S3) :
    x ∈ (KeyChain.link.sublink Fin.castSuccEmb).complement ↔ zS x ≠ 0 ∧ wS x ≠ 0 := by
  rw [Knot.Link.mem_complement]
  refine ⟨fun h => ⟨fun hz => h 1 _ (eq_link_one hz), fun hw => h 0 _ (eq_link_zero hw)⟩, ?_⟩
  rintro ⟨hz, hw⟩ i t rfl
  fin_cases i
  · exact hw (coords_link_zero t).2
  · exact hz (coords_link_one t).1

/-- The change of angles carries the solid torus around the first axis, with its angles changed, to
itself. -/
theorem axisMap_tube_zero (t u θ : ℝ) :
    axisMap (KeyChain.tube 0 (2 * θ + 3 * t,
        Complex.exp ((u : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I))) =
      KeyChain.tube.rev 0 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨r, ρ, hr, hρ, h⟩ := exists_coords_tube_zero u
  have h1 := axisMap_coords hr hρ (h (2 * θ + 3 * t) (θ + t)).1 (h (2 * θ + 3 * t) (θ + t)).2
  have e : (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
    simp [← Complex.exp_conj]
  rw [Knot.Tube.rev_apply, e]
  refine ext_zS_wS (h1.1.trans ((congrArg (fun a : ℝ => (r : ℂ) * Complex.exp (a * Complex.I))
    ?_).trans (h (-t) (-θ)).1.symm)) (h1.2.trans ((congrArg (fun a : ℝ => (ρ : ℂ) *
      Complex.exp (a * Complex.I)) ?_).trans (h (-t) (-θ)).2.symm)) <;> ring

/-- The change of angles carries the solid torus around the second axis, with its angles changed, to
itself. -/
theorem axisMap_tube_one (t u θ : ℝ) :
    axisMap (KeyChain.tube 1 (θ + t,
        Complex.exp ((u : ℂ) + ((3 * θ + 2 * t : ℝ) : ℂ) * Complex.I))) =
      KeyChain.tube.rev 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
  obtain ⟨r, ρ, hr, hρ, h⟩ := exists_coords_tube_one u
  have h1 := axisMap_coords hr hρ (h (θ + t) (3 * θ + 2 * t)).1 (h (θ + t) (3 * θ + 2 * t)).2
  have e : (starRingEnd ℂ) (Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
      Complex.exp ((u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
    simp [← Complex.exp_conj]
  rw [Knot.Tube.rev_apply, e]
  refine ext_zS_wS (h1.1.trans ((congrArg (fun a : ℝ => (r : ℂ) * Complex.exp (a * Complex.I))
    ?_).trans (h (-t) (-θ)).1.symm)) (h1.2.trans ((congrArg (fun a : ℝ => (ρ : ℂ) *
      Complex.exp (a * Complex.I)) ?_).trans (h (-t) (-θ)).2.symm)) <;> ring

/-- **The surgery on the two axes.**  With the coefficients `1 / 2` and `3` it gives the 3-sphere
back, by the change of the two angles. -/
theorem isSurgeryMap_axisMap :
    IsSurgeryMap (Manifold.sphereOrientation 3) (KeyChain.tube.sublink Fin.castSuccEmb) ![1, 3]
      ![2, 1] (Manifold.sphereOrientation 3) axisMap := by
  have hT : (KeyChain.tube.sublink (Fin.castSuccEmb : Fin 2 ↪ Fin 3)).PreservesOrientation
      (Manifold.sphereOrientation 3) := fun i => KeyChain.preserves_tubeFun _
  have hz : ∀ x, zS (axisMap x) = 0 ↔ zS x = 0 := fun x => by
    rw [← norm_eq_zero, axisMap, (norm_angleMap x).1, norm_eq_zero]
  have hw : ∀ x, wS (axisMap x) = 0 ↔ wS x = 0 := fun x => by
    rw [← norm_eq_zero, axisMap, (norm_angleMap x).2, norm_eq_zero]
  obtain ⟨hemb, hsm, hor⟩ := isOpenEmbedding_of_preservesAt
    (oY := Manifold.sphereOrientation 3) (oM := Manifold.sphereOrientation 3)
    (U := (KeyChain.link.sublink Fin.castSuccEmb).complement) (f := axisMap)
    (fun x hx => contMDiffAt_angleMap ((mem_complement_axes x).1 hx).1
      ((mem_complement_axes x).1 hx).2)
    (fun x hx => preservesAt_angleMap axisMap_det ((mem_complement_axes x).1 hx).1
      ((mem_complement_axes x).1 hx).2)
    ((angleMap_injective axisMap_det).injOn)
  refine ⟨inferInstance, hT, (KeyChain.tube.sublink Fin.castSuccEmb).rev, ![1, 2], ![3, 1], hemb,
    hsm, hor, fun i => (KeyChain.tube.sublink Fin.castSuccEmb).rev.contMDiff_self i,
    fun i => Knot.Tube.rev_preserves (hT i), eq_univ_of_forall fun x => ?_, fun i => ?_,
    fun i y t u θ hy => ?_, fun i j t t' w w' h =>
      (KeyChain.tube.sublink Fin.castSuccEmb).rev.injective h, ?_⟩
  · obtain ⟨y, rfl⟩ := angleMap_surjective axisMap_det x
    by_cases h1 : zS y = 0
    · refine Or.inr (mem_iUnion.2 ⟨1, (-(wS (axisMap y)).arg, 0), ?_⟩)
      change KeyChain.tube 1 (-(-(wS (axisMap y)).arg), (starRingEnd ℂ) 0) = axisMap y
      rw [neg_neg, map_zero, KeyChain.tube.core, eq_link_one ((hz y).2 h1)]
    by_cases h2 : wS y = 0
    · refine Or.inr (mem_iUnion.2 ⟨0, (-(zS (axisMap y)).arg, 0), ?_⟩)
      change KeyChain.tube 0 (-(-(zS (axisMap y)).arg), (starRingEnd ℂ) 0) = axisMap y
      rw [neg_neg, map_zero, KeyChain.tube.core, eq_link_zero ((hw y).2 h2)]
    exact Or.inl ⟨⟨y, (mem_complement_axes y).2 ⟨h1, h2⟩⟩, rfl⟩
  · fin_cases i <;> simp
  · rw [hy]
    fin_cases i
    · simpa using axisMap_tube_zero t u θ
    · simpa using axisMap_tube_one t u θ
  · rintro i t ⟨⟨y, hy⟩, h⟩
    obtain ⟨h1, h2⟩ := (mem_complement_axes y).1 hy
    replace h : axisMap y = KeyChain.tube i.castSucc (-t, (starRingEnd ℂ) 0) := h
    rw [map_zero, KeyChain.tube.core] at h
    fin_cases i
    · exact h2 ((hw y).1 (h ▸ (coords_link_zero (-t)).2))
    · exact h1 ((hz y).1 (h ▸ (coords_link_one (-t)).1))

/-- The change of angles carries the circles beside the second axis to torus curves. -/
theorem coe_axisMap_sphereCoord {v : ℝ} (h0 : 0 < v) (h4 : v < 4) (t : ℝ) :
    (axisMap (KeyChain.sphereCoord (t, (v : ℂ))) : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint (Real.cos (Real.arccos (v / 4))) (Real.sin (Real.arccos (v / 4)))
        ((2 : ℤ) * t) ((-3 : ℤ) * t) := by
  have h1 := coords_sphereCoord (t := t) (v := (v : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg h0.le])
  have h2 : 1 - ((v : ℂ).re ^ 2 + (v : ℂ).im ^ 2) / 16 = 1 - (v / 4) ^ 2 := by
    simp
    ring
  rw [h2, ← Real.sin_arccos] at h1
  have h3 : 0 < Real.sin (Real.arccos (v / 4)) :=
    Real.sin_pos_of_pos_of_lt_pi (Real.arccos_pos.2 (by linarith))
      (Real.arccos_lt_pi.2 (by linarith))
  have h := axisMap_coords (φ := 0) (ψ := t) (r := v / 4) (by positivity) h3
    (h1.1.trans (by simp)) h1.2
  rw [← ofCoords_zCoord_wCoord (axisMap (KeyChain.sphereCoord (t, (v : ℂ))) :
    EuclideanSpace ℝ (Fin 4))]
  refine (congrArg₂ ofCoords h.1 h.2).trans ?_
  rw [Knot.euclidean_four_ext_iff, Real.cos_arccos (by linarith) (by linarith)]
  generalize Real.sin (Real.arccos (v / 4)) = ρ
  simp [ofCoords, Complex.exp_re, Complex.exp_im]

/-- The circles of the third solid torus at the distances `0` and `1`. -/
theorem tube_two_apply (j : Fin 2) (t : ℝ) :
    KeyChain.tube 2 (t, ((j : ℕ) : ℂ)) =
      KeyChain.sphereCoord (t, ((![3 / 4, 1] j : ℝ) : ℂ)) := by
  have h : KeyChain.squash (1 / (2 * √2)) 1 1 = ((1 / 4 : ℝ) : ℂ) := by
    rw [KeyChain.squash, Complex.one_re, Complex.one_im, Complex.real_smul, mul_one,
      show 1 + 1 * ((1 : ℝ) ^ 2 + 0 ^ 2) = 2 by norm_num, div_div, mul_assoc,
      Real.mul_self_sqrt zero_le_two]
    norm_num
  change KeyChain.sphereCoord (t, ((3 / 4 : ℝ) : ℂ) + KeyChain.squash (1 / (2 * √2)) 1 _) = _
  refine congrArg KeyChain.sphereCoord (Prod.ext rfl ?_)
  fin_cases j
  · simp [KeyChain.squash_zero]
  · simp only [Fin.mk_one, Nat.cast_one, h, ← Complex.ofReal_add]
    norm_num

/-- **The third circle becomes the left-handed trefoil.**  After the surgery on the two axes, the
third solid torus of the key chain is a tube of a left-handed trefoil, with framing `-6`. -/
theorem exists_trefoil_tube :
    ∃ (K : Knot.Link (𝓡 3) S3 1) (U : Knot.Tube K),
      U.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ i x, U i x = axisMap (KeyChain.tube 2 x)) ∧
      K.IsotopicB Knot.leftTrefoil.toSphere ∧ (U.corePair 0).sphereLinkingNumber 0 1 = -6 := by
  obtain ⟨K, U, hU, hUg⟩ := isSurgeryMap_axisMap.exists_pushedTube (T := KeyChain.tube)
    (b := Fin.last 2) KeyChain.preserves_tubeFun Fin.castSucc_ne_last
  have hv : ∀ j : Fin 2, (0 : ℝ) < ![3 / 4, 1] j ∧ (![3 / 4, 1] j : ℝ) < 4 := fun j => by
    fin_cases j <;> norm_num
  have hcurve : ∀ (j : Fin 2) (t : ℝ), (U.corePair 0 j t : EuclideanSpace ℝ (Fin 4)) =
      Knot.torusPoint (Real.cos (Real.arccos (![3 / 4, 1] j / 4)))
        (Real.sin (Real.arccos (![3 / 4, 1] j / 4))) ((2 : ℤ) * t) ((-3 : ℤ) * t) := fun j t => by
    rw [← coe_axisMap_sphereCoord (hv j).1 (hv j).2, ← tube_two_apply]
    exact congrArg Subtype.val (hUg 0 _)
  have ha : ∀ j : Fin 2, Real.arccos (![3 / 4, 1] j / 4) ∈ Ioo 0 (Real.pi / 2) := fun j =>
    ⟨Real.arccos_pos.2 (by linarith [(hv j).2]),
      Real.arccos_lt_pi_div_two.2 (by linarith [(hv j).1])⟩
  have hcop : IsCoprime (2 : ℤ) (-3) := by decide
  have hε := TorusKnotSum.eps_div_sqrt_two_mem 2 (-3)
  refine ⟨K, U, hU, hUg, ?_, ?_⟩
  · refine (Knot.Link.isotopicB_of_torusPoint_latitudes hcop (fun _ => ha 0)
      (b := fun _ => Real.pi / 4) (fun _ => ⟨by positivity, by linarith [Real.pi_pos]⟩)
      (Subsingleton.strictAnti _) (Subsingleton.strictAnti _) (fun j t => ?_) (fun j t => ?_)).trans
      (Knot.TrefoilTorus.leftTrefoil_toSphere_isotopic_torusKnot (by decide)).symm
    · rw [Subsingleton.elim j 0, ← hcurve 0 t, Knot.Tube.corePair_zero]
    · rw [Subsingleton.elim j 0, coe_torusKnot_apply, Real.cos_pi_div_four, Real.sin_pi_div_four,
        Real.sqrt_div_self, one_div]
  · let V := TorusKnotSum.sumTube (s := -3) (r := 2) (u := 2) (v := 1) (by decide) (by norm_num)
    have hiso : (U.corePair 0).IsotopicB (V.corePair 0) := by
      refine Knot.Link.isotopicB_of_torusPoint_latitudes hcop ha
        (b := ![Real.pi / 4, Real.pi / 4 - Knot.TorusKnotTube.eps (-3) 2 / √2]) (fun j => ?_)
        (Fin.strictAnti_iff_succ_lt.2 fun j => ?_) (Fin.strictAnti_iff_succ_lt.2 fun j => ?_)
        hcurve fun j t => ?_
      · fin_cases j
        · exact ⟨by simp; positivity, by simp; linarith [Real.pi_pos]⟩
        · exact ⟨by simp; linarith [hε.2, Real.pi_pos], by simp; linarith [hε.1, Real.pi_pos]⟩
      · rw [Subsingleton.elim j 0]
        exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
      · rw [Subsingleton.elim j 0]
        simpa using hε.1
      · have hσ : TorusKnotSum.bendDisc (TorusKnotSum.sumRadius 2 (-3)) ((j : ℕ) : ℂ) =
            ((![0, Real.tan (Knot.TorusKnotTube.eps (-3) 2 / √2)] j : ℝ) : ℂ) := by
          fin_cases j
          · simp [TorusKnotSum.bendDisc_zero]
          · simp [TorusKnotSum.bendDisc, TorusKnotSum.sumRadius, one_add_one_eq_two]
        refine (TorusKnotSum.coe_sumTubeFun_real t hσ).trans ?_
        fin_cases j
        · simp
        · simp [Real.arctan_tan (by linarith [hε.1, Real.pi_pos] :
            -(Real.pi / 2) < Knot.TorusKnotTube.eps (-3) 2 / √2) (by linarith [hε.2, Real.pi_pos])]
    rw [hiso.sphereLinkingNumber_eq, TorusKnotSum.sphereLinkingNumber_sumTube]
    norm_num

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- The Poincaré sphere on the key chain, with the exponents in the order `2`, `3`, `5`. -/
theorem isOrientedDehnSurgery_keyChain (h : IsBrieskornManifold ![2, 3, 5] M o) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![1, 3, 5] ![2, 1, 1] o := by
  have := h.t2Space
  have hp : ∀ i : Fin 3, 2 ≤ ![2, 3, 5] i := by decide
  have hu : ∑ i, (![-1, 1, 1] : Fin 3 → ℤ) i * brieskornWeight ![2, 3, 5] i = 1 := by
    simp [Fin.sum_univ_three, brieskornWeight]
  obtain ⟨_, _, _, ⟨B₀⟩, -⟩ := exists_seifertBlocks_of_isBrieskornManifold h hp
    fun i j hij => by fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have : Nonempty M := ⟨B₀.torus 0 (0, 0)⟩
  obtain ⟨-, F, hF, hrange, hor⟩ := id h
  obtain ⟨B⟩ := nonempty_seifertBlocks hu hp hrange hF hor
  convert FloerTheory.PoincareFilling.isOrientedDehnSurgery_keyChain B using 1 <;> funext i <;>
    fin_cases i <;> simp

/-- **The Poincaré homology sphere as surgery on the left-handed trefoil.**  The Brieskorn manifold
`Σ(2, 3, 5)`, oriented as the link of its singularity, is the result of surgery on the left-handed
trefoil with framing `-1`. -/
theorem isSurgery_leftTrefoil_of_isBrieskornManifold (h : IsBrieskornManifold ![2, 3, 5] M o) :
    Kirby.IsSurgery ⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ M o := by
  have hkey := isOrientedDehnSurgery_keyChain h
  have := hkey.1
  obtain ⟨K, U, hU, hUg, hK, hlk⟩ := exists_trefoil_tube
  let S : BordismB.ClosedOrientedManifold 3 :=
    { carrier := S3, orientation := Manifold.sphereOrientation 3 }
  obtain ⟨W, hW⟩ := exists_closed_isOrientedDehnSurgery S U hU (p := fun _ => 5) (q := fun _ => 1)
    fun _ => isCoprime_one_right
  obtain ⟨g₂, hg₂⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hW
  have hsnoc : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) KeyChain.tube ![1, 3, 5]
      ![2, 1, 1] W.orientation := by
    convert (isSurgeryMap_axisMap.snoc (T := KeyChain.tube) KeyChain.preserves_tubeFun
      (fun _ _ => rfl) (hUg 0) hg₂).isOrientedDehnSurgery using 1 <;> funext i <;>
      fin_cases i <;> rfl
  obtain ⟨φ, hφ⟩ := hsnoc.exists_diffeomorph hkey
  have hM := FloerTheory.PoincareTopology.isOrientedDehnSurgery_of_diffeomorph hW φ hφ
  have hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (U.twist fun _ => 5) (fun _ => 0)
      (fun _ => 1) o := IsOrientedDehnSurgery.twist (by simpa using hM)
  obtain ⟨f, g, h1, h2, h3⟩ := Kirby.Trace.exists_homeomorph_boundary_of_isOrientedDehnSurgery hs
  refine Kirby.IsSurgery.of_isotopicB (L := ⟨K, fun _ => -1⟩)
    ⟨inferInstance, U.twist fun _ => 5, fun i => ?_, f, g, h1, h2, h3⟩
    (Kirby.isotopicB_of_isotopicB_toLink hK (-1))
  rw [Subsingleton.elim i 0,
    Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hU, hlk]
  norm_num

/-- An orientation preserving diffeomorphism onto a Brieskorn manifold. -/
theorem isBrieskornManifold_of_diffeomorph {p : Fin 3 → ℕ} {N : Type*}
    [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N} (h : IsBrieskornManifold p M o) (φ : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ M)
    (hφ : oN.Preserves o φ) : IsBrieskornManifold p N oN := by
  obtain ⟨hp, F, hF, hrange, hor⟩ := h
  refine ⟨hp, F ∘ φ, hF.comp_diffeomorph φ, (φ.surjective.range_comp F).trans hrange,
    fun x b hb => ?_⟩
  obtain ⟨A, hA, hA'⟩ := hφ x
  have hb' : (b.map A).orientation = o.toFun (φ x) := by
    rw [Basis.orientation_map, hb]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hA'
  refine lt_of_lt_of_eq (hor (φ x) (b.map A) hb') (congrArg kahlerSquare
    (funext fun j => Fin.cases rfl (fun i => ?_) j))
  have h2 := mfderiv_comp x (g := F) (f := φ) (hF.contMDiff.mdifferentiableAt (by simp))
    (φ.contMDiff.mdifferentiableAt (by simp))
  simp only [Basis.map_apply, hA, h2]
  rfl

/-- **The surgery on the left-handed trefoil with framing `-1` is the Poincaré homology sphere**
`Σ(2, 3, 5)`, oriented as the link of its singularity. -/
theorem isSurgery_leftTrefoil_iff :
    Kirby.IsSurgery ⟨Knot.leftTrefoil.toSphere, fun _ => -1⟩ M o ↔
      IsBrieskornManifold ![2, 3, 5] M o := by
  refine ⟨fun h => ?_, isSurgery_leftTrefoil_of_isBrieskornManifold⟩
  obtain ⟨_, _, o', hB⟩ := exists_isBrieskornManifold (p := ![2, 3, 5]) (by decide)
  have : T2Space M := by
    obtain ⟨-, T, -, f, -⟩ := h
    have := Kirby.Trace.t2Space_boundary_attachingMap T
    exact f.isEmbedding.t2Space
  obtain ⟨φ, hφ⟩ := h.exists_diffeomorph (isSurgery_leftTrefoil_of_isBrieskornManifold hB)
  exact isBrieskornManifold_of_diffeomorph hB φ hφ

end WRT.PoincareSphere

end
