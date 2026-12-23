import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.LevelCurves
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.MeridianLattice.RoundCircles
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TransportCurves
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedSymmetry

/-!
# The peripheral loops and the band loop on the level

Straightened and put in polar coordinates on a level, the loop around the band is isotopic to the
core at the angle one half, the loop around the middle point and the loop around all three points
are isotopic to the core at the angle zero, and the other two small circles turn round the sides.

## Main definitions

* `Canon.PretzelTwoThree.levelHom`
* `Canon.PretzelTwoThree.sideLift`: the small circles about the sides.

## Main results

* `Canon.PretzelTwoThree.levelHom_pairLoop_one`, `Canon.PretzelTwoThree.levelHom_outerLoop`
* `Canon.PretzelTwoThree.levelHom_holeLoop_middle`, `Canon.PretzelTwoThree.levelHom_holeLoop_side`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff Topology

namespace Canon.PretzelTwoThree

open Skein.Torus (planeManifoldOrientation)
open Skein.FourPuncturedSphere (ellipsePoint contDiff_ellipsePoint periodic_ellipsePoint
  ellipsePoint_injective deriv_ellipsePoint_ne ellipsePoint_round pairLoop holeLoop outerLoop)
open Canon.PlatModel (IsPlaneLoop)

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- The skeins of the plane less the images of the three points, in polar coordinates. -/
def polarHom : SkeinAlgebra (planeManifoldOrientation.restrict polarPlane) R A →ₐ[R]
    SkeinAlgebra levelOrientation R A :=
  SkeinAlgebra.inducedMap R A contMDiff_polarEmbedding injective_polarEmbedding
    isOrientationPreserving_polarEmbedding

/-- The skeins of the marked plane on the level. -/
def levelHom : SkeinAlgebra Skein.FourPuncturedSphere.orientation R A →ₐ[R]
    SkeinAlgebra levelOrientation R A :=
  (polarHom R A).comp (straightenHom R A)

variable {R A}

/-- A plane loop goes to any lift of its polar coordinates. -/
lemma polarHom_skein {f : ℝ → ℝ × ℝ} (hf : IsPlaneLoop polarPlane f) {b : ℝ → ℝ × ℝ}
    (hb : IsLevelLoop b) (h : (range fun t => polarTorus (f t)) = range fun t => levelPoint (b t)) :
    polarHom R A (hf.curve.skein (planeManifoldOrientation.restrict polarPlane) R A) =
      hb.curve.skein levelOrientation R A := by
  refine SkeinAlgebra.map_mk_flatLift_of_range_eq A contMDiff_polarEmbedding
    injective_polarEmbedding
    isOrientationPreserving_polarEmbedding hf.curve hb.curve ?_
  refine Subtype.val_injective.image_injective ?_
  rw [image_image, SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp, ← range_comp]
  exact h

/-- Loops joined by moves of the level have one skein. -/
theorem skein_curve_eq_of_levelMoves {b b' : ℝ → ℝ × ℝ} (h : LevelMoves ∅ b b')
    (hb : IsLevelLoop b) (hb' : IsLevelLoop b') :
    hb.curve.skein levelOrientation R A = hb'.curve.skein levelOrientation R A := by
  induction h with
  | refl => rfl
  | tail _ hm ih =>
    exact (ih hm.isLevelLoop.1).trans (skein_curve_eq_of_levelMove hm hm.isLevelLoop.1 hb')

/-- The polar coordinates of a point at an angle and a radius. -/
lemma polarTorus_circlePoint {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    polarTorus (r * cos (2 * π * φ), r * sin (2 * π * φ)) =
      levelPoint (-φ, radialAngle (r ^ 2)) := by
  have e : Complex.equivRealProdCLM.symm (r * cos (2 * π * φ), r * sin (2 * π * φ)) =
      (r : ℂ) * ((Real.cos (2 * π * φ) : ℂ) + (Real.sin (2 * π * φ) : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  obtain ⟨k, hk⟩ : ∃ k : ℤ,
      Complex.arg (Complex.equivRealProdCLM.symm (r * cos (2 * π * φ), r * sin (2 * π * φ))) -
        2 * π * φ = 2 * π * k := by
    refine Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 ?_
    rw [e, ← Real.Angle.cos_coe, ← Real.Angle.sin_coe,
      Complex.arg_mul_cos_add_sin_mul_I_coe_angle hr]
  refine levelPoint_eq_iff.2 ⟨-k, 0, Prod.ext ?_ ?_⟩
  · simp only [polarAngles, Prod.fst_add]
    push_cast
    field_simp
    linarith
  · simp only [polarAngles, Prod.snd_add, Int.cast_zero, add_zero]
    congr 1
    linear_combination r ^ 2 * sin_sq_add_cos_sq (2 * π * φ)

/-- A circle about the origin is a horizontal line. -/
lemma range_polarTorus_circle {r : ℝ} (hr : 0 < r) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (range fun t => polarTorus (ellipsePoint 0 (r, 0) (0, ε * r) t)) =
      range fun t => levelPoint (t, radialAngle (r ^ 2)) := by
  have e : ∀ t, ellipsePoint (0 : ℝ × ℝ) (r, 0) (0, ε * r) t =
      (r * cos (2 * π * (ε * t)), r * sin (2 * π * (ε * t))) := fun t => by
    rcases hε with rfl | rfl <;> simp [ellipsePoint, mul_comm]
  simp only [e, polarTorus_circlePoint hr]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-(ε * t), rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨-(ε * t), by rcases hε with rfl | rfl <;> simp⟩

lemma isCrossGraph_zero_core {c : ℝ} (h : c ∈ Ioo (-1 / 4 : ℝ) (1 / 4)) :
    IsCrossGraph (-1) (-1) fun _ : ℝ => c :=
  ⟨contDiff_const, fun _ => rfl, by constructor <;> push_cast <;> linarith [h.1, h.2],
    by constructor <;> push_cast <;> linarith [h.1, h.2]⟩

lemma isCrossGraph_half_core {c : ℝ} (h : c ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    IsCrossGraph 0 (-1) fun _ : ℝ => c :=
  ⟨contDiff_const, fun _ => rfl, by constructor <;> push_cast <;> linarith [h.1, h.2],
    by constructor <;> push_cast <;> linarith [h.1, h.2]⟩

/-- The loop around the band is the core at one half. -/
theorem levelHom_pairLoop_one :
    levelHom R A ((pairLoop 1).skein Skein.FourPuncturedSphere.orientation R A) =
      (isCrossGraph_half_core (c := 1 / 2) ⟨by norm_num, by norm_num⟩).isLevelLoop.curve.skein
        levelOrientation R A := by
  have hc : radialAngle ((8 / 5) ^ 2) ∈ Ioo (1 / 4 : ℝ) (3 / 4) := by
    norm_num [radialAngle]
  rw [levelHom, AlgHom.comp_apply, straightenHom_pairLoop_one,
    polarHom_skein _ (isCrossGraph_half_core hc).isLevelLoop
      (by simpa using range_polarTorus_circle (r := 8 / 5) (by norm_num) (ε := 1) (.inl rfl))]
  exact skein_curve_eq_of_levelMoves
    (levelMove_crossGraph (isCrossGraph_half_core hc)
      (isCrossGraph_half_core ⟨by norm_num, by norm_num⟩)) _ _

/-- The loop around the middle point is the core at zero. -/
theorem levelHom_holeLoop_middle :
    levelHom R A ((holeLoop 1).skein Skein.FourPuncturedSphere.orientation R A) =
      (isCrossGraph_zero_core (c := 0) ⟨by norm_num, by norm_num⟩).isLevelLoop.curve.skein
        levelOrientation R A := by
  have hc : radialAngle ((1 / 10) ^ 2) ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    norm_num [radialAngle]
  rw [levelHom, AlgHom.comp_apply, straightenHom_holeLoop,
    polarHom_skein _ (isCrossGraph_zero_core hc).isLevelLoop (by
      have h := range_polarTorus_circle (r := 1 / 10) (by norm_num) (ε := 1) (.inl rfl)
      simp only [one_mul] at h
      exact h)]
  exact skein_curve_eq_of_levelMoves
    (levelMove_crossGraph (isCrossGraph_zero_core hc)
      (isCrossGraph_zero_core ⟨by norm_num, by norm_num⟩)) _ _

/-- The loop around all three points is the core at zero. -/
theorem levelHom_outerLoop :
    levelHom R A (outerLoop.skein Skein.FourPuncturedSphere.orientation R A) =
      (isCrossGraph_zero_core (c := 0) ⟨by norm_num, by norm_num⟩).isLevelLoop.curve.skein
        levelOrientation R A := by
  have hc : radialAngle (20 ^ 2) - 1 ∈ Ioo (-1 / 4 : ℝ) (1 / 4) := by
    norm_num [radialAngle]
  have hb : IsLevelLoop fun t : ℝ => (t, radialAngle (20 ^ 2)) := by
    simpa using (isCrossGraph_zero_core hc).isLevelLoop.map (isSideShear_translate 0 1)
  rw [levelHom, AlgHom.comp_apply, straightenHom_outerLoop, polarHom_skein _ hb (by
      have h := range_polarTorus_circle (r := 20) (by norm_num) (ε := -1) (.inr rfl)
      simp only [neg_one_mul] at h
      exact h),
    skein_curve_eq_of_translate hb (isCrossGraph_zero_core hc).isLevelLoop 0 (-1)
      fun t => by simp [Prod.ext_iff]; ring]
  exact skein_curve_eq_of_levelMoves
    (levelMove_crossGraph (isCrossGraph_zero_core hc)
      (isCrossGraph_zero_core ⟨by norm_num, by norm_num⟩)) _ _

/-! ### The circles about the sides -/

/-- A lift of the polar coordinates of an immersed loop off the origin is immersed. -/
lemma deriv_lift_ne_zero {f b : ℝ → ℝ × ℝ} {t : ℝ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ ∞ b)
    (e : ∀ t, levelPoint (b t) = polarTorus (f t)) (hne : f t ≠ (0, 0)) (hd : deriv f t ≠ 0) :
    deriv b t ≠ 0 := fun h => by
  have hp := polarTorus_spec hne
  have h1 := mfderiv_comp_apply (g := polarTorus) (f := f) t (hp.1.mdifferentiableAt (by simp))
    (hf.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
  have h2 := mfderiv_comp_apply (g := levelPoint) (f := b) t
    (contMDiff_levelPoint.mdifferentiableAt (by simp))
    (hb.contMDiff.mdifferentiableAt (by simp)) (1 : ℝ)
  rw [show levelPoint ∘ b = polarTorus ∘ f from funext e] at h2
  have d1 : ∀ g : ℝ → ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) g t (1 : ℝ) = deriv g t := fun g => by
    rw [mfderiv_eq_fderiv]
    exact fderiv_apply_one_eq_deriv (𝕜 := ℝ) (f := g) (x := t)
  rw [d1] at h1 h2
  exact hd ((PreservesOrientation.bijective hp.2).injective
    ((h1.symm.trans (h2.trans ((congrArg _ h).trans (map_zero _)))).trans (map_zero _).symm))

/-- A small circle about the image of one of the points that go to the sides, in polar
coordinates. -/
def sideLift (i : Fin 3) (t : ℝ) : ℝ × ℝ :=
  polarAngles (ellipsePoint (straightTarget i) (1 / 10, 0) (0, 1 / 10) t)

lemma sideCircle_slit {i : Fin 3} (hi : i ≠ 1) (t : ℝ) :
    Complex.equivRealProdCLM.symm (ellipsePoint (straightTarget i) (1 / 10, 0) (0, 1 / 10) t) ∈
      Complex.slitPlane := by
  have b := ellipsePoint_bounds (straightTarget i) (r := 1 / 10) (by norm_num) t
  refine .inr ?_
  fin_cases i
  · simp [straightTarget] at b ⊢; intro h; linarith [b.2.2]
  · simp at hi
  · simp [straightTarget] at b ⊢; intro h; linarith [b.2.1]

lemma isLevelLoop_sideLift {i : Fin 3} (hi : i ≠ 1) : IsLevelLoop (sideLift i) := by
  set f := ellipsePoint (straightTarget i) (1 / 10, 0) (0, 1 / 10) with hf
  have hne : ∀ t, f t ≠ (0, 0) := fun t h => (mem_polarPlane.1 (targetCircle_mem i t)).1 h
  have hc : ((1 / 10 : ℝ), (0 : ℝ)).1 * ((0 : ℝ), (1 / 10 : ℝ)).2 -
      ((1 / 10 : ℝ), (0 : ℝ)).2 * ((0 : ℝ), (1 / 10 : ℝ)).1 ≠ 0 := by norm_num
  have hsm : ContDiff ℝ ∞ (sideLift i) := by
    exact contDiff_iff_contDiffAt.2 fun t => (contDiffAt_polarAngles (sideCircle_slit hi t)).comp t
      (contDiff_ellipsePoint _ _ _).contDiffAt
  refine ⟨hsm, ⟨0, 0, fun t => ?_⟩, fun s t h => ?_, fun t h => ?_, fun t => ?_⟩
  · simp [sideLift, periodic_ellipsePoint (straightTarget i) _ _ t]
  · exact ellipsePoint_injective hc s t
      (eq_of_polarTorus_eq (hne s) (hne t) (levelPoint_eq_iff.2 h))
  · exact deriv_lift_ne_zero (contDiff_ellipsePoint _ _ _) hsm (fun _ => rfl) (hne t)
      (deriv_ellipsePoint_ne hc t) h
  · exact levelPoint_mem_levelTorus.1 (polarTorus_mem (targetCircle_mem i t))

/-- The small circles about the other two points turn round the sides. -/
theorem levelHom_holeLoop_side {i : Fin 3} (hi : i ≠ 1) :
    levelHom R A ((holeLoop i).skein Skein.FourPuncturedSphere.orientation R A) =
      (isLevelLoop_sideLift hi).curve.skein levelOrientation R A := by
  rw [levelHom, AlgHom.comp_apply, straightenHom_holeLoop]
  exact polarHom_skein _ _ rfl

end Canon.PretzelTwoThree

end
