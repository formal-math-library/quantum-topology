/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homfly.AnnulusClosure
import Canon.Homfly.FramedAnnulus
import Canon.Lemmas.Homfly.FramedSkein.UnknotTube
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.SkeinStructure.AnnulusBridge.Value

/-!
# The thickened annulus over the planar annulus

The thickened annulus is carried into the thickening of the planar annulus `1 ≤ |w| ≤ 2` by
`((ζ, y), h) ↦ (ρ(y) ζ, h)` with `ρ(y) = 1 + e ^ (-y) / (1 + e ^ (-y))`.  The bands of a closed
braid become, up to a motion of the radii and a turn of the framing, the closed braid of the
planar annulus.

## Main definitions and results

* `SkeinStructure.BandBridge.annulusPlane`: the map, a smooth orientation-preserving embedding.
* `SkeinStructure.BandBridge.bandClass_annulusPlane_braidBands`: the class of a closed braid.
* `SkeinStructure.BandBridge.bandValue_annulusPlane_braidBands`: its element of the skein.
-/

noncomputable section

namespace SkeinStructure.BandBridge

open Set Function Homfly Homfly.Writhe Skein Skein.Lens SelfLinkingOrder Braid Braid.ClosedBraid
open Homfly.AnnulusLoop (squash squashPos turnSpeed)
open scoped ContDiff Manifold

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The radius over the coordinate `y` across the annulus. -/
def planeRadius (y : ℝ) : ℝ := squash (Real.exp (-y))

/-- The radius lies between `1` and `2`. -/
theorem planeRadius_mem (y : ℝ) : 1 < planeRadius y ∧ planeRadius y < 2 :=
  ⟨AnnulusLoop.one_lt_squash (Real.exp_pos _), AnnulusLoop.squash_lt_two (Real.exp_pos _)⟩

/-- The derivative of the radius. -/
theorem hasDerivAt_planeRadius (y : ℝ) :
    HasDerivAt planeRadius (-(Real.exp (-y) / (1 + Real.exp (-y)) ^ 2)) y := by
  have he := (hasDerivAt_id y).neg.exp
  have h1 : (1 : ℝ) + Real.exp (-y) ≠ 0 := by positivity
  refine ((he.fun_div (he.const_add 1) h1).const_add 1).congr_deriv ?_
  simp only [id_eq, Pi.neg_apply]
  field_simp
  ring

/-- The radius depends smoothly on the coordinate. -/
theorem contDiff_planeRadius : ContDiff ℝ ∞ planeRadius :=
  AnnulusLoop.contDiff_squash (Real.contDiff_exp.comp contDiff_neg) fun _ => Real.exp_pos _

/-- The coordinate at which the standard tube has the radius of the planar annulus. -/
def planeShift (y : ℝ) : ℝ := -Real.log (planeRadius y)

/-- The tube at the shifted coordinate has the radius of the planar annulus. -/
theorem exp_neg_planeShift (y : ℝ) : Real.exp (-planeShift y) = planeRadius y := by
  rw [planeShift, neg_neg, Real.exp_log (zero_lt_one.trans (planeRadius_mem y).1)]

/-- The shift of the coordinate is smooth. -/
theorem contDiff_planeShift : ContDiff ℝ ∞ planeShift :=
  (contDiff_planeRadius.log fun y => (zero_lt_one.trans (planeRadius_mem y).1).ne').neg

/-- The shift of the coordinate has positive derivative. -/
theorem exists_hasDerivAt_planeShift (y : ℝ) : ∃ c, 0 < c ∧ HasDerivAt planeShift c y := by
  have h0 := zero_lt_one.trans (planeRadius_mem y).1
  refine ⟨_, ?_, ((hasDerivAt_planeRadius y).log h0.ne').neg⟩
  rw [neg_div, neg_neg]
  positivity

/-- The shift of the coordinate increases. -/
theorem strictMono_planeShift : StrictMono planeShift :=
  strictMono_of_deriv_pos fun y => by
    obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_planeShift y
    rwa [hd.deriv]

/-- The thickened annulus over the planar annulus. -/
def annulusPlane (p : (Circle × ℝ) × ℝ) : R3 :=
  unknotTube ((p.1.1, planeShift p.1.2), p.2)

/-- The map in cylindrical coordinates. -/
theorem annulusPlane_exp (θ y h : ℝ) :
    annulusPlane ((Circle.exp θ, y), h) = cyl (planeRadius y, h) θ := by
  ext i
  fin_cases i <;>
    simp [annulusPlane, unknotTube, exp_neg_planeShift, cyl_apply_zero, cyl_apply_one,
      cyl_apply_two, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The map is smooth. -/
theorem contMDiff_annulusPlane :
    ContMDiff (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ annulusPlane :=
  contMDiff_unknotTube.comp (((contMDiff_fst.comp contMDiff_fst).prodMk
    (contDiff_planeShift.contMDiff.comp (contMDiff_snd.comp contMDiff_fst))).prodMk contMDiff_snd)

/-- The map is injective. -/
theorem injective_annulusPlane : Injective annulusPlane := by
  rintro ⟨⟨ζ, y⟩, h⟩ ⟨⟨ζ', y'⟩, h'⟩ e
  have e' := injective_unknotTube e
  simp only [Prod.mk.injEq] at e' ⊢
  exact ⟨⟨e'.1.1, strictMono_planeShift.injective e'.1.2⟩, e'.2⟩

/-- The map preserves orientation. -/
theorem preserves_annulusPlane :
    (thickenedOrientation annulusOrientation).Preserves (Manifold.Orientation.euclidean 3)
      annulusPlane := by
  intro p
  obtain ⟨q, rfl⟩ := (hasSmoothSections_solidCover Real.two_pi_pos.ne').surjective p
  refine Manifold.Orientation.PreservesAt.of_comp_right (preserves_solidCover Real.two_pi_pos q)
    ?_ (contMDiff_annulusPlane.mdifferentiableAt (by simp))
    ((contMDiff_solidCover _).mdifferentiableAt (by simp))
  set A : R3 → R3 := fun q => !₂[q 0, planeShift (q 1), q 2] with hA
  have hcomp : annulusPlane ∘ solidCover (2 * Real.pi) = unknotTubeChart ∘ A := by
    funext q
    rw [comp_apply, comp_apply, ← unknotTube_solidCover, annulusPlane, solidCover_apply,
      solidCover_apply]
    simp [hA]
  rw [hcomp]
  refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
  obtain ⟨c, hc, hd1⟩ := exists_hasDerivAt_planeShift (q 1)
  set P : Fin 3 → R3 →L[ℝ] ℝ := fun i => EuclideanSpace.proj i with hP
  have h : ∀ i, HasFDerivAt (fun q : R3 => q i) (P i) q := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  set D : R3 →L[ℝ] R3 :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![P 0, c • P 1, P 2]) with hD
  have hAd : HasFDerivAt A D q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
    intro i
    rw [hasFDerivWithinAt_univ]
    fin_cases i
    · exact (h 0).congr_fderiv (by ext w; simp [hD, hP])
    · have h1 : HasFDerivAt (fun q : R3 => planeShift (q 1)) (c • P 1) q :=
        HasDerivAt.comp_hasFDerivAt (h₂ := planeShift) (f := fun q : R3 => q 1) q hd1 (h 1)
      exact h1.congr_fderiv (by ext w; simp [hD, hP])
    · exact (h 2).congr_fderiv (by ext w; simp [hD, hP])
  have hdet : 0 < D.det := by
    rw [ContinuousLinearMap.det,
      ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simpa [LinearMap.toMatrix_apply, hD, hP] using hc
  rw [((contDiff_unknotTubeChart.differentiable (by simp) _).hasFDerivAt.comp q hAd).fderiv,
    ContinuousLinearMap.det]
  show 0 < LinearMap.det ((fderiv ℝ unknotTubeChart (A q)).toLinearMap ∘ₗ D.toLinearMap)
  rw [LinearMap.det_comp]
  exact mul_pos (det_fderiv_unknotTubeChart_pos _) hdet

/-- The map goes into the thickening of the planar annulus. -/
theorem annulusPlane_mem_thickening (p : (Circle × ℝ) × ℝ) :
    annulusPlane p ∈ thickening Annulus.region := by
  obtain ⟨⟨ζ, y⟩, h⟩ := p
  rw [← Circle.exp_arg ζ, annulusPlane_exp]
  exact AnnulusLoop.cyl_mem_thickening (fun _ h₁ h₂ => Annulus.mem_interior_region.2 ⟨h₁, h₂⟩)
    (planeRadius_mem y).1 (planeRadius_mem y).2 _

/-- The image of bands of the thickened annulus lies over the planar annulus. -/
theorem isBandsIn_annulusPlane {n : ℕ} {b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ}
    (hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b) :
    IsBandsIn Annulus.region fun i p => annulusPlane (b i p) := by
  refine ⟨hb.comp_of_preserves contMDiff_annulusPlane injective_annulusPlane
    preserves_annulusPlane, ?_⟩
  rintro _ ⟨i, s, t, -, rfl⟩
  exact annulusPlane_mem_thickening _

variable {n : ℕ} (w : List (Fin (n - 1) × Bool))

/-- The loop of a word with its radii exponentiated. -/
theorem isConfLoop_exp :
    IsConfLoop (strandPerm w) (fun k θ => Real.exp (strandPos w k θ).1)
      fun k θ => (strandPos w k θ).2 :=
  have h := isConfLoop_strandPos w
  ⟨fun k => Real.contDiff_exp.comp (h.contDiff_r k), h.contDiff_z, fun _ _ => Real.exp_pos _,
    fun θ a b hr hz => h.inj θ a b (Real.exp_injective hr) hz,
    fun k θ => congrArg Real.exp (h.shift_r k θ), h.shift_z⟩

/-- The loop of a word, its radii exponentiated, is homotopic to the loop of the word. -/
theorem confHomotopic_exp :
    ConfHomotopic (strandPerm w) (fun k θ => Real.exp (strandPos w k θ).1)
      (fun k θ => (strandPos w k θ).2) (fun k θ => (strandPos w k θ).1)
      fun k θ => (strandPos w k θ).2 := by
  have h := isConfLoop_strandPos w
  refine ⟨fun u k θ => (1 - u) * Real.exp (strandPos w k θ).1 + u * (strandPos w k θ).1,
    fun _ k θ => (strandPos w k θ).2, fun k => ?_, fun k => ?_, fun u hu => ?_, ?_, ?_, ?_, ?_⟩
  · exact ((contDiff_const.sub contDiff_fst).mul
      (Real.contDiff_exp.comp ((h.contDiff_r k).comp contDiff_snd))).add
      (contDiff_fst.mul ((h.contDiff_r k).comp contDiff_snd))
  · exact (h.contDiff_z k).comp contDiff_snd
  · have hmono : StrictMono fun r : ℝ => (1 - u) * Real.exp r + u * r := by
      intro a b hab
      rcases hu.1.eq_or_lt with h0 | h0
      · simp [← h0, Real.exp_lt_exp.2 hab]
      · have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hab.le) (sub_nonneg.2 hu.2)
        nlinarith
    refine ⟨fun k => (contDiff_const.mul (Real.contDiff_exp.comp (h.contDiff_r k))).add
      (contDiff_const.mul (h.contDiff_r k)), h.contDiff_z, fun k θ => ?_,
      fun θ a b hr hz => h.inj θ a b (hmono.injective hr) hz, fun k θ => ?_, h.shift_z⟩
    · rcases hu.1.eq_or_lt with h0 | h0
      · simp [← h0, Real.exp_pos]
      · have := mul_pos h0 (h.pos k θ)
        have := mul_nonneg (sub_nonneg.2 hu.2) (Real.exp_pos (strandPos w k θ).1).le
        linarith
    · simp only [h.shift_r k θ]
  all_goals funext k θ
  all_goals simp

/-- **The bands of a closed braid over the planar annulus** have the class of the closed braid. -/
theorem bandClass_annulusPlane_braidBands
    (hb : IsBandsIn Annulus.region fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) :
    bandClass Annulus.region _ hb = Annulus.closureClass (BraidGroup.mk n (FreeGroup.mk w)) := by
  set r' : Fin n → ℝ → ℝ := fun k θ => Real.exp (strandPos w k θ).1
  set z : Fin n → ℝ → ℝ := fun k θ => (strandPos w k θ).2
  have hh := confHomotopic_exp w
  have hl' : IsConfLoop (strandPerm w) r' z := isConfLoop_exp w
  set d : Fin (numCycles (strandPerm w)) → ℝ := fun c =>
    turnSpeed (strandPerm w) (cycleMin (strandPerm w) c) with hd
  set P : Fin (numCycles (strandPerm w)) → ℝ → ℝ × ℝ := fun c =>
    squashPos r' z (cycleMin (strandPerm w) c) with hPdef
  have hpt : ∀ c s t, annulusPlane (FramedAnnulus.braidBands w c (s, t)) =
      cyl (planeRadius (-(strandPos w (cycleMin (strandPerm w) c) (d c * s)).1 + 8⁻¹ * t),
        (P c (d c * s)).2) (d c * s) := fun c s t => by
    have e : ClosedBraidBand.angle w (cycleMin (strandPerm w) c) s = d c * s := by
      simp only [hd, ClosedBraidBand.angle, turnSpeed]
      ring
    simp only [FramedAnnulus.braidBands, ClosedBraidBand.band, e, annulusPlane_exp]
    rfl
  have hlev : level (fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) 0 =
      fun c s => cyl (P c (d c * s)) (d c * s) := by
    funext c s
    simp [level, hpt, hPdef, squashPos, planeRadius, r', z]
  have hdet : ∀ c s, det3E
      (deriv (level (fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) 0 c) s)
      (side (fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) 0 c s) vertical ≠ 0 := by
    intro c s
    set e := -(Real.exp (-(-(strandPos w (cycleMin (strandPerm w) c) (d c * s)).1)) /
      (1 + Real.exp (-(-(strandPos w (cycleMin (strandPerm w) c) (d c * s)).1))) ^ 2) with he
    have hside : side (fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) 0 c s =
        (e * 8⁻¹) • cyl (1, 0) (d c * s) := by
      have h1 : HasDerivAt (fun t => annulusPlane (FramedAnnulus.braidBands w c (s, t)))
          ((e * 8⁻¹) • cyl (1, 0) (d c * s)) 0 := by
        have hf : HasDerivAt (fun t => planeRadius
            (-(strandPos w (cycleMin (strandPerm w) c) (d c * s)).1 + 8⁻¹ * t)) (e * 8⁻¹) 0 := by
          have := (hasDerivAt_planeRadius
              (-(strandPos w (cycleMin (strandPerm w) c) (d c * s)).1 + 8⁻¹ * (0 : ℝ))).comp
            (0 : ℝ) (((hasDerivAt_id (0 : ℝ)).const_mul (8⁻¹ : ℝ)).const_add _)
          simpa [he, comp_def] using this
        refine ((hf.smul_const (cyl (1, 0) (d c * s))).add_const
          (cyl (0, (P c (d c * s)).2) (d c * s))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => ?_)
        simp only [hpt]
        ext i
        fin_cases i <;> simp [cyl_apply_zero, cyl_apply_one, cyl_apply_two]
      have h2 := ((hb.contDiff c).differentiable (by simp) (s, 0)).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))
      exact h2.unique h1
    have hP : ContDiff ℝ ∞ (P c) := AnnulusLoop.contDiff_squashPos hl' _
    have hne : (e * 8⁻¹) * ((P c (d c * s)).1 * d c) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero ?_ (by norm_num)) (mul_ne_zero
        (AnnulusLoop.squashPos_pos hl' _ _).ne' (AnnulusLoop.turnSpeed_pos _ _).ne')
      rw [he, neg_ne_zero]
      positivity
    rw [hside, det3E_smul_mid, hlev]
    refine fun h0 => hne ?_
    simp [det3E, Matrix.det_fin_three, vertical, cyl_apply_zero, cyl_apply_one, cyl_apply_two,
      (deriv_cyl_apply hP (d c) s).1, (deriv_cyl_apply hP (d c) s).2] at h0 ⊢
    refine h0.imp_right fun h0 => mul_eq_zero.1 ?_
    linear_combination -h0 - (P c (d c * s)).1 * d c * Real.sin_sq_add_cos_sq (d c * s)
  rw [bandClass_eq_of_transverse hb (W := fun _ _ => vertical) (fun _ => contDiff_const)
    (fun _ _ => rfl) hdet, Annulus.closureClass_eq_braidClass, AnnulusLoop.braidClass_mk,
    AnnulusLoop.wordClass,
    ← AnnulusLoop.loopClass_eq_of_confHomotopic hh hl' (isConfLoop_strandPos w)]
  refine AnnulusLoop.mk_eq_loopClass hl' ?_
  rw [← AnnulusLoop.points_curves hl' (existsUnique_sameCycle_cycleMin _), points_closedCurves,
    hlev]
  symm
  show (⋃ i : Fin 0, _) ∪ (⋃ j : Fin (numCycles (strandPerm w)), _) = _
  rw [iUnion_of_empty, empty_union]
  rfl

variable {R : Type*} [CommRing R] {v : Rˣ} {z : R}

/-- **The closed braid over the planar annulus** is the closure of the braid. -/
theorem bandValue_annulusPlane_braidBands
    (hb : IsBandsIn Annulus.region fun i p => annulusPlane (FramedAnnulus.braidBands w i p)) :
    bandValue Annulus.region v z _ hb =
      Annulus.braidClosure 1 v z (BraidGroup.mk n (FreeGroup.mk w)) := by
  rw [bandValue, bandClass_annulusPlane_braidBands w hb]
  rfl

end SkeinStructure.BandBridge
