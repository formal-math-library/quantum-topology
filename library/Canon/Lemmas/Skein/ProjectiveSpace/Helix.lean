/-
The helix bands of the tube of real projective three-space: one twist of the framing.
-/
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.TwicePuncturedDisc.HelixTwist
import Canon.Lemmas.Skein.ProjectiveSpace.Tube

/-!
# Helix bands in the tube

In the coordinates of the tube `Skein.RP3.tubeA` around the circle `w = 0` of real projective
three-space, the band over the curve of slope `(1, k)` of the torus at the negative levels is the
helix band `(s, t) ↦ (s, e^t cos 2πks, -e^t sin 2πks)`: a strip standing radially on a helix
about the first axis.  This file shows that in the Kauffman bracket skein module of the open
solid torus the framed knot of the helix band with `k = 1` is `(-A³)⁻¹` times the framed knot of
the straight band `k = 0`: the two cores are isotopic and the framings differ by one twist.

The helix is shrunk onto the axis through helices of smaller radii (`Skein.RP3.helix k u`); on
the axis the strip becomes a helicoid strip, which for `k = 1` turns once, clockwise in the plane
of the last two coordinates, as it advances along the axis.  The helicoid strip is the frame band
of the straight band along the axis turned by the angle `-2πs`, and a frame band which makes `m`
turns has `(-A³)^m` times the class of the frame band without turns
(`Skein.IsLatticeCover.exists_mk_frameBand_update`).

## Main definitions and results

* `Skein.RP3.helix`: the strips on the helices of decreasing radii;
  `Skein.RP3.isBandFamilyMod_helix`.
* `Skein.RP3.mk_link_helix_zero`: shrinking a helix band onto the axis does not change its class.
* `Skein.RP3.mk_link_helix_one`: the class of the helix band with one turn.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Real

noncomputable section

namespace Skein.RP3

open Skein.TwicePuncturedDisc (helixRadius hasDerivAt_helixRadius helixRadius_deriv_pos)

/-! ### The family of helix bands -/

/-- The family of strips which shrinks the helix band of `k` turns onto the axis of the tube: at
the time `u` the point `(s, t)` goes to the point at the height `s` along the first axis, at the
distance `helixRadius u t` from the axis, in the direction of polar angle `-2πks` of the plane of
the last two coordinates.  At `u = 0` it is the helix band of radius `e^t`, at `u = 1` a helicoid
strip about the axis. -/
def helix (k : ℤ) (u : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.1, helixRadius u x.2 * cos (2 * π * k * x.1),
    -(helixRadius u x.2 * sin (2 * π * k * x.1))]

/-- At the time `0` the family is the helix band of radius `e^t`. -/
theorem helix_zero_apply (k : ℤ) (s t : ℝ) :
    helix k 0 (s, t) = !₂[s, Real.exp t * cos (2 * π * k * s),
      -(Real.exp t * sin (2 * π * k * s))] := by
  simp [helix, helixRadius]

/-- The family is jointly smooth. -/
theorem contDiff_helix (k : ℤ) : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => helix k p.1 p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => helixRadius p.1 p.2.2 :=
    ((contDiff_const.sub hu).mul (Real.contDiff_exp.comp ht)).add (hu.mul (ht.div_const 8))
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * π * k * p.2.1 := contDiff_const.mul hs
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hs
  · exact hr.mul (Real.contDiff_cos.comp hang)
  · exact (hr.mul (Real.contDiff_sin.comp hang)).neg

/-- Each strip of the family is smooth. -/
theorem contDiff_helix_apply (k : ℤ) (u : ℝ) : ContDiff ℝ ∞ (helix k u) :=
  (contDiff_helix k).comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun x : ℝ × ℝ => (u, x))

/-- A vector lies in the lattice of the tube exactly if its first coordinate is an integer and
the other two vanish. -/
theorem mem_tubeLattice_iff (γ : EuclideanSpace ℝ (Fin 3)) :
    γ ∈ tubeLattice ↔ ∃ n : ℤ, γ 0 = n ∧ γ 1 = 0 ∧ γ 2 = 0 := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by simp, by simp, by simp⟩
  · rintro ⟨n, h0, h1, h2⟩
    refine ⟨n, ?_⟩
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1]
    · simp [h2]

/-- The strips advance by the period of the tube when the parameter along them advances by
`1`. -/
theorem helix_add_one_sub (k : ℤ) (u s t : ℝ) :
    helix k u (s + 1, t) - helix k u (s, t) ∈ tubeLattice := by
  rw [mem_tubeLattice_iff]
  have e : 2 * π * k * (s + 1) = 2 * π * k * s + k * (2 * π) := by ring
  refine ⟨1, ?_, ?_, ?_⟩
  · simp [helix]
  · simp [helix, e, cos_add_int_mul_two_pi]
  · simp [helix, e, sin_add_int_mul_two_pi]

/-- The height along the axis and the distance from the axis of a point of a strip: a left
inverse of the strips up to the radius. -/
def helixUnroll (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 0, p 1 * cos (2 * π * k * p 0) - p 2 * sin (2 * π * k * p 0))

/-- The coordinates of the points of a strip. -/
theorem helixUnroll_helix (k : ℤ) (u : ℝ) (x : ℝ × ℝ) :
    helixUnroll k (helix k u x) = (x.1, helixRadius u x.2) := by
  have h := cos_sq_add_sin_sq (2 * π * k * x.1)
  refine Prod.ext (by simp [helixUnroll, helix]) ?_
  simp only [helixUnroll, helix, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination helixRadius u x.2 * h

/-- The coordinates are smooth. -/
theorem contDiff_helixUnroll (k : ℤ) : ContDiff ℝ ∞ (helixUnroll k) := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hang : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * π * k * p 0 :=
    contDiff_const.mul h0
  exact h0.prodMk ((h1.mul (Real.contDiff_cos.comp hang)).sub
    (h2.mul (Real.contDiff_sin.comp hang)))

/-- The derivative of a strip is injective wherever the radius has nonzero derivative in the
transverse parameter. -/
theorem injective_fderiv_helix (k : ℤ) {u : ℝ} (s t : ℝ)
    (h : (1 - u) * Real.exp t + u * (1 / 8) ≠ 0) :
    Function.Injective (fderiv ℝ (helix k u) (s, t)) := by
  have hf : DifferentiableAt ℝ (helix k u) (s, t) :=
    (contDiff_helix_apply k u).differentiable (by simp) _
  have hg : DifferentiableAt ℝ (helixUnroll k) (helix k u (s, t)) :=
    (contDiff_helixUnroll k).differentiable (by simp) _
  have hcomp : HasFDerivAt (fun x : ℝ × ℝ => (x.1, helixRadius u x.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 - u) * Real.exp t + u * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    hasFDerivAt_fst.prodMk
      (HasDerivAt.comp_hasFDerivAt (h₂ := helixRadius u) (s, t) (hasDerivAt_helixRadius u t)
        hasFDerivAt_snd)
  have e : helixUnroll k ∘ helix k u = fun x : ℝ × ℝ => (x.1, helixRadius u x.2) :=
    funext (helixUnroll_helix k u)
  have key : (fderiv ℝ (helixUnroll k) (helix k u (s, t))).comp
      (fderiv ℝ (helix k u) (s, t)) =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 - u) * Real.exp t + u * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [← fderiv_comp _ hg hf, e, hcomp.fderiv]
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) key
  simp only [ContinuousLinearMap.comp_apply, hv, map_zero, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', smul_apply, ContinuousLinearMap.coe_snd',
    smul_eq_mul] at h1
  have h2 := (Prod.mk.injEq _ _ _ _).mp h1.symm
  exact Prod.ext h2.1 ((mul_eq_zero.1 h2.2).resolve_left h)

/-- For times between `0` and `1` the radius is injective in the transverse parameter. -/
theorem helixRadius_injective {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective (helixRadius u) := by
  have hmono : StrictMono (helixRadius u) := by
    intro t t' htt'
    have he := Real.exp_lt_exp.2 htt'
    unfold helixRadius
    rcases hu.2.eq_or_lt with h | h
    · rw [h]
      linarith
    · have h1 : (1 - u) * Real.exp t < (1 - u) * Real.exp t' :=
        mul_lt_mul_of_pos_left he (by linarith)
      have h2 : u * (t / 8) ≤ u * (t' / 8) := mul_le_mul_of_nonneg_left (by linarith) hu.1
      linarith
  exact hmono.injective

/-- For times between `0` and `1` the strips are bands modulo the lattice of the tube: helix
bands about the axis, or at the end a helicoid strip. -/
theorem isBandFamilyMod_helix (k : ℤ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamilyMod tubeLattice (fun _ : Fin 1 => helix k u) := by
  refine ⟨fun _ => contDiff_helix_apply k u, fun _ s t => helix_add_one_sub k u s t,
    fun _ s t _ => injective_fderiv_helix k s t (helixRadius_deriv_pos hu t).ne',
    fun i j s t s' t' _ _ h => ?_⟩
  rw [mem_tubeLattice_iff] at h
  obtain ⟨n, h0, h1, h2⟩ := h
  have hs : s - s' = n := by simpa [helix] using h0
  have hs' : 2 * π * k * s' = 2 * π * k * s - (k * n : ℤ) * (2 * π) := by
    push_cast
    rw [← hs]
    ring
  simp only [helix, hs', cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h1 h2
  have hc := cos_sq_add_sin_sq (2 * π * k * s)
  refine ⟨Subsingleton.elim _ _, helixRadius_injective hu ?_, -n, ?_⟩
  · linear_combination cos (2 * π * k * s) * h1 - sin (2 * π * k * s) * h2 -
      (helixRadius u t - helixRadius u t') * hc
  · push_cast
    linarith

/-! ### The straight band along the axis and the helicoid strip -/

/-- The strip with no turn at the end of the family is the straight band along the axis of the
tube, of half-width `1 / 8` in the direction of the second coordinate. -/
theorem helix_zero_one_eq (s t : ℝ) :
    helix 0 1 (s, t) = s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + t • !₂[0, 1 / 8, 0] := by
  ext i
  fin_cases i
  · simp [helix]
  · simp [helix, helixRadius]
    ring
  · simp [helix]

/-- The velocity of the core of the straight band. -/
theorem coreVel_helix_zero_one (i : Fin 1) (s : ℝ) :
    coreVel (fun _ : Fin 1 => helix 0 1) i s = !₂[1, 0, 0] := by
  have h1 := hasDerivAt_fst_of_contDiff (contDiff_helix_apply 0 1) s 0
  have h2 : HasDerivAt (fun r : ℝ => helix 0 1 (r, 0))
      (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) s := by
    have e : (fun r : ℝ => helix 0 1 (r, 0)) =
        fun r : ℝ => r • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
      funext r
      rw [helix_zero_one_eq, zero_smul, add_zero]
    rw [e]
    simpa using (hasDerivAt_id s).smul_const (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
  exact h1.unique h2

/-- The derivative of the straight band across its core. -/
theorem coreField_helix_zero_one (i : Fin 1) (s : ℝ) :
    coreField (fun _ : Fin 1 => helix 0 1) i s = !₂[0, 1 / 8, 0] := by
  have h1 := hasDerivAt_snd_of_contDiff (contDiff_helix_apply 0 1) s 0
  have h2 : HasDerivAt (fun r : ℝ => helix 0 1 (s, r))
      (!₂[0, 1 / 8, 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (fun r : ℝ => helix 0 1 (s, r)) = fun r : ℝ =>
        s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + r • !₂[0, 1 / 8, 0] :=
      funext fun r => helix_zero_one_eq s r
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[0, 1 / 8, 0] : EuclideanSpace ℝ (Fin 3))).const_add
        (s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
  exact h1.unique h2

/-- The normal of the straight band turned by the angle `θ`: the direction of polar angle `θ`
in the plane of the last two coordinates, counterclockwise. -/
theorem frameField_helix_zero_one (θ : Fin 1 → ℝ → ℝ) (i : Fin 1) (s : ℝ) :
    frameField (fun _ : Fin 1 => helix 0 1) θ i s =
      !₂[0, cos (θ i s) / 8, sin (θ i s) / 8] := by
  have hT : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  rw [frameField, coreNormal, coreVel_helix_zero_one, coreField_helix_zero_one]
  ext k
  fin_cases k
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring

/-- The helicoid strip with one turn at the end of the family is affine in its transverse
parameter. -/
theorem helix_one_one_eq (s t : ℝ) :
    helix 1 1 (s, t) = s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
      t • !₂[0, cos (2 * π * s) / 8, -(sin (2 * π * s) / 8)] := by
  ext i
  fin_cases i
  · simp [helix]
  · simp [helix, helixRadius]
    ring
  · simp [helix, helixRadius]
    ring

/-- The derivative of the helicoid strip with one turn across its core: the direction of polar
angle `-2πs` in the plane of the last two coordinates. -/
theorem coreField_helix_one_one (i : Fin 1) (s : ℝ) :
    coreField (fun _ : Fin 1 => helix 1 1) i s =
      !₂[0, cos (2 * π * s) / 8, -(sin (2 * π * s) / 8)] := by
  have h1 := hasDerivAt_snd_of_contDiff (contDiff_helix_apply 1 1) s 0
  have h2 : HasDerivAt (fun r : ℝ => helix 1 1 (s, r))
      (!₂[0, cos (2 * π * s) / 8, -(sin (2 * π * s) / 8)] : EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (fun r : ℝ => helix 1 1 (s, r)) = fun r : ℝ =>
        s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) +
          r • !₂[0, cos (2 * π * s) / 8, -(sin (2 * π * s) / 8)] :=
      funext fun r => helix_one_one_eq s r
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[0, cos (2 * π * s) / 8, -(sin (2 * π * s) / 8)] :
        EuclideanSpace ℝ (Fin 3))).const_add (s • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)))
  exact h1.unique h2

/-! ### The twist -/

variable {R : Type*} [CommRing R]

/-- Shrinking a helix band onto the axis of the tube does not change the class of the framed
knot it covers in the open solid torus. -/
theorem mk_link_helix_zero (A : Rˣ) (k : ℤ) :
    SkeinModule.mk (modelOrientation.restrictOpens openSolidA) R A
        (isLatticeCover_tubeA.link (isBandFamilyMod_helix k (left_mem_Icc.2 zero_le_one))) =
      SkeinModule.mk (modelOrientation.restrictOpens openSolidA) R A
        (isLatticeCover_tubeA.link (isBandFamilyMod_helix k (right_mem_Icc.2 zero_le_one))) :=
  SkeinModule.mk_eq_of_isotopic _ R A
    (isLatticeCover_tubeA.isotopic_of_isBandGermMod (F := fun u _ => helix k u)
      (fun _ => contDiff_helix k) (fun _ hu => (isBandFamilyMod_helix k hu).isBandGermMod)
      (isBandFamilyMod_helix k (left_mem_Icc.2 zero_le_one))
      (isBandFamilyMod_helix k (right_mem_Icc.2 zero_le_one)) rfl rfl)

/-- **One twist of the framing of the core of the solid torus.**  In the Kauffman bracket skein
module of the open solid torus `|w| < |z|` of projective space, the class of the framed knot
covered by the helix band with one turn is `(-A³)⁻¹` times the class of the framed knot covered
by the straight band.  Both shrink onto the axis of the tube, where the first becomes a helicoid
strip, which makes one full turn clockwise about the axis in the plane of the last two
coordinates, against the orientation of the tube. -/
theorem mk_link_helix_one (A : Rˣ) :
    SkeinModule.mk (modelOrientation.restrictOpens openSolidA) R A
        (isLatticeCover_tubeA.link (isBandFamilyMod_helix 1 (left_mem_Icc.2 zero_le_one))) =
      (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) •
        SkeinModule.mk (modelOrientation.restrictOpens openSolidA) R A
          (isLatticeCover_tubeA.link (isBandFamilyMod_helix 0 (left_mem_Icc.2 zero_le_one))) := by
  have hπ := isLatticeCover_tubeA
  have hb := isBandFamilyMod_helix 0 (right_mem_Icc.2 (zero_le_one' ℝ))
  have hb' := isBandFamilyMod_helix 1 (right_mem_Icc.2 (zero_le_one' ℝ))
  have hg := hb.isBandGermMod
  -- the helicoid strip is the frame band of the straight band turned by the angle `-2πs`
  have hθ₁ : IsAngleSystem (fun (_ : Fin 1) (τ : ℝ) => -(2 * π * τ)) (fun _ => -1) :=
    ⟨fun _ => (contDiff_const.mul contDiff_id).neg, fun _ τ => by
      push_cast
      ring⟩
  obtain ⟨ε, hε, hband⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hg hθ₁
  have h₁ := hband ε hε le_rfl
  have hcore : ∀ (_ : Fin 1) (s : ℝ), helix 1 1 (s, 0) = helix 0 1 (s, 0) := by
    intro _ s
    rw [helix_one_one_eq, helix_zero_one_eq, zero_smul, zero_smul]
  have hpos : ∀ (i : Fin 1) (s : ℝ), 0 < ⟪coreField (fun _ : Fin 1 => helix 1 1) i s,
      frameField (fun _ : Fin 1 => helix 0 1)
        (fun (_ : Fin 1) (τ : ℝ) => -(2 * π * τ)) i s⟫_ℝ := by
    intro i s
    rw [coreField_helix_one_one, frameField_helix_zero_one, Knot.inner_eq_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, cos_neg, sin_neg]
    have hc := cos_sq_add_sin_sq (2 * π * s)
    nlinarith
  have e1 := hπ.isotopic_link_frameBand_of_inner_pos hb hb' hcore hθ₁ hε h₁ hpos
  -- one full turn of the frame band
  obtain ⟨θ', w', h, h', hw', hθ', hmk⟩ := hπ.exists_mk_frameBand_update
    preserves_tubeA R A hg (isAngleSystem_zero (n := 1)) 0 rfl (-1)
  have hk : Function.update (0 : Fin 1 → ℤ) 0 (-1) = fun _ => -1 := by
    funext i
    fin_cases i
    simp
  rw [hk] at hθ'
  have e2 := hπ.isotopic_frameBand hg hθ₁ hθ' hε hw' h₁ h'
  have e3 := hπ.isotopic_link_frameBand_zero hb hw' h
  rw [mk_link_helix_zero A 1, mk_link_helix_zero A 0, SkeinModule.mk_eq_of_isotopic _ R A e1,
    SkeinModule.mk_eq_of_isotopic _ R A e2, hmk, SkeinModule.mk_eq_of_isotopic _ R A e3]

end Skein.RP3
