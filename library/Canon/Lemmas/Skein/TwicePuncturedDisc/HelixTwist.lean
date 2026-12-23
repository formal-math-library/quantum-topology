/-
The helix band of slope `(1, 1)` of the torus shell is the outer loop with one twist of its
framing.
-/
import Canon.Lemmas.Skein.CoverTwist
import Canon.Lemmas.Skein.TwicePuncturedDisc.Loops
import Canon.Lemmas.Skein.TwicePuncturedDisc.Shell

/-!
# One twist of the framing of the outer loop

The curve of slope `(1, 1)` of the torus shell around the outer loop of the twice-punctured disc
(`Skein.TwicePuncturedDisc.shell`) runs once along the outer loop and once around it.  In the
coordinates of the collar covering its band is the helix band `helixBand 1 1`, a strip standing
radially on a helix about the third axis.  This file shows that in the Kauffman bracket skein
module the framed knot it covers is the outer loop with one negative twist of its framing: its
class is `(-A³)⁻¹` times the class of the outer loop.  No condition on `A` is needed, so the
result also covers the parameters with `A⁴ = 1`, where the twist formula of the torus
(`Skein.thread_comp_torusSlopeBand_one_one`) does not apply.

The helix is shrunk onto the axis through helices of smaller radii
(`Skein.TwicePuncturedDisc.helixFamily`); on the axis the strip becomes a helicoid strip, which
turns once, clockwise in the plane of the first two coordinates, as it advances along the axis.
The helicoid strip is the frame band of the straight band along the axis
(`Skein.TwicePuncturedDisc.axisBand`, which covers the band of the outer loop) turned by the
angle `-2πs`, and a frame band which makes `m` turns has `(-A³)^m` times the class of the frame
band without turns (`Skein.IsLatticeCover.exists_mk_frameBand_update`).

## Main definitions and results

* `Skein.TwicePuncturedDisc.helixFamily`: the strips on the helices of decreasing radii.
* `Skein.TwicePuncturedDisc.axisBand`: the straight band along the axis.
* `Skein.TwicePuncturedDisc.mk_link_helixBand`: the class of the framed knot of the helix band.
* `Skein.TwicePuncturedDisc.thread_X_helix_one_one`: the same for threadings of `X`.
-/

open scoped Manifold ContDiff InnerProductSpace
open Set Real Polynomial

noncomputable section

namespace Skein.TwicePuncturedDisc

/-! ### From the helix to the helicoid -/

/-- The radius at the time `u` of the family which shrinks the helix of radius `exp t` onto the
axis: `exp t` at `u = 0` and `t / 8` at `u = 1`. -/
def helixRadius (u t : ℝ) : ℝ := (1 - u) * Real.exp t + u * (t / 8)

/-- The family of strips which shrinks the helix band of slope `(1, 1)` onto the axis of the
collar covering: at the time `u` the point `(s, t)` goes to the point at the height `s` along
the axis, at the distance `helixRadius u t` from the axis, in the direction of polar angle
`-2πs`.  At `u = 0` it is the helix band, at `u = 1` a helicoid strip about the axis. -/
def helixFamily (u : ℝ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[helixRadius u x.2 * cos (2 * π * x.1), -(helixRadius u x.2 * sin (2 * π * x.1)), x.1]

/-- At the time `0` the family is the helix band of slope `(1, 1)`. -/
theorem helixFamily_zero : helixFamily 0 = helixBand 1 1 := by
  funext x
  simp [helixFamily, helixBand, helixRadius]

/-- The derivative of the radius in the transverse parameter. -/
theorem hasDerivAt_helixRadius (u t : ℝ) :
    HasDerivAt (helixRadius u) ((1 - u) * Real.exp t + u * (1 / 8)) t :=
  ((Real.hasDerivAt_exp t).const_mul (1 - u)).add (((hasDerivAt_id t).div_const 8).const_mul u)

/-- For times between `0` and `1` the radius increases in the transverse parameter. -/
theorem helixRadius_deriv_pos {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < (1 - u) * Real.exp t + u * (1 / 8) := by
  have he := Real.exp_pos t
  rcases hu.2.eq_or_lt with h | h
  · rw [h]
    norm_num
  · have h1 : 0 < (1 - u) * Real.exp t := mul_pos (by linarith) he
    have h2 : 0 ≤ u * (1 / 8) := mul_nonneg hu.1 (by norm_num)
    linarith

/-- The family is jointly smooth. -/
theorem contDiff_helixFamily :
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => helixFamily p.1 p.2 := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.1 := contDiff_fst
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => helixRadius p.1 p.2.2 :=
    ((contDiff_const.sub hu).mul (Real.contDiff_exp.comp ht)).add (hu.mul (ht.div_const 8))
  have hang : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * π * p.2.1 := contDiff_const.mul hs
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact hr.mul (Real.contDiff_cos.comp hang)
  · exact (hr.mul (Real.contDiff_sin.comp hang)).neg
  · exact hs

/-- Each strip of the family is smooth. -/
theorem contDiff_helixFamily_apply (u : ℝ) : ContDiff ℝ ∞ (helixFamily u) :=
  contDiff_helixFamily.comp
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ fun x : ℝ × ℝ => (u, x))

/-- The strips advance by the period of the collar covering when the parameter along them
advances by `1`. -/
theorem helixFamily_add_one_sub (u s t : ℝ) :
    helixFamily u (s + 1, t) - helixFamily u (s, t) ∈ collarLattice := by
  rw [mem_collarLattice_iff]
  have e : 2 * π * (s + 1) = 2 * π * s + 2 * π := by ring
  refine ⟨1, ?_, ?_, ?_⟩
  · simp [helixFamily, e]
  · simp [helixFamily, e]
  · simp [helixFamily]

/-- The height along the axis and the distance from the axis of a point of a strip: a left
inverse of the strips up to the radius. -/
def helixUnroll (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ :=
  (p 2, p 0 * cos (2 * π * p 2) - p 1 * sin (2 * π * p 2))

/-- The coordinates of the points of a strip. -/
theorem helixUnroll_helixFamily (u : ℝ) (x : ℝ × ℝ) :
    helixUnroll (helixFamily u x) = (x.1, helixRadius u x.2) := by
  have h := cos_sq_add_sin_sq (2 * π * x.1)
  refine Prod.ext (by simp [helixUnroll, helixFamily]) ?_
  simp only [helixUnroll, helixFamily, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  linear_combination helixRadius u x.2 * h

/-- The coordinates are smooth. -/
theorem contDiff_helixUnroll : ContDiff ℝ ∞ helixUnroll := by
  have h0 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 1 :=
    (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have h2 : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p 2 :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  have hang : ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => 2 * π * p 2 :=
    contDiff_const.mul h2
  exact h2.prodMk ((h0.mul (Real.contDiff_cos.comp hang)).sub
    (h1.mul (Real.contDiff_sin.comp hang)))

/-- The derivative of a strip is injective wherever the radius has nonzero derivative in the
transverse parameter. -/
theorem injective_fderiv_helixFamily {u : ℝ} (s t : ℝ)
    (h : (1 - u) * Real.exp t + u * (1 / 8) ≠ 0) :
    Function.Injective (fderiv ℝ (helixFamily u) (s, t)) := by
  have hf : DifferentiableAt ℝ (helixFamily u) (s, t) :=
    (contDiff_helixFamily_apply u).differentiable (by simp) _
  have hg : DifferentiableAt ℝ helixUnroll (helixFamily u (s, t)) :=
    contDiff_helixUnroll.differentiable (by simp) _
  have hcomp : HasFDerivAt (fun x : ℝ × ℝ => (x.1, helixRadius u x.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 - u) * Real.exp t + u * (1 / 8)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    hasFDerivAt_fst.prodMk
      (HasDerivAt.comp_hasFDerivAt (h₂ := helixRadius u) (s, t) (hasDerivAt_helixRadius u t)
        hasFDerivAt_snd)
  have e : helixUnroll ∘ helixFamily u = fun x : ℝ × ℝ => (x.1, helixRadius u x.2) :=
    funext (helixUnroll_helixFamily u)
  have key : (fderiv ℝ helixUnroll (helixFamily u (s, t))).comp
      (fderiv ℝ (helixFamily u) (s, t)) =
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

/-- For times between `0` and `1` the strips are germs of bands modulo the lattice of the collar
covering: their cores are helices about the axis, or the axis itself. -/
theorem isBandGermMod_helixFamily {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandGermMod collarLattice (fun _ : Fin 1 => helixFamily u) := by
  refine ⟨fun _ => contDiff_helixFamily_apply u, fun _ s t => helixFamily_add_one_sub u s t,
    fun _ s => injective_fderiv_helixFamily s 0 (helixRadius_deriv_pos hu 0).ne',
    fun i j s s' h => ?_⟩
  rw [mem_collarLattice_iff] at h
  obtain ⟨k, -, -, h2⟩ := h
  have hs : s - s' = k := by simpa [helixFamily] using h2
  refine ⟨Subsingleton.elim _ _, -k, ?_⟩
  push_cast
  linarith

/-- The helicoid strip at the end of the family is a band modulo the lattice of the collar
covering. -/
theorem isBandFamilyMod_helixFamily_one :
    IsBandFamilyMod collarLattice (fun _ : Fin 1 => helixFamily 1) := by
  refine ⟨fun _ => contDiff_helixFamily_apply 1, fun _ s t => helixFamily_add_one_sub 1 s t,
    fun _ s t _ => injective_fderiv_helixFamily s t (by norm_num),
    fun i j s t s' t' _ _ h => ?_⟩
  rw [mem_collarLattice_iff] at h
  obtain ⟨k, h0, h1, h2⟩ := h
  have hs : s - s' = k := by simpa [helixFamily] using h2
  have hs' : 2 * π * s' = 2 * π * s - k * (2 * π) := by
    rw [← hs]
    ring
  have hr : ∀ r : ℝ, helixRadius 1 r = r / 8 := fun r => by simp [helixRadius]
  simp only [helixFamily, hr, hs', cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi,
    PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have hc := cos_sq_add_sin_sq (2 * π * s)
  refine ⟨Subsingleton.elim _ _, ?_, -k, ?_⟩
  · linear_combination 8 * cos (2 * π * s) * h0 - 8 * sin (2 * π * s) * h1 - (t - t') * hc
  · push_cast
    linarith

/-- The helix band of slope `(1, 1)` is a band modulo the lattice of the collar covering: its
image is the image under the shell of the band over the curve of slope `(1, 1)` of the torus. -/
theorem isBandFamilyMod_helixBand :
    IsBandFamilyMod collarLattice (fun _ : Fin 1 => helixBand 1 1) := by
  have h := (isBandFamily_torusSlopeBand (isCoprime_one_left :
    IsCoprime (1 : ℤ) 1)).comp_of_preserves contMDiff_shell injective_shell preserves_shell
  simp only [shell_torusSlopeBand] at h
  exact isLatticeCover_collarCover.isBandFamilyMod_of_isBandFamily
    (fun _ => helixFamily_zero ▸ contDiff_helixFamily_apply 0) h

/-! ### The straight band along the axis -/

/-- The straight band along the axis of the collar covering, of half-width `1 / 4` in the
direction of the first coordinate: it covers the band of the outer loop. -/
def axisBand (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x.2 / 4, 0, x.1]

/-- The straight band covers the band of the outer loop. -/
theorem collarCover_axisBand : (fun (_ : Fin 1) p => collarCover (axisBand p)) =
    fun _ => outerLoop :=
  funext fun _ => funext collarCover_straight

/-- The straight band is affine. -/
theorem axisBand_eq (s t : ℝ) :
    axisBand (s, t) =
      s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) + t • !₂[1 / 4, 0, 0] := by
  ext i
  fin_cases i
  · simp [axisBand]
    ring
  · simp [axisBand]
  · simp [axisBand]

/-- The straight band is smooth. -/
theorem contDiff_axisBand : ContDiff ℝ ∞ axisBand := by
  have e : axisBand = fun x : ℝ × ℝ =>
      x.1 • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) + x.2 • !₂[1 / 4, 0, 0] :=
    funext fun x => axisBand_eq x.1 x.2
  rw [e]
  exact (contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

/-- The straight band is a band modulo the lattice of the collar covering. -/
theorem isBandFamilyMod_axisBand : IsBandFamilyMod collarLattice (fun _ : Fin 1 => axisBand) :=
  isLatticeCover_collarCover.isBandFamilyMod_of_isBandFamily (fun _ => contDiff_axisBand)
    (collarCover_axisBand ▸ isBandFamily_outerLoop)

/-- The velocity of the core of the straight band. -/
theorem coreVel_axisBand (i : Fin 1) (s : ℝ) :
    coreVel (fun _ : Fin 1 => axisBand) i s = !₂[0, 0, 1] := by
  have h1 := hasDerivAt_fst_of_contDiff contDiff_axisBand s 0
  have h2 : HasDerivAt (fun r : ℝ => axisBand (r, 0))
      (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) s := by
    have e : (fun r : ℝ => axisBand (r, 0)) =
        fun r : ℝ => r • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) := by
      funext r
      rw [axisBand_eq, zero_smul, add_zero]
    rw [e]
    simpa using (hasDerivAt_id s).smul_const (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))
  exact h1.unique h2

/-- The derivative of the straight band across its core. -/
theorem coreField_axisBand (i : Fin 1) (s : ℝ) :
    coreField (fun _ : Fin 1 => axisBand) i s = !₂[1 / 4, 0, 0] := by
  have h1 := hasDerivAt_snd_of_contDiff contDiff_axisBand s 0
  have h2 : HasDerivAt (fun r : ℝ => axisBand (s, r))
      (!₂[1 / 4, 0, 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (fun r : ℝ => axisBand (s, r)) = fun r : ℝ =>
        s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) + r • !₂[1 / 4, 0, 0] :=
      funext fun r => axisBand_eq s r
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[1 / 4, 0, 0] : EuclideanSpace ℝ (Fin 3))).const_add
        (s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
  exact h1.unique h2

/-- The normal of the straight band turned by the angle `θ`: the direction of polar angle `θ`
in the plane of the first two coordinates, counterclockwise. -/
theorem frameField_axisBand (θ : Fin 1 → ℝ → ℝ) (i : Fin 1) (s : ℝ) :
    frameField (fun _ : Fin 1 => axisBand) θ i s =
      !₂[cos (θ i s) / 4, sin (θ i s) / 4, 0] := by
  have hT : ‖(!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp
  rw [frameField, coreNormal, coreVel_axisBand, coreField_axisBand]
  ext k
  fin_cases k
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]
    ring
  · simp [Knot.normalRot, Knot.normalQuarter, Knot.normalPart, Knot.cross, hT, PiLp.inner_apply,
      Fin.sum_univ_three]

/-- The helicoid strip at the end of the family is affine in its transverse parameter. -/
theorem helixFamily_one_eq (s t : ℝ) :
    helixFamily 1 (s, t) = s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +
      t • !₂[cos (2 * π * s) / 8, -(sin (2 * π * s) / 8), 0] := by
  ext i
  fin_cases i
  · simp [helixFamily, helixRadius]
    ring
  · simp [helixFamily, helixRadius]
    ring
  · simp [helixFamily]

/-- The derivative of the helicoid strip across its core: the direction of polar angle `-2πs`
in the plane of the first two coordinates. -/
theorem coreField_helixFamily_one (i : Fin 1) (s : ℝ) :
    coreField (fun _ : Fin 1 => helixFamily 1) i s =
      !₂[cos (2 * π * s) / 8, -(sin (2 * π * s) / 8), 0] := by
  have h1 := hasDerivAt_snd_of_contDiff (contDiff_helixFamily_apply 1) s 0
  have h2 : HasDerivAt (fun r : ℝ => helixFamily 1 (s, r))
      (!₂[cos (2 * π * s) / 8, -(sin (2 * π * s) / 8), 0] : EuclideanSpace ℝ (Fin 3)) 0 := by
    have e : (fun r : ℝ => helixFamily 1 (s, r)) = fun r : ℝ =>
        s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)) +
          r • !₂[cos (2 * π * s) / 8, -(sin (2 * π * s) / 8), 0] :=
      funext fun r => helixFamily_one_eq s r
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (!₂[cos (2 * π * s) / 8, -(sin (2 * π * s) / 8), 0] :
        EuclideanSpace ℝ (Fin 3))).const_add (s • (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3)))
  exact h1.unique h2

/-! ### The twist -/

variable {R : Type*} [CommRing R]

/-- **One twist of the framing of the outer loop.**  In the Kauffman bracket skein module of the
thickened twice-punctured disc, the class of the framed knot covered by the helix band of slope
`(1, 1)` is `(-A³)⁻¹` times the class of the framed knot covered by the straight band along the
axis.  The helix shrinks onto the axis, where it becomes a helicoid strip, which makes one full
turn clockwise about the axis in the plane of the first two coordinates, against the orientation
of the collar covering. -/
theorem mk_link_helixBand (A : Rˣ) :
    SkeinModule.mk (thickenedOrientation orientation) R A
        (isLatticeCover_collarCover.link isBandFamilyMod_helixBand) =
      (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) •
        SkeinModule.mk (thickenedOrientation orientation) R A
          (isLatticeCover_collarCover.link isBandFamilyMod_axisBand) := by
  have hπ := isLatticeCover_collarCover
  have hb := isBandFamilyMod_axisBand
  have hb' := isBandFamilyMod_helixFamily_one
  have hg := hb.isBandGermMod
  -- the helix shrinks onto the axis
  have e0 : (hπ.link isBandFamilyMod_helixBand).IsotopicB (hπ.link hb') := by
    refine hπ.isotopic_of_isBandGermMod (F := fun u _ => helixFamily u)
      (fun _ => contDiff_helixFamily) (fun u hu => isBandGermMod_helixFamily hu) ?_ hb' ?_ rfl
    · show IsBandFamilyMod collarLattice (fun _ : Fin 1 => helixFamily 0)
      rw [helixFamily_zero]
      exact isBandFamilyMod_helixBand
    · show _ = collarCover '' bandSet (fun _ : Fin 1 => helixFamily 0)
      rw [helixFamily_zero]
      rfl
  -- the helicoid strip is the frame band of the straight band turned by the angle `-2πs`
  have hθ₁ : IsAngleSystem (fun (_ : Fin 1) (τ : ℝ) => -(2 * π * τ)) (fun _ => -1) :=
    ⟨fun _ => (contDiff_const.mul contDiff_id).neg, fun _ τ => by
      push_cast
      ring⟩
  obtain ⟨ε, hε, hband⟩ := hπ.exists_pos_forall_isBandFamilyMod_frameBand hg hθ₁
  have h₁ := hband ε hε le_rfl
  have hcore : ∀ (_ : Fin 1) (s : ℝ), helixFamily 1 (s, 0) = axisBand (s, 0) := by
    intro _ s
    rw [helixFamily_one_eq, axisBand_eq, zero_smul, zero_smul]
  have hpos : ∀ (i : Fin 1) (s : ℝ), 0 < ⟪coreField (fun _ : Fin 1 => helixFamily 1) i s,
      frameField (fun _ : Fin 1 => axisBand)
        (fun (_ : Fin 1) (τ : ℝ) => -(2 * π * τ)) i s⟫_ℝ := by
    intro i s
    rw [coreField_helixFamily_one, frameField_axisBand, Knot.inner_eq_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, cos_neg, sin_neg]
    have hc := cos_sq_add_sin_sq (2 * π * s)
    nlinarith
  have e1 := hπ.isotopic_link_frameBand_of_inner_pos hb hb' hcore hθ₁ hε h₁ hpos
  -- one full turn of the frame band
  obtain ⟨θ', w', h, h', hw', hθ', hmk⟩ := hπ.exists_mk_frameBand_update
    preserves_collarCover R A hg (isAngleSystem_zero (n := 1)) 0 rfl (-1)
  have hk : Function.update (0 : Fin 1 → ℤ) 0 (-1) = fun _ => -1 := by
    funext i
    fin_cases i
    simp
  rw [hk] at hθ'
  have e2 := hπ.isotopic_frameBand hg hθ₁ hθ' hε hw' h₁ h'
  have e3 := hπ.isotopic_link_frameBand_zero hb hw' h
  rw [SkeinModule.mk_eq_of_isotopic _ R A e0, SkeinModule.mk_eq_of_isotopic _ R A e1,
    SkeinModule.mk_eq_of_isotopic _ R A e2, hmk, SkeinModule.mk_eq_of_isotopic _ R A e3]

/-- **The curve of slope `(1, 1)` of the torus shell.**  Threading `X` along the image under the
collar covering of the helix band of slope `(1, 1)`, the band over the curve of slope `(1, 1)` of
the torus shell around the outer loop, is `(-A³)⁻¹` times threading `X` along the outer loop:
the curve is the outer loop with one negative twist of its framing. -/
theorem thread_X_helix_one_one (A : Rˣ) :
    threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
        (fun _ x => collarCover (helixBand 1 1 x)) =
      (((-(A ^ 3)) ^ (-1 : ℤ) : Rˣ) : R) •
        threadFamily (thickenedOrientation orientation) A (fun _ : Fin 1 => (X : R[X]))
          (fun _ => outerLoop) := by
  have hπ := isLatticeCover_collarCover
  rw [thread_X _ A (hπ.isBandFamily isBandFamilyMod_helixBand)
      (hπ.link isBandFamilyMod_helixBand) (bandSet_comp collarCover _).symm,
    thread_X _ A isBandFamily_outerLoop (hπ.link isBandFamilyMod_axisBand)
      (by rw [← collarCover_axisBand]; exact (bandSet_comp collarCover _).symm)]
  exact mk_link_helixBand A

end Skein.TwicePuncturedDisc
