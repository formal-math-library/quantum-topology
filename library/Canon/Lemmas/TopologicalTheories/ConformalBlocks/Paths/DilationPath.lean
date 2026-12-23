/-
The path which dilates the coordinates of a pointed curve.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Lemmas.ConformalBlock.Coordinates.Biholomorphism

/-!
# The dilation path

Multiplying the coordinate at each point of a pointed curve by `exp (a t)`, for real numbers `a`,
is a smooth path; the zero vector field with the series `a s` is a motion of it.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.dilation`: the path.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.isSmoothPath_dilation`: the path is smooth.
* `FarTopology.ConformalBlocks.PointedCurve.isMotion_dilation`: its motion.
-/

open BordismB CFT HahnSeries Set Filter
open scoped Manifold ContDiff Topology TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks

variable {S : MarkedSurface} {m : ℕ}

namespace PointedCurve

/-- A chart of the complex structure is smooth for the structure of the surface. -/
theorem contMDiffOn_of_mem_maximalAtlas_curve (C : ComplexStructure S.surface)
    {e : OpenPartialHomeomorph C.Curve ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve) :
    ContMDiffOn (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ e e.source := by
  intro x hx
  let χ := chartAt ℂ (M := C.Curve) x
  have hχ : χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.Curve := IsManifold.chart_mem_maximalAtlas
      (M := C.Curve) x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ (M := C.Curve) x
  have hg : ContDiffOn ℂ ω (χ.symm.trans e) (χ.symm.trans e).source := by
    have h := IsManifold.compatible_of_mem_maximalAtlas hχ he
    simpa [contDiffPregroupoid] using h.1
  have hmem : χ x ∈ (χ.symm.trans e).source := by
    refine ⟨χ.map_source hxχ, ?_⟩
    show χ.symm (χ x) ∈ e.source
    rwa [χ.left_inv hxχ]
  have hgx : ContDiffAt ℝ ∞ (χ.symm.trans e) (χ x) :=
    (((hg.of_le le_top).contDiffAt ((χ.symm.trans e).open_source.mem_nhds hmem)).restrict_scalars ℝ)
  have hc : ContMDiffAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) ∞ χ x :=
    (C.contMDiffOn_chart χ (chart_mem_atlas ℂ (M := C.Curve) x)).contMDiffAt
      (χ.open_source.mem_nhds hxχ)
  refine ((hgx.comp_contMDiffAt hc).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [χ.open_source.mem_nhds hxχ] with y hy
  exact congrArg e (χ.left_inv hy).symm

/-- The coordinate at a point is smooth on its domain. -/
theorem contMDiffOn_coord (c : PointedCurve S m) (i : PointIndex S m) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (c.coord i) (c.coordDomain i) :=
  contMDiffOn_of_mem_maximalAtlas_curve c.complexStructure (c.insertion.2 i).1

/-- The factor by which a dilation multiplies the coordinates. -/
def dilationFactor (a t : ℝ) : ℂ :=
  (Real.exp (a * t) : ℂ)

/-- The factor of a dilation is not zero. -/
theorem dilationFactor_ne_zero (a t : ℝ) : dilationFactor a t ≠ 0 := by
  simp [dilationFactor]

variable (c : PointedCurve S m) (a : PointIndex S m → ℝ)

/-- The points with the coordinates multiplied by the factors of time `t`. -/
def dilatedInsertion (t : ℝ) : InsertionData c.complexStructure.Curve (PointIndex S m) :=
  ⟨(c.insertion.1.1, fun i => (c.insertion.coord i).transHomeomorph
      (Homeomorph.mulLeft₀ (dilationFactor (a i) t) (dilationFactor_ne_zero _ _))), fun i => by
    obtain ⟨hA, hs, h0⟩ := c.insertion.2 i
    refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hs, ?_⟩
    · exact ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hA))
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hA).comp
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun z hz => hz
    · exact (congrArg (fun z => dilationFactor (a i) t * z) h0).trans (mul_zero _)⟩

/-- The coordinates of the dilated insertion are the multiples. -/
theorem coord_dilatedInsertion (t : ℝ) (i : PointIndex S m) (y : S.surface.carrier) :
    (c.dilatedInsertion a t).coord i y = dilationFactor (a i) t * c.coord i y :=
  rfl

/-- **The dilation path**: the same curve and points, the coordinate at the point `i` multiplied
by `exp (a i * t)` at time `t`. -/
def dilation (t : ℝ) : PointedCurve S m where
  complexStructure := c.complexStructure
  insertion := c.dilatedInsertion a t
  point_inl := c.point_inl
  exists_point_mem := c.exists_point_mem
  coord_ray := fun p v hv hp => by
    obtain ⟨him, hre⟩ := c.coord_ray p v hv hp
    have hd : MDifferentiableAt (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (.inl p))
        (p : S.surface.carrier) := by
      by_contra h
      have h0 : mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (c.insertion.coord (.inl p))
          (p : S.surface.carrier) = 0 := mfderiv_zero_of_not_mdifferentiableAt h
      rw [h0] at hre
      exact lt_irrefl _ hre
    have e := hd.hasMFDerivAt.const_smul (Real.exp (a (.inl p) * t))
    have hfun : Real.exp (a (.inl p) * t) • c.coord (.inl p) =
        fun y => (c.dilatedInsertion a t).coord (.inl p) y :=
      funext fun y => (Complex.real_smul ..).trans (c.coord_dilatedInsertion a t (.inl p) y).symm
    rw [hfun] at e
    have hv' : mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ)
        ((c.dilatedInsertion a t).coord (.inl p)) (p : S.surface.carrier) v =
          Real.exp (a (.inl p) * t) •
            mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) (c.coord (.inl p))
              (p : S.surface.carrier) v := congrArg (fun A => A v) e.mfderiv
    refine ⟨?_, ?_⟩
    · rw [hv']
      exact (Complex.smul_im _ _).trans ((congrArg (_ • ·) him).trans (smul_zero _))
    · rw [hv']
      refine (mul_pos (Real.exp_pos (a (.inl p) * t)) hre).trans_eq ?_
      exact ((Complex.smul_re _ _).trans (smul_eq_mul ..)).symm

/-- At every time the coordinates are the multiples. -/
theorem coord_dilation (t : ℝ) (i : PointIndex S m) :
    (c.dilation a t).coord i = fun y => dilationFactor (a i) t * c.coord i y :=
  rfl

/-- A chart of the curve is a coordinate of the family, constant in time. -/
theorem isCoordinateFamilyAt_dilation (t : ℝ) (x : S.surface.carrier) :
    IsCoordinateFamilyAt (c.dilation a)
      (fun _ => (chartAt ℂ (M := c.complexStructure.Curve) x : S.surface.carrier → ℂ)) t x := by
  let χ := chartAt ℂ (M := c.complexStructure.Curve) x
  have hxχ : x ∈ χ.source := mem_chart_source ℂ (M := c.complexStructure.Curve) x
  refine ⟨univ ×ˢ χ.source, (isOpen_univ.prod χ.open_source).mem_nhds ⟨trivial, hxχ⟩, ?_,
    fun τ y hy => mdifferentiableAt_atlas (chart_mem_atlas ℂ
        (M := c.complexStructure.Curve) x) hy.2, ?_⟩
  · exact (c.complexStructure.contMDiffOn_chart χ (chart_mem_atlas ℂ
      (M := c.complexStructure.Curve) x)).comp
      contMDiff_snd.contMDiffOn fun q hq => hq.2
  · obtain ⟨A, hA, -⟩ := c.complexStructure.preservesAt_chart χ (chart_mem_atlas ℂ
      (M := c.complexStructure.Curve) x) x hxχ
    rw [show (mfderiv (M := S.surface.carrier) (𝓡 2) 𝓘(ℝ, ℂ) χ x : _ → _) = A from
      funext fun v => (hA v).symm]
    exact A.bijective

/-- **The dilation path is smooth.** -/
theorem isSmoothPath_dilation : IsSmoothPath (c.dilation a) := by
  refine ⟨fun t x => ⟨_, c.isCoordinateFamilyAt_dilation a t x⟩, fun t i => ?_⟩
  refine ⟨univ ×ˢ c.coordDomain i,
    (isOpen_univ.prod (c.insertion.coord i).open_source).mem_nhds ⟨trivial, (c.insertion.2 i).2.1⟩,
    fun q hq => hq.2, ?_⟩
  have h1 : ContDiff ℝ ∞ fun τ : ℝ => dilationFactor (a i) τ := by
    unfold dilationFactor
    exact Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact contDiff_mul.contMDiff.comp_contMDiffOn
      (((h1.contMDiff.comp contMDiff_fst).contMDiffOn).prodMk_space
    ((c.contMDiffOn_coord i).comp contMDiff_snd.contMDiffOn fun q hq => hq.2))

/-- The series of the motion of a dilation. -/
def dilationSeries (i : PointIndex S m) : LaurentSeries ℂ :=
  single 1 (a i : ℂ)

/-- **The zero field, with the series `a s`, is a motion of the dilation.** -/
theorem isMotion_dilation (t : ℝ) :
    IsMotion (c.dilation a) t (fun _ => 0) (dilationSeries a) := by
  refine ⟨fun x _ => ⟨_, c.isCoordinateFamilyAt_dilation a t x, univ, univ_mem, fun y _ => ?_⟩,
    fun i => ?_⟩
  · refine (mdifferentiableAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (.of_forall fun z => ?_)
    simp only [flowSpeed, deriv_const]
    exact add_eq_left.2 ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) _ _).map_zero)
  · obtain ⟨-, hs, h0⟩ := (c.dilatedInsertion a t).2 i
    have htarget : ((c.dilatedInsertion a t).coord i).target ∈ 𝓝 (0 : ℂ) :=
      h0 ▸ ((c.dilatedInsertion a t).coord i).open_target.mem_nhds
        (((c.dilatedInsertion a t).coord i).map_source hs)
    filter_upwards [mem_nhdsWithin_of_mem_nhds htarget] with s hs'
    have hspeed : flowSpeed (fun τ => (c.dilation a τ).coord i) t (fun _ => 0)
        ((c.dilation a t).coordInv i s) = (a i : ℂ) * s := by
      have hr : (c.dilatedInsertion a t).coord i ((c.dilation a t).coordInv i s) = s :=
        ((c.dilatedInsertion a t).coord i).right_inv hs'
      rw [coord_dilatedInsertion] at hr
      have hd : HasDerivAt (fun τ : ℝ => dilationFactor (a i) τ)
          ((a i : ℂ) * dilationFactor (a i) t) t := by
        have h := (((hasDerivAt_id t).const_mul (a i)).exp).ofReal_comp
        refine h.congr_deriv ?_
        simp [dilationFactor, mul_comm]
      simp only [flowSpeed, coord_dilation]
      rw [(hd.mul_const _).deriv, mul_assoc, hr]
      exact add_eq_left.2 ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) _ _).map_zero)
    rw [hspeed]
    convert hasSum_single (1 : ℤ) ?_ using 1
    · simp [dilationSeries]
    · intro n hn
      simp [dilationSeries, coeff_single_of_ne hn]

end PointedCurve

end FarTopology.ConformalBlocks

end
