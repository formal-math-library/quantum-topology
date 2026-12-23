/-
Paths of pointed curves along families of diffeomorphisms which turn the coordinates.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.DiffeoPath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Paths.Dilation
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.SecondKind.Connection

/-!
# The path of a turning family

A family of diffeomorphisms which fixes the points of a pointed curve and turns the coordinate at
each uniformly, at the rate `θ`, carries the curve, with the coordinates turned back, along a
smooth path: the complex structures are the carried ones and the coordinates are those of the
curve near the points.  Its velocity is a motion with the series `iθ s`, so a covariantly constant
section multiplies its values on tensors of eigenvectors of `L 0`, with eigenvalues `δ`, by
`exp (-i (∑ θ δ) t)`.

## Main definitions

* `FarTopology.ConformalBlocks.PointedCurve.IsTurning`: the families.
* `FarTopology.ConformalBlocks.PointedCurve.IsTurning.curve`: the path.

## Main results

* `FarTopology.ConformalBlocks.PointedCurve.IsTurning.apply_curve`: the law of a flat section.
-/

open Set Filter Topology HahnSeries BordismB BordismB.MarkedSurface CFT
open scoped Manifold ContDiff TensorProduct

noncomputable section

namespace FarTopology.ConformalBlocks.PointedCurve

variable {S : MarkedSurface} {m : ℕ}

/-- The unit number which the coordinate at a point is multiplied by at time `τ`. -/
def turnFactor (θ τ : ℝ) : ℂ :=
  Complex.exp ((θ * τ : ℝ) * Complex.I)

/-- The factor of a turn is not zero. -/
theorem turnFactor_ne_zero (θ τ : ℝ) : turnFactor θ τ ≠ 0 :=
  Complex.exp_ne_zero _

/-- The family `φ` **turns the curve `c` at the rates `θ`**: it is smooth, preserves the
orientation, fixes every point, and near each multiplies the coordinate by `exp (i θ τ)`. -/
structure IsTurning (c : PointedCurve S m)
    (φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (θ : PointIndex S m → ℝ) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
    fun q : ℝ × S.surface.carrier => φ q.1 q.2
  /-- It preserves the orientation. -/
  preserves : ∀ τ, S.surface.orientation.Preserves S.surface.orientation (φ τ)
  /-- It fixes the points. -/
  apply_point : ∀ τ i, φ τ (c.point i) = c.point i
  /-- It turns the coordinates. -/
  coord_apply : ∀ τ i, ∀ᶠ y in 𝓝 (c.point i),
    c.coord i (φ τ y) = turnFactor (θ i) τ * c.coord i y

namespace IsTurning

variable {c : PointedCurve S m} {φ : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
  {θ : PointIndex S m → ℝ} (h : IsTurning c φ θ)

include h in
/-- The inverse fixes the points. -/
theorem symm_apply_point (τ : ℝ) (i : PointIndex S m) : (φ τ).symm (c.point i) = c.point i :=
  ((φ τ).toEquiv.symm_apply_eq).2 (h.apply_point τ i).symm

include h in
/-- The coordinate turned back and read through the inverse is the coordinate. -/
theorem eventually_coord_symm (τ : ℝ) (i : PointIndex S m) :
    ∀ᶠ y in 𝓝 (c.point i), turnFactor (θ i) τ * c.coord i ((φ τ).symm y) = c.coord i y := by
  have ht : Tendsto (φ τ).symm (𝓝 (c.point i)) (𝓝 (c.point i)) := by
    have h' := (φ τ).symm.continuous.tendsto (c.point i)
    rwa [h.symm_apply_point] at h'
  filter_upwards [ht.eventually (h.coord_apply τ i)] with y hy
  rw [← hy, (φ τ).apply_symm_apply]

/-- The points with the carried coordinates turned back. -/
def insertion (τ : ℝ) :
    InsertionData (c.complexStructure.image (φ τ) (h.preserves τ)).Curve (PointIndex S m) :=
  let P := c.insertion.pushforward (c.complexStructure.imageEquiv (φ τ) (h.preserves τ))
  ⟨(P.1.1, fun i => (P.coord i).transHomeomorph
      (Homeomorph.mulLeft₀ (turnFactor (θ i) τ) (turnFactor_ne_zero _ _))), fun i => by
    obtain ⟨hA, hs, h0⟩ := P.2 i
    refine ⟨OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_, hs, ?_⟩
    · exact ((contDiff_const.mul contDiff_id).contMDiff.comp_contMDiffOn
        (contMDiffOn_of_mem_maximalAtlas hA))
    · exact (contMDiffOn_symm_of_mem_maximalAtlas hA).comp
        (contDiff_const.mul contDiff_id).contMDiff.contMDiffOn fun z hz => hz
    · exact (congrArg (fun z => turnFactor (θ i) τ * z) h0).trans (mul_zero _)⟩

/-- The points of the turned curve are those of the curve. -/
theorem insertion_point (τ : ℝ) (i : PointIndex S m) :
    (h.insertion τ).point i = c.point i :=
  h.apply_point τ i

/-- **The curve at a time of the path**: the structure carried by the stage, the points of `c`
and the carried coordinates turned back. -/
def curve (τ : ℝ) : PointedCurve S m where
  complexStructure := c.complexStructure.image (φ τ) (h.preserves τ)
  insertion := h.insertion τ
  point_inl p := (h.insertion_point τ (.inl p)).trans (c.point_inl p)
  exists_point_mem x := by
    obtain ⟨i, hi⟩ := c.exists_point_mem x
    exact ⟨i, (h.insertion_point τ i).symm ▸ hi⟩
  coord_ray p v hv hp := by
    have he : ((h.insertion τ).coord (.inl p) : S.surface.carrier → ℂ) =ᶠ[𝓝 (p : S.surface.carrier)]
        c.coord (.inl p) := by
      have := h.eventually_coord_symm τ (.inl p)
      rwa [show c.point (.inl p) = (p : S.surface.carrier) from c.point_inl p] at this
    rw [he.mfderiv_eq]
    exact c.coord_ray p v hv hp

/-- The complex structures of the path. -/
theorem curve_complexStructure (τ : ℝ) :
    (h.curve τ).complexStructure = c.complexStructure.image (φ τ) (h.preserves τ) :=
  rfl

/-- The points of the path do not move. -/
theorem curve_point (τ : ℝ) (i : PointIndex S m) : (h.curve τ).point i = c.point i :=
  h.insertion_point τ i

/-- The coordinates of the path. -/
theorem curve_coord (τ : ℝ) (i : PointIndex S m) :
    (h.curve τ).coord i = fun y => turnFactor (θ i) τ * c.coord i ((φ τ).symm y) :=
  rfl

/-- Near each point the coordinate of the path is that of the curve. -/
theorem curve_coord_eventuallyEq (τ : ℝ) (i : PointIndex S m) :
    (h.curve τ).coord i =ᶠ[𝓝 (c.point i)] c.coord i :=
  h.eventually_coord_symm τ i

include h in
/-- **The path is smooth.** -/
theorem isSmoothPath : IsSmoothPath h.curve := by
  refine ⟨fun t y => ⟨_, isCoordinateFamilyAt_family h.contMDiff h.curve_complexStructure t y⟩,
    fun t i => ?_⟩
  have hG := Manifold.contMDiff_symm_of_family h.contMDiff
  refine ⟨(fun q : ℝ × S.surface.carrier => (φ q.1).symm q.2) ⁻¹' c.coordDomain i,
    hG.continuous.continuousAt.preimage_mem_nhds ?_, fun q hq => hq, ?_⟩
  · refine (c.insertion.coord i).open_source.mem_nhds ?_
    show (φ t).symm ((h.curve t).point i) ∈ (c.insertion.coord i).source
    rw [h.curve_point, h.symm_apply_point]
    exact (c.insertion.2 i).2.1
  · have h1 : ContDiff ℝ ∞ fun τ : ℝ => turnFactor (θ i) τ := by
      unfold turnFactor
      exact Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
    exact contDiff_mul.contMDiff.comp_contMDiffOn
      ((h1.contMDiff.comp contMDiff_fst).contMDiffOn.prodMk_space
        ((c.contMDiffOn_coord i).comp hG.contMDiffOn subset_rfl))

/-- The series of the motion of a turning family. -/
def series (θ : PointIndex S m → ℝ) (i : PointIndex S m) : LaurentSeries ℂ :=
  single 1 ((θ i : ℂ) * Complex.I)

include h in
/-- **The velocity of the family, with the series `iθ s`, is a motion of the path.** -/
theorem exists_isMotion (t : ℝ) : ∃ V, IsMotion h.curve t V (series θ) := by
  refine ⟨fun w => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ ((φ t).symm w)) t (1 : ℝ),
    fun y _ => exists_coordinateFamily_speed_family h.contMDiff h.curve_complexStructure t y,
    fun i => ?_⟩
  have hG := Manifold.contMDiff_symm_of_family h.contMDiff
  obtain ⟨-, hsrc, h0⟩ := (h.insertion t).2 i
  have ht : ((h.insertion t).coord i).target ∈ 𝓝 (0 : ℂ) :=
    h0 ▸ ((h.insertion t).coord i).open_target.mem_nhds
      (((h.insertion t).coord i).map_source hsrc)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ht] with s hs
  set y := (h.curve t).coordInv i s
  have hy : y ∈ ((h.insertion t).coord i).source := ((h.insertion t).coord i).map_target hs
  have hr : turnFactor (θ i) t * c.coord i ((φ t).symm y) = s :=
    ((h.insertion t).coord i).right_inv hs
  have hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (c.coord i) ((φ t).symm y) :=
    ((c.contMDiffOn_coord i).contMDiffAt
      ((c.insertion.coord i).open_source.mem_nhds hy)).mdifferentiableAt (by simp)
  have hspeed : flowSpeed (fun τ => (h.curve τ).coord i) t
      (fun w => mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ ((φ t).symm w)) t (1 : ℝ)) y =
        (θ i : ℂ) * Complex.I * s := by
    have hfs := flowSpeed_family h.contMDiff (t := t) (y := y) hf
    set g : ℝ → S.surface.carrier → ℂ := fun τ y' => c.coord i ((φ τ).symm y') with hg
    have hgy : DifferentiableAt ℝ (fun τ => g τ y) t := by
      have hH : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun τ => c.coord i ((φ τ).symm y)) t :=
        MDifferentiableAt.comp t hf
          ((hG.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
      exact mdifferentiableAt_iff_differentiableAt.1 hH
    have hd : HasDerivAt (fun τ : ℝ => turnFactor (θ i) τ)
        ((θ i : ℂ) * Complex.I * turnFactor (θ i) t) t := by
      have h2 := ((((hasDerivAt_id t).const_mul (θ i)).ofReal_comp).mul_const Complex.I).cexp
      refine h2.congr_deriv ?_
      simp [turnFactor, mul_comm]
    have hgm : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (g t) y :=
      MDifferentiableAt.comp y hf ((φ t).symm.mdifferentiable (by simp) y)
    set v := mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun τ => φ τ ((φ t).symm y)) t (1 : ℝ) with hv
    set z := turnFactor (θ i) t with hz
    let w : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (g t) y v
    let w' : ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun y' => z * g t y') y v
    have e2 : w' = z * w := by
      have hL := ((ContinuousLinearMap.mul ℝ ℂ z).hasMFDerivAt (x := g t y)).comp y
        hgm.hasMFDerivAt
      exact congrArg (fun L => L v) hL.mfderiv
    show deriv (fun τ => turnFactor (θ i) τ * g τ y) t + w' = _
    refine (congrArg₂ (· + ·) (hd.mul hgy.hasDerivAt).deriv e2).trans ?_
    have hfs' : deriv (fun τ => g τ y) t + w = 0 := hfs
    have hr' : z * g t y = s := hr
    linear_combination (θ i : ℂ) * Complex.I * hr' + z * hfs'
  rw [hspeed]
  convert hasSum_single (1 : ℤ) ?_ using 1
  · simp [series]
  · intro n hn
    simp [series, coeff_single_of_ne hn]

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {l : S.points → Weight N K}

include h in
/-- **A flat section along a turning family**: on a tensor of eigenvectors of `L 0` it is
multiplied by `exp (-i (∑ θ δ) t)`. -/
theorem apply_curve (Φ : flatSections hN l) {u : ∀ i, slModule hN (pointWeight hN l i)}
    {δ : PointIndex S m → ℂ}
    (hu : ∀ i, sugawaraOperator hN (pointWeight hN l i) 0 (u i) = δ i • u i) (t : ℝ) :
    Φ.1 m (h.curve t) (PiTensorProduct.tprod ℂ u) =
      Complex.exp (-(∑ i, (θ i : ℂ) * Complex.I * δ i) * t) *
        Φ.1 m (h.curve 0) (PiTensorProduct.tprod ℂ u) :=
  (Φ.2.2.2 m _ h.isSmoothPath).apply_single_one (fun i => (θ i : ℂ) * Complex.I) h.exists_isMotion
    h.isSmoothPath (fun τ => exists_isNormalisedConnectionAt (h.curve τ)) hu t

end IsTurning

end FarTopology.ConformalBlocks.PointedCurve

end
