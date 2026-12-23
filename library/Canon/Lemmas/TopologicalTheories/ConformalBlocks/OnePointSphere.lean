/-
The Riemann sphere with one marked point, as a pointed curve.
-/
import Canon.TopologicalTheories.ConformalBlocks.MarkedCurve
import Canon.Geometry.Manifold.RiemannSurface.AbelJacobi
import Canon.Lemmas.Bordism.MarkedSphere
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.RoundSphere
import Mathlib.Analysis.Complex.Liouville

/-!
# The sphere with one marked point

The round sphere marked at a pole, with the stereographic coordinate there, is a pointed curve
without further points, and its complex curve has no holomorphic one-form but zero.

## Main definitions and results

* `FarTopology.ConformalBlocks.OnePointSphere.surface`: the marked sphere.
* `FarTopology.ConformalBlocks.OnePointSphere.curve`: the pointed curve.
* `FarTopology.ConformalBlocks.OnePointSphere.holomorphicOneForms_eq_bot`: genus zero.
-/

open Set Filter Metric Module BordismB FarTopology.RoundSphere
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks.OnePointSphere

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace

/-- The pole at which the sphere is marked. -/
def pole : (ClosedOrientedManifold.sphere 2).carrier :=
  poleInverse pos 0

/-- The sphere marked at a pole, with the ray of the positive real axis of its coordinate. -/
def surface : MarkedSurface :=
  MarkedSurface.markedSphere {pole} fun _ => rayOfNeZero ℝ (poleVector pos) (poleVector_ne_zero pos)

/-- The marked point is the only point of a pointed curve without further points. -/
instance : Unique (PointIndex surface 0) where
  default := Sum.inl ⟨pole, Finset.mem_singleton_self _⟩
  uniq i :=
    match i with
    | Sum.inl p => congrArg Sum.inl (Subtype.ext (Finset.mem_singleton.1 p.2))
    | Sum.inr k => k.elim0

/-- The complex curve of the stereographic coordinates. -/
def complexStructure : ComplexStructure surface.surface where
  chartedSpace := RoundSphere.chartedSpace
  isRiemannSurface := RoundSphere.riemannSurface
  contMDiffOn_chart := by rintro _ ⟨σ, rfl⟩; exact contMDiffOn_poleChart σ
  preservesAt_chart := by rintro _ ⟨σ, rfl⟩ x hx; exact preservesAt_poleChart σ hx

/-- The differential of the coordinate at the pole takes the marked ray to the positive reals. -/
theorem mfderiv_smul_poleVector (r : ℝ) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 0) (r • poleVector pos) : ℂ) =
      (r : ℂ) := by
  refine (map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 0)) r _).trans ?_
  refine (congrArg (r • ·) (mfderiv_poleChart_comp pos 0 1)).trans ?_
  exact (Complex.real_smul).trans (mul_one _)

/-- The sphere with its stereographic coordinate at the marked pole. -/
def curve : PointedCurve surface 0 where
  complexStructure := complexStructure
  insertion := ⟨⟨⟨fun _ => pole, Function.injective_of_subsingleton _⟩, fun _ => poleChart pos⟩,
    fun _ => ⟨poleChart_mem_maximalAtlas pos, (poleChart pos).map_target (mem_univ 0),
      poleCoordinate_poleInverse pos 0⟩⟩
  point_inl p := (Finset.mem_singleton.1 p.2).symm
  exists_point_mem x := ⟨default,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      (Subtype.preconnectedSpace (isPreconnected_sphere
          (by simp [← finrank_eq_rank]) _ _)) x).symm ▸
      mem_univ _⟩
  coord_ray := by
    rintro ⟨p, hp⟩ v hv hr
    obtain rfl := Finset.mem_singleton.1 hp
    obtain ⟨r, hr0, rfl⟩ := ((ray_eq_iff (poleVector_ne_zero pos) hv).1
      hr.symm).exists_pos_left (poleVector_ne_zero _) hv
    change ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 0) (r • poleVector pos) :
      ℂ)).im = 0 ∧ 0 < ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart pos) (poleInverse pos 0)
      (r • poleVector pos) : ℂ)).re
    rw [mfderiv_smul_poleVector]
    simp [hr0]

/-- The sphere is connected. -/
instance : ConnectedSpace curve.complexStructure.Curve :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← finrank_eq_rank]) _ zero_le_one)

/-- An overlap of the two stereographic coordinates away from the origin. -/
theorem mem_change_source {z : ℂ} (hz : z ≠ 0) :
    z ∈ ((poleChart pos).symm ≫ₕ poleChart neg).source := by
  refine ⟨mem_univ _, ?_⟩
  show poleInverse pos z ∈ (poleChart neg).source
  have h := one_add_normSq_pos z
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  simp only [mem_poleChart_source, poleInverse, polePoint, pos, neg, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero]
  intro e
  field_simp at e
  linarith

/-- **The sphere has no holomorphic one-form but zero.** -/
theorem holomorphicOneForms_eq_bot :
    RiemannSurface.holomorphicOneForms (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = ⊥ := by
  refine eq_bot_iff.2 fun θ hθ => ?_
  let e : Sign → atlas ℂ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    fun σ => ⟨poleChart σ, mem_range_self σ⟩
  have hd : ∀ σ, Differentiable ℂ (θ (e σ)) := fun σ =>
    differentiableOn_univ.1 ((hθ (e σ) (e σ)).1)
  have hne : pos ≠ neg := fun h => by
    have := congrArg Subtype.val h
    norm_num [pos, neg] at this
  have hrel : ∀ z : ℂ, z ≠ 0 → θ (e pos) z = θ (e neg) z⁻¹ * -(z ^ 2)⁻¹ := fun z hz => by
    have hs := mem_change_source hz
    have h := (hθ (e neg) (e pos)).2.2 z hs
    have hev : ((poleChart pos).symm ≫ₕ poleChart neg : ℂ → ℂ) =ᶠ[𝓝 z] fun w => w⁻¹ := by
      filter_upwards [((poleChart pos).symm ≫ₕ poleChart neg).open_source.mem_nhds hs] with w hw
      exact (poleChart_change hne hw).2
    rw [h]
    congr 1
    · exact congrArg (θ (e neg)) hev.self_of_nhds
    · exact hev.deriv_eq.trans (by rw [deriv_inv])
  have hzero : ∀ z, θ (e pos) z = 0 := fun z => by
    refine congrFun ((hd pos).eq_const_of_tendsto_cocompact (c := 0) ?_) z
    have hi : Tendsto (fun u : ℂ => u⁻¹) (cocompact ℂ) (𝓝 0) :=
      Filter.tendsto_inv₀_cobounded.mono_left Metric.cobounded_eq_cocompact.ge
    have hp : Tendsto (fun u : ℂ => θ (e neg) u⁻¹ * -(u ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa [inv_pow] using (((hd neg).continuous.tendsto 0).comp hi).mul ((hi.pow 2).neg)
    refine hp.congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with u hu
    exact (hrel u hu).symm
  have hzero' : θ (e neg) = 0 := (hd neg).continuous.ext_on
    (dense_compl_singleton (0 : ℂ)) continuous_const fun w hw => by
      have h := hrel w⁻¹ (inv_ne_zero hw)
      rw [hzero, inv_inv] at h
      exact (by simpa using h.symm : θ (e neg) w = 0 ∨ w = 0).resolve_right hw
  refine funext fun a => funext fun z => ?_
  obtain ⟨_, ⟨σ, rfl⟩⟩ := a
  rcases σ.2 with h | h
  · obtain rfl : σ = pos := Subtype.ext h
    exact hzero z
  · obtain rfl : σ = neg := Subtype.ext h
    exact congrFun hzero' z

/-- The curve of the marked sphere has genus zero. -/
theorem holomorphicOneForms_curve :
    RiemannSurface.holomorphicOneForms curve.complexStructure.Curve = ⊥ :=
  holomorphicOneForms_eq_bot

end FarTopology.ConformalBlocks.OnePointSphere

end
