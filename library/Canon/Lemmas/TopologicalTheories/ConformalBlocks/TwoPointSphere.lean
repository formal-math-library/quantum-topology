/-
The Riemann sphere marked at its two poles, as a pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.OnePointSphere

/-!
# The sphere with two marked points

The round sphere marked at the origins of its two stereographic coordinates, with those coordinates
and the rays of their positive real axes, is a pointed curve of genus zero without further points.

## Main definitions and results

* `FarTopology.ConformalBlocks.TwoPointSphere.surface`: the marked sphere.
* `FarTopology.ConformalBlocks.TwoPointSphere.curve`: the pointed curve.
* `FarTopology.ConformalBlocks.TwoPointSphere.pointEquiv`: its two points.
-/

open Set Metric Module BordismB FarTopology.RoundSphere
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks.TwoPointSphere

attribute [local instance] RoundSphere.fact_finrank RoundSphere.chartedSpace

/-- The pole of a sign, the origin of its coordinate. -/
def pole (σ : Sign) : (ClosedOrientedManifold.sphere 2).carrier :=
  poleInverse σ 0

theorem pole_pos_ne_neg : pole pos ≠ pole neg := fun h => by
  have := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => p.1 0) h
  simp [pole, poleInverse, polePoint, pos, neg] at this
  norm_num at this

open Classical in
/-- The two poles. -/
def poles : Finset (ClosedOrientedManifold.sphere 2).carrier :=
  {pole pos, pole neg}

theorem mem_poles {p : (ClosedOrientedManifold.sphere 2).carrier} :
    p ∈ poles ↔ p = pole pos ∨ p = pole neg := by
  simp [poles]

open Classical in
/-- The sign of a pole. -/
def signOf (p : (ClosedOrientedManifold.sphere 2).carrier) : Sign :=
  if p = pole pos then pos else neg

theorem pole_signOf {p : (ClosedOrientedManifold.sphere 2).carrier} (hp : p ∈ poles) :
    pole (signOf p) = p := by
  unfold signOf
  split_ifs with h
  exacts [h.symm, ((mem_poles.1 hp).resolve_left h).symm]

/-- The sphere marked at its poles, with the rays of the positive real axes of their
coordinates. -/
def surface : MarkedSurface :=
  MarkedSurface.markedSphere poles fun p =>
    rayOfNeZero ℝ (poleVector (signOf p.1)) (poleVector_ne_zero _)

/-- The differential of a stereographic coordinate at its origin takes the positive ray to the
positive reals. -/
theorem mfderiv_smul_poleVector (σ : Sign) (r : ℝ) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ 0) (r • poleVector σ) : ℂ) = (r : ℂ) := by
  refine (map_smul (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart σ) (poleInverse σ 0)) r _).trans ?_
  refine (congrArg (r • ·) (mfderiv_poleChart_comp σ 0 1)).trans ?_
  exact Complex.real_smul.trans (mul_one _)

/-- The sphere with its two stereographic coordinates at the marked poles. -/
def curve : PointedCurve surface 0 where
  complexStructure := OnePointSphere.complexStructure
  insertion := ⟨⟨⟨Sum.elim (fun p => p.1) Fin.elim0,
      Sum.elim_injective.2 ⟨Subtype.val_injective, fun k => k.elim0, fun _ k => k.elim0⟩⟩,
      Sum.elim (fun p => poleChart (signOf p.1)) Fin.elim0⟩, fun i => by
    rcases i with ⟨p, hp⟩ | k
    · refine ⟨poleChart_mem_maximalAtlas _, ?_⟩
      change p ∈ (poleChart (signOf p)).source ∧ poleCoordinate (signOf p) p.1 = 0
      have key : ∀ σ x, pole σ = x → x ∈ (poleChart σ).source ∧ poleCoordinate σ x.1 = 0 := by
        rintro σ _ rfl
        exact ⟨(poleChart σ).map_target (mem_univ 0), poleCoordinate_poleInverse σ 0⟩
      exact key _ _ (pole_signOf hp)
    · exact k.elim0⟩
  point_inl _ := rfl
  exists_point_mem x := ⟨Sum.inl ⟨pole pos, mem_poles.2 (Or.inl rfl)⟩,
    (@PreconnectedSpace.connectedComponent_eq_univ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) _
      (Subtype.preconnectedSpace (isPreconnected_sphere
          (by simp [← finrank_eq_rank]) _ _)) x).symm ▸
      mem_univ _⟩
  coord_ray := by
    rintro ⟨p, hp⟩ v hv hr
    obtain ⟨r, hr0, rfl⟩ := ((ray_eq_iff (poleVector_ne_zero (signOf p)) hv).1
      hr.symm).exists_pos_left (poleVector_ne_zero _) hv
    have key : ∀ x, pole (signOf p) = x →
        (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart (signOf p)) x (r • poleVector (signOf p)) : ℂ) =
          (r : ℂ) := by
      rintro _ rfl
      exact mfderiv_smul_poleVector _ r
    change ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart (signOf p)) p (r • poleVector (signOf p)) :
      ℂ)).im = 0 ∧ 0 < ((mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (poleChart (signOf p)) p
      (r • poleVector (signOf p)) : ℂ)).re
    rw [key _ (pole_signOf hp)]
    simp [hr0]

/-- The sphere is connected. -/
instance : ConnectedSpace curve.complexStructure.Curve :=
  Subtype.connectedSpace (isConnected_sphere (by simp [← finrank_eq_rank]) _ zero_le_one)

/-- The marked point at a pole. -/
def markedPole (σ : Sign) : surface.points :=
  ⟨pole σ, mem_poles.2 ((σ.2.imp (fun h => congrArg pole (Subtype.ext h : σ = pos))
    fun h => congrArg pole (Subtype.ext h : σ = neg)))⟩

/-- The points of the curve are the two poles. -/
def pointEquiv : Option Unit ≃ PointIndex surface 0 :=
  Equiv.ofBijective (fun o => Sum.inl (markedPole (o.elim pos fun _ => neg))) <| by
    have hne : markedPole pos ≠ markedPole neg := fun h =>
      pole_pos_ne_neg (congrArg Subtype.val h)
    refine ⟨?_, ?_⟩
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd (Sum.inl_injective h) hne
      · exact absurd (Sum.inl_injective h).symm hne
      · rfl
    · rintro (⟨p, hp⟩ | k)
      · rcases mem_poles.1 hp with rfl | rfl
        exacts [⟨none, rfl⟩, ⟨some (), rfl⟩]
      · exact k.elim0

/-- The curve of the marked sphere has genus zero. -/
theorem holomorphicOneForms_curve :
    RiemannSurface.holomorphicOneForms curve.complexStructure.Curve = ⊥ :=
  OnePointSphere.holomorphicOneForms_eq_bot

end FarTopology.ConformalBlocks.TwoPointSphere

end
