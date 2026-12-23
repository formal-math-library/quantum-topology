/-
Regular moduli spaces of monopole trajectories are transverse intersections of manifolds.
-/
import Canon.Lemmas.MonopoleFloer.StableManifold.Cases
import Canon.Lemmas.MonopoleFloer.StableManifold.Mirror

/-!
# Regular moduli spaces and the stable and unstable manifolds

The trajectories from `a` to `b` are the points in which the unstable manifold of `a` meets the
stable manifold of `b`.  The moduli space is regular exactly if the two manifolds meet transversely,
in the boundary of the blow-up in the boundary obstructed case and otherwise in the blow-up.

## Main result

* `MonopoleFloer.isRegular_iff_sup_tangentSpace`
-/

open scoped Manifold ContDiff
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)
  {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}

include hu hu0 hq hc

/-- The values at time zero of the solutions of the linearised equation at positive times which
decay modulo gauge are tangent to the stable manifold. -/
theorem mem_stableTangentSpace (hγ : IsTrajectory he u q a b γ) (hr : IsRegularAt he u q a b γ)
    {v : ℝ → Tangent Y} (hv : IsTangentAlong e γ v) (hv0 : ∀ t ≥ 0, linearisedFlow he u q γ v t = 0)
    (hvl : ∃ c z, TendsToPoint e atTop γ c ∧ IsOrbitTangent he u c z ∧
      TendsToTangent e atTop v z) : v 0 ∈ stableTangentSpace he u q b (γ 0) := by
  have h1 := mem_unstableTangentSpace (he := he.neg) hu.neg_section (fun x => neg_ne_zero.2 (hu0 x))
    hq.reverse (BlownUp.mirror_involutive.surjective.forall.2 fun c h =>
      (isNondegenerate_mirror he u q c).2 (hc c ((isCriticalPoint_mirror he u q c).1 h)))
    (isTrajectory_reverse.2 hγ) (isRegularAt_reverse.2 hr) ((isTangentAlong_reverse he).2 hv)
    (fun t ht => ?_) ((exists_tendsToTangent_reverse map_neg_atBot).2 hvl)
  · rw [mem_stableTangentSpace_iff]
    simpa [mirrorPath, reverseVariation] using h1
  · rw [linearisedFlow_reverse (he := he), Pi.neg_apply, reverseVariation,
      hv0 (-t) (neg_nonneg.2 ht)]
    exact neg_eq_zero.2 (mirror_eq_zero_iff.2 rfl)

/-- **Regular moduli spaces are transverse intersections of manifolds.**  The moduli space of the
trajectories from `a` to `b` is regular exactly if at each common point of the unstable manifold of
`a` and the stable manifold of `b` their tangent spaces span the tangent space of the blow-up, or
that of its boundary in the boundary obstructed case. -/
theorem isRegular_iff_sup_tangentSpace : IsRegular he u q a b ↔
    ∀ c ∈ unstableManifold he u q a ∩ stableManifold he u q b,
      ((unstableTangentSpace he u q a c ⊔ stableTangentSpace he u q b c :
        Submodule ℝ (Tangent Y)) : Set (Tangent Y)) =
      {w | IsTangent e c w ∧
        (a ∈ stableClasses he u q → b ∈ unstableClasses he u q → w.2.1 = 0)} := by
  have hab := bijOn_isTrajectory a b hu hu0 hq
  constructor
  · intro h c hc'
    obtain ⟨γ, hγ, rfl⟩ := hab.surjOn hc'
    refine Subset.antisymm (fun w hw => ⟨isTangent_of_mem_sup (hγ.2.1 0) hw,
      fun ha hb => radius_eq_zero_of_mem_sup hu hu0 hq ha hb hw⟩) fun w ⟨hw, hw0⟩ => ?_
    obtain ⟨v, v', rfl, hv, hv', h1, h2, h3, h4⟩ :=
      (isRegular_iff_transverse hu hu0 hq hc).1 h γ hγ w hw hw0
    exact Submodule.add_mem_sup (mem_unstableTangentSpace hu hu0 hq hc hγ (h γ hγ) hv h1 h3)
      (mem_stableTangentSpace hu hu0 hq hc hγ (h γ hγ) hv' h2 h4)
  · refine fun h => isRegular_of_forall_isObstructionWithin hu hu0 hq hc
      fun γ hγ T κ hT hT' hκ => ?_
    refine eq_zero_of_tangentInner_self he (hκ.isTangentAlong.2 0).1
      (hκ.tangentInner_eq_zero_of_mem_sup hu hu0 hq hγ hT ?_)
    refine (h (γ 0) (hab.mapsTo hγ)).superset ⟨hκ.isTangentAlong.2 0, fun ha hb => ?_⟩
    obtain rfl := hT' ha hb
    exact hκ.mem 0

end MonopoleFloer
