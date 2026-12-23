/-
The degree of the boundary of a filling of a zero surgery against the orientation of the sphere.
-/
import Canon.Knot.Solvable.Lagrangian
import Canon.Lemmas.AlgebraicTopology.ChainPush
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.TopologicalTheories.Rank.Combination.LocalDegree
import Canon.Lemmas.TopologicalTheories.Rank.Combination.SurgeryMaps
import Canon.Lemmas.TopologicalTheories.Rank.Survival.BoundaryCycle
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.LinkingFormSign

/-!
# The degree of a filling

The boundary of a relative fundamental cycle of a solution for a zero surgery has on the open
exterior a constant non-zero degree against the oriented sphere.  A map of surgeries that is a
map of the sphere on the exterior multiplies it by the degree of that map.

## Main results

* `FarTopology.Rank.exists_hasSphereDegree`, `FarTopology.Rank.HasSphereDegree.of_surgery_map`.
* `FarTopology.Rank.homologousRel_push_sphereCycle`: diffeomorphisms on the cycle of the sphere.
-/

open CategoryTheory AlgebraicTopology Set Topology Knot
open TopManifold TopManifold.IsRhoInvariant
open Knot.CappedTube (Sphere₃)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank

variable {K K' : Link (𝓡 3) Sphere₃ 1} {T : Tube K} {T' : Tube K'} {W : Type} [TopologicalSpace W]
  {i : C(T.ZeroSurgerySpace, W)} {z : singularChain W 4} {zS : singularChain Sphere₃ 3}

/-- The boundary of `z` is the image of a cycle of the zero surgery that has degree `d` at every
point of the open exterior against the cycle `zS` of the sphere. -/
def HasSphereDegree (T : Tube K) (zS : singularChain Sphere₃ 3) (i : C(T.ZeroSurgerySpace, W))
    (z : singularChain W 4) (d : ℤ) : Prop :=
  ∃ zM : singularChain T.ZeroSurgerySpace 3,
    singularChainPush 3 i zM = singularChainBoundary W 4 z ∧
    singularChainBoundary T.ZeroSurgerySpace 3 zM = 0 ∧
    ∀ x, HasLocalDegree zS (openSurgery T) zM x d

/-- The fundamental cycle of the sphere orients the sphere on chains. -/
theorem isOrientation_sphere :
    IsOrientation fun (z : singularChain Sphere₃ 3) x =>
      Manifold.IsLocalCycleAt (Manifold.sphereOrientation 3) z x :=
  Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin (by norm_num)
    fun _ => BoundarylessManifold.isInteriorPoint

/-- A fundamental cycle of the sphere represents the orientation at every point. -/
theorem isLocalCycleAt_sphereCycle
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS) (x : Sphere₃) :
    Manifold.IsLocalCycleAt (Manifold.sphereOrientation 3) zS x :=
  hS.2.2 x BoundarylessManifold.isInteriorPoint

/-- A diffeomorphism that keeps the orientation of the sphere keeps its cycle, and one that
reverses it changes the sign, near every point. -/
theorem homologousRel_push_sphereCycle
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (F : Sphere₃ ≃ₘ^(⊤ : ℕ∞)⟮𝓡 3, 𝓡 3⟯ Sphere₃) {c : ℤ}
    (hF : c = 1 ∧ (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) F ∨
      c = -1 ∧ (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) F)
    (x : Sphere₃) :
    HomologousRel {x}ᶜ (singularChainPush 3 ⟨F, F.continuous⟩ zS) (c • zS) := by
  rcases hF with ⟨rfl, hF⟩ | ⟨rfl, hF⟩
  · rw [one_smul]
    exact Manifold.IsLocalCycleAt.homologousRel finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint
      ((hS.push_diffeomorph F hF).2.2 x BoundarylessManifold.isInteriorPoint)
      (isLocalCycleAt_sphereCycle hS x)
  · rw [neg_one_smul]
    exact Manifold.IsLocalCycleAt.homologousRel finrank_euclideanSpace_fin
      BoundarylessManifold.isInteriorPoint
      ((hS.push_diffeomorph F hF).2.2 x BoundarylessManifold.isInteriorPoint)
      (hS.neg_orientation.2.2 x BoundarylessManifold.isInteriorPoint)

/-- The open exterior has a point. -/
theorem nonempty_openExterior (T : Tube K) : Nonempty (openExterior T) := by
  refine ⟨⟨T 0 (0, 2), fun h => ?_⟩⟩
  obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 h
  rw [(T.injective he).2.1, mem_closedBall_zero_iff] at hw
  norm_num at hw

/-- **The degree exists and is not zero.** -/
theorem exists_hasSphereDegree
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS)
    (hi : IsH1Bordism i) (hz : IsRelativeFundamentalCycle z) :
    ∃ d ≠ 0, HasSphereDegree T zS i z d := by
  obtain ⟨hspin, -, hemb, hrange, -⟩ := hi
  have := hspin.2.1
  obtain ⟨zM, hzM, hdzM, hgen⟩ := exists_boundaryCycle hspin.1 hemb hrange hz
  obtain ⟨x⟩ := nonempty_openExterior T
  obtain ⟨d, hd⟩ := HasLocalDegree.exists_of_boundary_mem isOrientation_sphere
    (isLocalCycleAt_sphereCycle hS) (isOpenEmbedding_openSurgery T) zM x
    (by rw [hdzM]; exact Submodule.zero_mem _)
  refine ⟨d, fun hd0 => ?_, zM, hzM, hdzM, fun y => hd.eq_of_isPreconnected isOrientation_sphere
    (isLocalCycleAt_sphereCycle hS) (isPreconnected_openExterior T)
    (isOpenEmbedding_openSurgery T) hdzM y⟩
  subst hd0
  exact one_ne_zero ((hgen (openSurgery T x)).eq_zero_of_homologousRel
    (exists_chart_of_range_eq_boundary hemb hrange _) (k := 1)
    (by
      rw [one_smul]
      exact hd.homologousRel_zero (isOpen_openExterior T)
        (isOpenEmbedding_openSurgery T).injective))

/-- **Maps of surgeries multiply the degree.** -/
theorem HasSphereDegree.of_surgery_map
    (hS : Manifold.IsFundamentalCycle (Manifold.sphereOrientation 3) zS) {d c : ℤ}
    (h : HasSphereDegree T zS i z d) (F : C(Sphere₃, Sphere₃)) (hF : Function.Injective F)
    (hFE : MapsTo F (openExterior T) (openExterior T'))
    (H : T.ZeroSurgerySpace ≃ₜ T'.ZeroSurgerySpace)
    (hH : ∀ x : openExterior T, H (openSurgery T x) = openSurgery T' ⟨F x, hFE x.2⟩)
    (hc : ∀ x, HomologousRel {x}ᶜ (singularChainPush 3 F zS) (c • zS)) :
    HasSphereDegree T' zS (i.comp (H.symm : C(T'.ZeroSurgerySpace, T.ZeroSurgerySpace))) z
      (d * c) := by
  obtain ⟨zM, hzM, hdzM, hd⟩ := h
  let H' : C(T.ZeroSurgerySpace, T'.ZeroSurgerySpace) := H
  have hdH : singularChainBoundary T'.ZeroSurgerySpace 3 (singularChainPush 3 H' zM) = 0 := by
    rw [singularChainBoundary_singularChainPush, hdzM, map_zero]
  obtain ⟨x⟩ := nonempty_openExterior T
  refine ⟨singularChainPush 3 H' zM, ?_, hdH, fun y => ((hd x).map (g' := openSurgery T') F hF hFE
    H' H.injective (fun y => (hH y).symm) (hc _)).eq_of_isPreconnected isOrientation_sphere
    (isLocalCycleAt_sphereCycle hS) (isPreconnected_openExterior T')
    (isOpenEmbedding_openSurgery T') hdH y⟩
  rw [← singularChainPush_comp, ← hzM]
  congr 2
  ext p
  exact congrArg i (H.symm_apply_apply p)

end FarTopology.Rank
