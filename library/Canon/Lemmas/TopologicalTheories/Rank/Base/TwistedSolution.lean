/-
A solution from a band with twice twisted framing.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.TwistedSurfaces
import Canon.Lemmas.Knot.HalfSolvable.Slice.Entry
import Canon.Lemmas.Knot.HalfSolvable.Slice.HandlebodyProd
import Canon.Lemmas.Knot.Solvable.SurfaceLagrangian

/-!
# A `0`-solution with a twice twisted band

The four-manifold `B⁴ ∪ (H × S¹)` of a band is a `0`-solution once the band carries a knot whose
parallels link twice: the resolved point and its dual torus are framed surfaces meeting once.

## Main results

* `FarTopology.Rank.Base.isSolution_zero_of_twisted_tube`: the solution.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open Surface.StandardSolid
open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint)
open Knot (Link Tube curveLinkingNumber stereoInv)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- **The `0`-solution.** -/
theorem isSolution_zero_of_twisted_tube {L₀ : Link (𝓡 3) Sphere₃ 1} {T : Tube L₀}
    (hT : T.IsZeroFramed) (β : C(Surface.StandardCut.carrier 1 × ℝ, T.exterior))
    {W : Type} [TopologicalSpace W] [CompactSpace W] [ConnectedSpace W]
    (hman : TopManifold.IsTopologicalManifold 4 W)
    (hor : Nonempty (TopManifold.Orientation 4 W))
    {j : (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) → W} (hj : IsClosedEmbedding j)
    {j₂ : Manifold3.smoothHandlebody 1 × Circle → W} (hj₂ : IsClosedEmbedding j₂)
    (hcov : range j ∪ range j₂ = univ)
    (hglue : ∀ (x : Surface.StandardCut.carrier 1) (s : Icc (-1 : ℝ) 1),
      j ⟨(β (x, s)).1.1, sphere_subset_closedBall (β (x, s)).1.2⟩ =
        j₂ (⟨x.1, Surface.StandardSolid.standard_subset_solid 1 x.2.1⟩, arcPoint s))
    (hmeet : ∀ a b, j a = j₂ b → ∃ (x : Surface.StandardCut.carrier 1) (s : Icc (-1 : ℝ) 1),
      (a : EuclideanSpace ℝ (Fin 4)) = (β (x, s)).1.1 ∧
        (b.1 : EuclideanSpace ℝ (Fin 3)) = x.1 ∧ b.2 = arcPoint s)
    (hH1 : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] ℤ))
    (hH2 : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] (Fin (2 * 1) → ℤ)))
    (i : C(T.ZeroSurgerySpace, W)) (hi : IsEmbedding i)
    (hrange : range i = TopManifold.boundary 4 W)
    (hisur : Function.Surjective ((ModuleCat.Hom.hom (((singularHomologyFunctor (ModuleCat.{0} ℤ)
      1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : Tube K)
    (hlk : (curveLinkingNumber (K 0) fun t => Tk 0 (t, 1)).natAbs = 2)
    {w : ℝ → ℝ} (hw : IsOpenEmbedding w) (hwb : ∀ x, |w x| < 1 / 4)
    {s : ℝ → Ioo (-1 : ℝ) 1} (hs : IsOpenEmbedding s)
    (htube : ∀ t (z : ℂ), stereoInv (Tk 0 (t, z)) = (β (⟨rotate (Circle.exp (w z.re))
      (meridianPoint 0 t 0), rotate_meridianPoint_mem t (hwb z.re).le⟩, s z.im)).1) :
    TopManifold.IsSolution 0 i := by
  have : T2Space W := hman.2.1
  obtain ⟨F, hF, hFmeet⟩ := exists_surfaces_of_twisted_tube β hj hj₂ hcov
    (fun x y hxy => by
      obtain ⟨a, r, ha, hb, -⟩ := hmeet x y hxy
      exact ⟨by rw [ha]; exact mem_sphere_zero_iff_norm.1 (β (a, (r : ℝ))).1.2,
        by rw [hb]; exact a.2.1⟩)
    (fun a r hr => hglue a ⟨r, abs_le.1 hr⟩) Tk hlk hw hwb hs htube
  have hbij := Knot.HalfSolvable.bijective_zeroSurgery_of_surjective hT i hH1 hisur
  have : Module.Free ℤ ((singularChainComplexB ℤ W).homology 1) :=
    Module.Free.of_equiv hH1.some.symm
  exact TopManifold.isSolution_of_meetInPairs i hman hor hi hrange hbij hF hFmeet
    ⟨hH2.some.trans (LinearEquiv.funCongrLeft ℤ ℤ (finSumFinEquiv.trans (finCongr
      (two_mul 1).symm)))⟩

end FarTopology.Rank.Base

end
