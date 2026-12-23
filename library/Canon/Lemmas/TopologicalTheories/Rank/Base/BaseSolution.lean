/-
The solution of a base knot from a tube in the band of its oval.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseTubes
import Canon.Lemmas.TopologicalTheories.Rank.Base.TwistedSolution

/-!
# The solution of a base knot

The tubes about the oval are tubes in the band in turned meridian coordinates, so a four-manifold
of the band is a `0`-solution when their parallels link them twice.

## Main results

* `FarTopology.Rank.Base.isSolution_zero_of_ovalTube`: the solution.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint)
open Knot (Link Tube curveLinkingNumber stereoInv)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- **The `0`-solution of a base knot**, from a tube about its oval whose parallel links it
twice. -/
theorem isSolution_zero_of_ovalTube {L₀ : Link (𝓡 3) Sphere₃ 1} {T : Tube L₀}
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
    {ρ s : ℝ → ℝ} (hρ : IsOpenEmbedding ρ) (hρb : ∀ x, |ρ x| < 1 / 4)
    (hs : IsOpenEmbedding s) (hsb : ∀ y, |s y| < 1)
    (htube : ∀ t (z : ℂ), stereoInv (Tk 0 (t, z)) =
      (β (⟨torusPoint (ρ z.re, t), torusPoint_oval_mem (hρb z.re) t⟩, s z.im)).1) :
    TopManifold.IsSolution 0 i := by
  refine isSolution_zero_of_twisted_tube hT β hman hor hj hj₂ hcov hglue hmeet hH1 hH2 i hi
    hrange hisur Tk hlk hρ hρb (s := fun y => ⟨s y, abs_lt.1 (hsb y)⟩)
    (IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal hs) fun t z => ?_
  simp only [htube, torusPoint_eq_rotate]

end FarTopology.Rank.Base

end
