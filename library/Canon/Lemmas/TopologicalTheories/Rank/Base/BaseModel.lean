/-
The glued four-manifold of a base knot with its degree and fundamental cycle.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseClasses
import Canon.Lemmas.TopologicalTheories.Rank.Base.BaseSolution
import Canon.Lemmas.TopologicalTheories.Rank.Base.MeridianHom
import Canon.Lemmas.TopologicalTheories.Rank.Base.Seam.Setting
import Canon.Lemmas.TopologicalTheories.Rank.Orientation.FundamentalCycle
import Canon.Lemmas.Knot.HalfSolvable.Exterior
import Canon.Lemmas.Knot.HalfSolvable.Slice.Model

/-!
# The model of a base knot

The ball and the solid torus times the circle glued along the band of a base knot are a
`0`-solution with a relative fundamental cycle, a map to the circle that is trivial on the ball
and the collapse on the circle of the product, and a meridian of degree one for the winding
cocycle pulled back by this map.

## Main results

* `FarTopology.Rank.Base.exists_baseModel`: the model.
-/

open Set Metric Topology CategoryTheory AlgebraicTopology
open Knot.CappedTube (Sphere₃)
open Knot.SliceBoundary (arcPoint)
open Knot (Link Tube curveLinkingNumber stereoInv)
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open TopologicalFour.InfiniteRank (pullCochain)
open scoped Manifold

noncomputable section

namespace FarTopology.Rank.Base

/-- The winding cocycle pulled back by a constant map to the point `1` is trivial. -/
theorem pullCochain_circleCochain_const (X : Type) [TopologicalSpace X] :
    pullCochain (ContinuousMap.const X (1 : Circle)) circleCochain = 1 := by
  have h : collapse (arcPoint 0) = 1 := collapse_arcPoint (by norm_num)
  have h' : ContinuousMap.const X (1 : Circle) =
      collapse.comp (ContinuousMap.const X (arcPoint 0)) := ContinuousMap.ext fun _ => h.symm
  have hc : pullCochain (collapse.comp (ContinuousMap.const X (arcPoint 0))) circleCochain =
      pullCochain (ContinuousMap.const X (arcPoint 0)) collapseCochain := rfl
  rw [h', hc]
  funext σ
  rw [pullCochain_collapseCochain_eq_one (ContinuousMap.const X (arcPoint 0)) fun _ => h]
  rfl

/-- **The model of a base knot**: from a band and a tube about the oval whose parallel links it
twice, the `0`-solution with its pieces, its map to the circle, its cycle and its degree. -/
theorem exists_baseModel {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} (hT : T.IsZeroFramed)
    (β : C(Surface.StandardCut.carrier 1 × ℝ, T.exterior)) (hβ : IsOpenEmbedding β)
    (r : TopManifold.boundary 2 (Surface.StandardCut.carrier 1) ≃ₜ Circle)
    (hrim : ∀ z s, β (z.1, s) = T.framingTorus (r z, arcPoint s))
    (htor : ∀ q, β q ∈ range T.framingTorus →
      q.1 ∈ TopManifold.boundary 2 (Surface.StandardCut.carrier 1))
    {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (Tk : Tube K)
    (hlk : (curveLinkingNumber (K 0) fun t => Tk 0 (t, 1)).natAbs = 2)
    {ρ s : ℝ → ℝ} (hρ : IsOpenEmbedding ρ) (hρb : ∀ x, |ρ x| < 1 / 4)
    (hs : IsOpenEmbedding s) (hsb : ∀ y, |s y| < 1)
    (htube : ∀ t (z : ℂ), stereoInv (Tk 0 (t, z)) =
      (β (⟨torusPoint (ρ z.re, t), torusPoint_oval_mem (hρb z.re) t⟩, s z.im)).1) :
    ∃ (W : Type) (_ : TopologicalSpace W) (j : C(closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, W))
      (j₂ : C(SolidCircle, W)) (p : C(W, Circle)) (i : C(T.ZeroSurgerySpace, W))
      (z : singularChain W 4) (μ : C(Circle, T.ZeroSurgerySpace))
      (ψ : FundamentalGroup W (i (μ 1)) →* Multiplicative ℤ),
      (IsClosedEmbedding j ∧ IsClosedEmbedding j₂ ∧ range j ∪ range j₂ = univ) ∧
      (∀ (x : Surface.StandardCut.carrier 1) (s : Icc (-1 : ℝ) 1),
        j ⟨(β (x, s)).1.1, sphere_subset_closedBall (β (x, s)).1.2⟩ =
          j₂ (⟨x.1, Surface.StandardSolid.standard_subset_solid 1 x.2.1⟩, arcPoint s)) ∧
      (∀ a b, j a = j₂ b → ∃ (x : Surface.StandardCut.carrier 1) (s : Icc (-1 : ℝ) 1),
        (a : EuclideanSpace ℝ (Fin 4)) = (β (x, s)).1.1 ∧
          (b.1 : EuclideanSpace ℝ (Fin 3)) = x.1 ∧ b.2 = arcPoint s) ∧
      (CompactSpace W ∧ IsTopologicalManifold 4 W ∧ ConnectedSpace W) ∧
      IsEmbedding i ∧ range i = boundary 4 W ∧ IsRelativeFundamentalCycle z ∧
      Module.finrank ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W)) = 2 ∧
      TopManifold.IsSolution 0 i ∧
      p.comp j = ContinuousMap.const _ 1 ∧ p.comp j₂ = collapse.comp ContinuousMap.snd ∧
      pullCochain j₂ (pullCochain p circleCochain) = solidCocycle ∧
      pullCochain j (pullCochain p circleCochain) = 1 ∧
      Generates μ ∧ ψ (FundamentalGroup.map i (μ 1) (loopClass μ)) = Multiplicative.ofAdd 1 ∧
      IsGroupCocycle (pullCochain p circleCochain) ∧
      InducesHom (pullCochain p circleCochain) (i (μ 1)) ψ := by
  obtain ⟨W, _, j, j₂, hj, hglue, hmeet, ⟨hWc, hWman, hWconn, hWor⟩, hH1, hH2, i, hi, hrange,
    hisur⟩ := Knot.HalfSolvable.exists_model
      (Surface.StandardSolid.nonempty_orientation_prodCircle 1) β hβ r hrim htor
  have hsol := isSolution_zero_of_ovalTube hT β hWman hWor hj.1 hj.2.1 hj.2.2 hglue hmeet hH1 hH2
    i hi hrange hisur Tk hlk hρ hρb hs hsb htube
  have hbij := Knot.HalfSolvable.bijective_zeroSurgery_of_surjective hT i hH1 hisur
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalCycle hWman hWor.some
  have := hWman.locallyPathConnectedSpace
  have : PathConnectedSpace W := pathConnectedSpace_iff_connectedSpace.2 hWconn
  have : PathConnectedSpace T.ZeroSurgerySpace :=
    Knot.HalfSolvable.pathConnectedSpace_zeroSurgerySpace T
  obtain ⟨p, hpj, hpj₂⟩ := exists_collapseMap (IsSeamGlued.of_model hβ r hrim htor hj hglue hmeet)
    collapse fun t ht => collapse_arcPoint (abs_le.2 ht)
  have hpj' : p.comp j = ContinuousMap.const _ 1 := ContinuousMap.ext hpj
  have hpj₂' : p.comp j₂ = collapse.comp ContinuousMap.snd := ContinuousMap.ext hpj₂
  let x₀ : Surface.StandardCut.carrier 1 :=
    ⟨torusPoint (0, 0), torusPoint_oval_mem (by norm_num) 0⟩
  let c : C(Circle, W) := j₂.comp
    ((ContinuousMap.const Circle
      ⟨x₀.1, Surface.StandardSolid.standard_subset_solid 1 x₀.2.1⟩).prodMk (ContinuousMap.id _))
  obtain ⟨μ, ψ, hμ, hψ, ha, hind⟩ := exists_meridianHom i hbij hH1 p c
    (ContinuousMap.ext fun w => hpj₂ _)
  refine ⟨W, _, j, j₂, p, i, z, μ, ψ, hj, hglue, hmeet, ⟨hWc, hWman, hWconn⟩, hi, hrange, hz, ?_,
    hsol, hpj', hpj₂', ?_, ?_, hμ, hψ, ha, hind⟩
  · rw [hH2.some.finrank_eq]
    simp
  · show pullCochain (p.comp j₂) circleCochain = solidCocycle
    rw [hpj₂']
    rfl
  · show pullCochain (p.comp j) circleCochain = 1
    rw [hpj']
    exact pullCochain_circleCochain_const _

end FarTopology.Rank.Base

end
