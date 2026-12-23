import Canon.Lemmas.Checks.SurfaceCurves.ChiMinus
import Canon.Lemmas.Duality.ConvexChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantumRep.ThickenedStandard
import Canon.Lemmas.SingularHomology.OrientingCycle
import Canon.Lemmas.Surface.TorusType
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.ThurstonComplexity
import Canon.Topology.ThreeManifold.TwoSided

/-!
# Closed surfaces that bound in the 3-sphere

A thickening of the standard surface of genus `g` embeds in Euclidean space, so the surface bounds
there and in the 3-sphere.

## Main results

* `BoundingSurfaces.chiMinus_closedSurface`
* `BoundingSurfaces.exists_surface_sphere`
-/

open AlgebraicTopology Manifold Module Metric
open scoped Manifold ContDiff

noncomputable section

namespace BoundingSurfaces

/-- The product of the standard surface with the line embeds openly in space. -/
theorem exists_isOpenEmbedding_standard (g : ℕ) :
    ∃ j : Surface.standard g × ℝ → EuclideanSpace ℝ (Fin 3), Topology.IsOpenEmbedding j := by
  obtain ⟨δ, -, hinj, hbij⟩ := QuantumRep.exists_pos_standardThickening g
  have hj := QuantumRep.contMDiff_standardThickening g δ
  have hl : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (QuantumRep.standardThickening g δ) :=
    fun q => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (.of_forall fun y => hj y) (hbij q)
  exact ⟨_, .of_continuous_injective_isOpenMap hj.continuous hinj hl.isOpenMap⟩

/-- The 3-sphere, charted over the half-space. -/
abbrev ThreeSphere : Type :=
  OverHalfSpace 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- The closed surface of genus `g`, charted over the half-plane. -/
abbrev ClosedSurface (g : ℕ) : Type :=
  OverHalfSpace 2 (Surface.standard g)

/-- The Thurston complexity of the closed surface of genus `g`. -/
theorem chiMinus_closedSurface (g : ℕ) : Surface.chiMinus (ClosedSurface g) = 2 * g - 2 := by
  have h : Surface.HasChiMinus (ClosedSurface g) (2 * g - 2) :=
    ⟨1, fun _ => Set.univ, fun _ => g, fun _ => 0, fun _ => isOpen_univ,
      fun i j hij => (hij (Subsingleton.elim i j)).elim, Set.iUnion_const _,
      fun _ => Surface.isOfType_of_homeomorph_standard
        ((Homeomorph.Set.univ _).trans (ModelChange.homeomorph _ _ _).symm),
      by simp [Surface.chiMinusOfType]⟩
  rw [Surface.chiMinus, show {c | Surface.HasChiMinus (ClosedSurface g) c} = {2 * g - 2} from
    Set.ext fun c => ⟨fun hc => Nat.cast_injective ((Checks.HasChiMinus.eq_sum_components hc).trans
      (Checks.HasChiMinus.eq_sum_components h).symm), fun hc => hc ▸ h⟩, csInf_singleton]

/-- The closed surface is compact. -/
instance (g : ℕ) : CompactSpace (ClosedSurface g) :=
  isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)

/-- A closed oriented manifold has an orienting cycle, the real chain of an integral cycle. -/
theorem exists_orientingCycle {M : Type} {d : ℕ} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace (d + 1)) M] [IsManifold (𝓡∂ (d + 1)) 1 M]
    [BoundarylessManifold (𝓡∂ (d + 1)) M] (o : Manifold.Orientation (𝓡∂ (d + 1)) M) :
    ∃ (F : (TopCat.of M).OrientingCycle ((𝓡∂ (d + 1)).boundary M) (d + 1))
      (z : singularChain M (d + 1)), singularChainBoundary M (d + 1) z = 0 ∧
        F.cycle = OrientingCycles.realChain z := by
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o (n := d + 1) (by simp)
  obtain ⟨F, hF⟩ := OrientingCycles.exists_orientingCycle_of_isFundamentalCycle hz
  exact ⟨F, z, hz.boundary_eq_zero, hF⟩

/-- The 3-sphere is orientable. -/
theorem nonempty_orientingCycle_threeSphere :
    Nonempty ((TopCat.of ThreeSphere).OrientingCycle ((𝓡∂ 3).boundary ThreeSphere) 3) := by
  have : IsManifold (𝓡 3) 1 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := .of_le (n := ∞) (by simp)
  obtain ⟨F, -⟩ := exists_orientingCycle (d := 2)
    (OverHalfSpace.orientation 3 (sphereOrientation 3))
  exact ⟨F⟩

/-- In the 3-sphere there is a two-sided closed surface of every genus, and it bounds. -/
theorem exists_surface_sphere (g : ℕ) :
    ∃ (f : C(ClosedSurface g, ThreeSphere))
      (o : (TopCat.of (ClosedSurface g)).OrientingCycle ((𝓡∂ 2).boundary (ClosedSurface g)) 2),
      (f.IsTwoSided ∧ f '' (𝓡∂ 2).boundary (ClosedSurface g) ⊆ (𝓡∂ 3).boundary ThreeSphere) ∧
      ((TopCat.of ThreeSphere).relativeBoundaries ((𝓡∂ 3).boundary ThreeSphere) 2).mkQ
        (TopCat.pushRealChain (TopCat.ofHom f) 2 o.cycle) = 0 := by
  have : IsManifold (𝓡 2) 1 (Surface.standard g) := .of_le (n := ∞) (by simp)
  obtain ⟨o, z, hz, ho⟩ := exists_orientingCycle (d := 1)
    (OverHalfSpace.orientation 2 (Surface.standardOrientation g))
  obtain ⟨j, hj⟩ := exists_isOpenEmbedding_standard g
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let s : EuclideanSpace ℝ (Fin 3) → ThreeSphere :=
    (stereographic' 3 (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere _ _)).symm
  have hs : Topology.IsOpenEmbedding s :=
    OpenPartialHomeomorph.isOpenEmbedding _ (by simp)
  let J : C(ClosedSurface g × ℝ, ThreeSphere) := ⟨s ∘ j, (hs.comp hj).continuous⟩
  let i : C(ClosedSurface g, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun x => j (x, 0), hj.continuous.comp (by fun_prop)⟩
  let S : C(EuclideanSpace ℝ (Fin 3), ThreeSphere) := ⟨s, hs.continuous⟩
  let f : C(ClosedSurface g, ThreeSphere) := S.comp i
  refine ⟨f, o, ⟨⟨f.continuous.isClosedEmbedding fun x y h => ?_, ⟨J, hs.comp hj, fun x => rfl⟩⟩,
    ?_⟩, ?_⟩
  · exact congrArg Prod.fst ((hs.comp hj).injective h)
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty, Set.image_empty]
    exact Set.empty_subset _
  · obtain ⟨b, hb⟩ := exists_boundary_eq_of_subsingleton_homology 1
      (subsingleton_singularHomology_of_contractibleSpace (ModuleCat.of ℤ (ULift.{0} ℤ)) two_ne_zero
        (EuclideanSpace ℝ (Fin 3)))
      (show singularChainBoundary _ 2 (singularChainPush 2 i z) = 0 by
        rw [singularChainBoundary_singularChainPush, hz, map_zero])
    refine (Submodule.Quotient.mk_eq_zero _).2
      (Submodule.mem_sup_left ⟨OrientingCycles.realChain (singularChainPush 3 S b), ?_⟩)
    rw [OrientingCycles.realSingularBoundary_realChain, singularChainBoundary_singularChainPush, hb,
      ho, OrientingCycles.pushRealChain_realChain, ← singularChainPush_comp]

end BoundingSurfaces
