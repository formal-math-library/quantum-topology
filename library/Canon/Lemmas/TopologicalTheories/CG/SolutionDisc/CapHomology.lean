/-
The homology of the capped filling of a zero surgery.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.Cap
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.HandleNhd
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SurgerySpace
import Canon.Lemmas.Knot.Solvable.MeridianClass
import Canon.Lemmas.Knot.Solvable.SpliceGluedHomology

/-!
# The homology of a capped filling

When the zero surgery is bijective on first homology into its filling `W`, capping `W` by the
handle along the new solid torus kills the first homology and keeps the second.

Route: the new solid torus carries the first homology of the surgery, as its longitude is a
meridian of the knot, and Mayer–Vietoris applies to the two collared pieces.

## Main results

* `FarTopology.CG.bijective_map_surgeryTorus`: the new solid torus gives the first homology.
* `FarTopology.CG.homology_cap`: connectedness and homology of the capped manifold.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function
open TopManifold TopManifold.SolidTorusGluing SingularHomology
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot Manifold3
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {z : C(Circle × ℂ, T.ZeroSurgerySpace)}

/-- The new solid torus of a zero surgery gives its first homology. -/
theorem bijective_map_surgeryTorus (hT : T.IsZeroFramed)
    (hzn : ∀ (u : Circle) (w : closedBall (0 : ℂ) 1), z (u, (w : ℂ)) = T.newTorus (w, u)) :
    Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom z)) := by
  refine integralH1.bijective_map_of_circle_prod z ?_
  let μ : C(Circle, T.exterior) :=
    ⟨fun u => T.framingTorus (1, u), T.isClosedEmbedding_framingTorus.continuous.comp (by fun_prop)⟩
  have hμ : ∀ u, (μ u : Sphere₃) = T 0 (0, (u : ℂ)) := fun u => by
    show (T.framingTorus (1, u) : Sphere₃) = _
    rw [← Circle.exp_zero, T.framingTorus_exp]
  refine isDehnSurgeryVia_zeroSurgerySpace.bijective_map_meridian T.isDehnSurgery_zeroSurgerySpace
    hT μ hμ _ fun u => ?_
  show z (u, ((⟨1, by simp⟩ : closedBall (0 : ℂ) 1) : ℂ)) = _
  rw [hzn]
  exact (T.toSurgery_eq_newTorus_iff.2 ⟨0, hμ u, by simp⟩).symm

variable {W : Type} [TopologicalSpace W] [CompactSpace W] [ConnectedSpace W]
  {i : C(T.ZeroSurgerySpace, W)}

/-- **The homology of the capped filling.** -/
theorem homology_cap (hT : T.IsZeroFramed) (hW : IsTopologicalManifold 4 W) (hi : IsEmbedding i)
    (hib : range i = boundary 4 W)
    (hiH : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    (hz : IsOpenEmbedding z)
    (hzn : ∀ (u : Circle) (w : closedBall (0 : ℂ) 1), z (u, (w : ℂ)) = T.newTorus (w, u)) :
    ConnectedSpace (Glued (i ∘ z) handleTorus) ∧
      Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (Glued (i ∘ z) handleTorus))) ∧
      Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom (inlMap (i ∘ z) handleTorus))) := by
  set M₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hj : IsEmbedding (i ∘ z) := hi.comp hz.isEmbedding
  have hH := isTopologicalManifold_handle
  have : ConnectedSpace Handle :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ × ℂ) 1).isConnected ⟨0, by simp⟩)
  have := contractibleSpace_handle
  have hball : Convex ℝ (closedBall (0 : ℂ) 1) := convex_closedBall 0 1
  have : PathConnectedSpace ↥(closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    (hball.isPathConnected ⟨0, by simp⟩)
  let κ : C(Circle × ↥(closedBall (0 : ℂ) 1), Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hκ : IsEmbedding κ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let s₁ := i.comp (z.comp κ)
  let s₂ := handleTorus.comp κ
  have hr₁ : range s₁ = i '' (z '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← image_comp, ← range_seam]
    rfl
  have hr₂ : range s₂ = range (seam handleTorus) := rfl
  obtain ⟨Q₁, hQ₁, hsQ₁, hd₁⟩ := exists_seamNhd hW hi hib hz
  obtain ⟨Q₂, hQ₂, hsQ₂, hd₂⟩ := exists_handleTorus_nhd
  have hcov : range (inlMap (i ∘ z) handleTorus) ∪ range (inrMap (i ∘ z) handleTorus) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  obtain ⟨hgen, -, htwo⟩ := homology_of_pieces M₀
    (isClosedEmbedding_inlMap hW hj hH isEmbedding_handleTorus)
    (isClosedEmbedding_inrMap hW hj hH isEmbedding_handleTorus) hcov (s₁ := s₁) (s₂ := s₂)
    (hi.comp (hz.isEmbedding.comp hκ))
    (fun p => GluedSpace.inl_seam (a := seam (i ∘ z)) (b := seam handleTorus) p)
    (fun x y h => by
      obtain ⟨u, hu, rfl, rfl⟩ :=
        (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
      exact ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl, rfl⟩)
    hQ₁ hQ₂ (hr₁ ▸ hsQ₁) (hr₂ ▸ hsQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂)
  let o : C(Circle, Circle × ↥(closedBall (0 : ℂ) 1)) := ⟨fun u => (u, ⟨1, by simp⟩), by fun_prop⟩
  let o' : C(Circle, Circle × ℂ) := ⟨fun u => (u, 1), by fun_prop⟩
  have hs₁ : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
      (TopCat.ofHom s₁)) := by
    have hz' : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).map
        (TopCat.ofHom (i.comp (z.comp o')))) := by
      rw [show TopCat.ofHom (i.comp (z.comp o')) =
        TopCat.ofHom o' ≫ TopCat.ofHom z ≫ TopCat.ofHom i from rfl, Functor.map_comp,
        Functor.map_comp, ConcreteCategory.coe_comp, ConcreteCategory.coe_comp]
      exact (hiH.comp (bijective_map_surgeryTorus hT hzn)).comp
        (bijective_homology_circle_prod_one 1)
    rw [show TopCat.ofHom (i.comp (z.comp o')) = TopCat.ofHom o ≫ TopCat.ofHom s₁ from rfl,
      Functor.map_comp, ConcreteCategory.coe_comp,
      Bijective.of_comp_iff _ (bijective_homology_circle_prod hball ⟨1, by simp⟩ 1)] at hz'
    exact hz'
  have hP₂ : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj M₀).obj
      (TopCat.of (Circle × ↥(closedBall (0 : ℂ) 1)))) := by
    have := subsingleton_singularHomology_circle (n := 2) le_rfl
    exact (bijective_homology_circle_prod hball ⟨1, by simp⟩ 2).2.subsingleton
  have h1 := subsingleton_singularHomology_of_contractibleSpace M₀ one_ne_zero Handle
  have h2 := subsingleton_singularHomology_of_contractibleSpace M₀ two_ne_zero Handle
  refine ⟨connectedSpace_glued, ⟨fun x y => ?_⟩, ⟨fun x y h => ?_, fun x => ?_⟩⟩
  · suffices hzero : ∀ x : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj M₀).obj
        (TopCat.of (Glued (i ∘ z) handleTorus)), x = 0 by rw [hzero x, hzero y]
    intro x
    obtain ⟨u, v, rfl⟩ := hgen x
    obtain ⟨p, hp⟩ := hs₁.2 u
    have hc : (inlMap (i ∘ z) handleTorus).comp s₁ = (inrMap (i ∘ z) handleTorus).comp s₂ :=
      ContinuousMap.ext fun q => GluedSpace.inl_seam (a := seam (i ∘ z)) (b := seam handleTorus) q
    rw [← hp, Subsingleton.elim v 0, map_zero, add_zero, ← homology_map_comp_apply, hc,
      homology_map_comp_apply]
    exact (congrArg _ (h1.elim _ 0)).trans (map_zero _)
  · have := (htwo hs₁.1 hP₂).1 (a₁ := (x, 0)) (a₂ := (y, 0)) (by simpa using h)
    exact (Prod.ext_iff.1 this).1
  · obtain ⟨⟨u, v⟩, rfl⟩ := (htwo hs₁.1 hP₂).2 x
    refine ⟨u, ?_⟩
    show _ = _ + _
    rw [Subsingleton.elim v 0, map_zero, add_zero]

end FarTopology.CG
