/-
The figures of coupons at several embedded planes.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.FamilyPoints
import Canon.Lemmas.RibbonGraph.Surface.PlaneStacks

/-!
# Values of the points at several planes

The functor of points at several embedded planes sends a family of morphisms to the morphism of
one diagram: the images of their coupons. So it depends only on these images, and renumbering the
planes renumbers the variables.

## Main statements

* `RibbonGraphB.SkeinCat.exists_pointsOf_map_eq_homMk`: the value on morphisms.
* `RibbonGraphB.SkeinCat.pointsOf_reindex`: renumbering.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

namespace SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) (hθ : TensorCat.IsRibbon θ)
  {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {U : Opens N}

omit [T2Space N] in
/-- A morphism equal as an arrow to that of a diagram is the morphism of a diagram with the same
figure. -/
theorem exists_eq_homMk_of_arrow_mk_eq {P Q : SkeinCat k θ U (C := C)} {g : P ⟶ Q}
    {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {D : SurfaceDiagram U A B}
    (h : Arrow.mk g = Arrow.mk (homMk k θ D)) :
    ∃ D' : SurfaceDiagram U (boundary k θ P) (boundary k θ Q),
      g = homMk k θ D' ∧ D'.figure = D.figure := by
  obtain rfl : P = obj k θ A := congrArg (·.left) h
  obtain rfl : Q = obj k θ B := congrArg (·.right) h
  exact ⟨D, Arrow.mk_injective _ _ h, rfl⟩

/-- The coupon at an embedded plane is the morphism of the image of the drawn coupon. -/
theorem exists_pointCouponAt_map_eq_homMk (φ : PlaneEmbedding N) (hW : φ.range ≤ U) {a b : C}
    (f : a ⟶ b) :
    ∃ T : SurfaceDiagram U (boundary k θ ((pointCouponAt k θ hθ φ hW).obj a))
        (boundary k θ ((pointCouponAt k θ hθ φ hW).obj b)),
      (pointCouponAt k θ hθ φ hW).map f = homMk k θ T ∧
        T.figure = (couponDiagram f).toSurface.figure.map φ.toFun := by
  have h := arrow_mk_eq_of_heq (induced_obj k θ φ.toFun φ.contMDiff φ.injective φ.det_pos
      (fun p _ => hW (φ.mem_range p)) _)
    (induced_obj k θ φ.toFun φ.contMDiff φ.injective φ.det_pos (fun p _ => hW (φ.mem_range p)) _)
    (induced_map_homMk k θ φ.toFun φ.contMDiff φ.injective φ.det_pos
      (fun p _ => hW (φ.mem_range p))
      ((couponDiagram f).toSurface.inclusion (le_top : openSquareOpens ≤ ⊤)))
  obtain ⟨T, hT, hTf⟩ := exists_eq_homMk_of_arrow_mk_eq k θ h
  exact ⟨T, hT, hTf.trans (SurfaceDiagram.figure_map _ _ _ _ _ _ _)⟩

/-- **Coupons at several planes.** A family of morphisms goes to the morphism of the diagram of
the images of their coupons. -/
theorem exists_pointsOf_map_eq_homMk {r : ℕ} {φ : Fin r → PlaneEmbedding N}
    (hφ : PlaneEmbedding.PairwiseDisjoint φ) (hle : ∀ i, (φ i).range ≤ U) {X Y : Fin r → C}
    (f : X ⟶ Y) :
    ∃ D : SurfaceDiagram U (boundary k θ ((pointsOf k θ hθ hφ hle).obj X))
        (boundary k θ ((pointsOf k θ hθ hφ hle).obj Y)),
      (pointsOf k θ hθ hφ hle).map f = homMk k θ D ∧
        D.figure = ⨆ i, (couponDiagram (f i)).toSurface.figure.map (φ i).toFun := by
  choose T hT hTf using fun i => exists_pointCouponAt_map_eq_homMk k θ hθ (φ i) le_rfl (f i)
  obtain ⟨D, hD⟩ := SurfaceDiagram.exists_figure_iSup hle hφ T
  exact ⟨D, (congrArg (juxtaposeFamily k θ hle hφ).map (funext hT)).trans
    (juxtaposeFamily_map_homMk k θ hle hφ T hD), hD.trans (iSup_congr hTf)⟩

variable {r : ℕ} {φ : Fin r → PlaneEmbedding N} (hφ : PlaneEmbedding.PairwiseDisjoint φ)
  (hle : ∀ i, (φ i).range ≤ U)

/-- A functor with the same points and the same figures of coupons is that of points. -/
theorem eq_pointsOf {G : (Fin r → C) ⥤ SkeinCat k θ U}
    (hobj : ∀ X, (boundary k θ (G.obj X)).pts =
      Set.range fun i => ((φ i).framed, X i, true))
    (hmap : ∀ {X Y : Fin r → C} (f : X ⟶ Y),
      ∃ D : SurfaceDiagram U (boundary k θ (G.obj X)) (boundary k θ (G.obj Y)),
        G.map f = homMk k θ D ∧
          D.figure = ⨆ i, (couponDiagram (f i)).toSurface.figure.map (φ i).toFun) :
    G = pointsOf k θ hθ hφ hle := by
  refine functor_eq_of_arrow_mk_eq fun {X Y} f => ?_
  obtain ⟨D, hD, hDf⟩ := hmap f
  obtain ⟨E, hE, hEf⟩ := exists_pointsOf_map_eq_homMk k θ hθ hφ hle f
  rw [hD, hE]
  exact arrow_mk_homMk_eq_of_figure_eq k θ
    (SurfaceBoundary.ext_pts ((hobj X).trans (pts_pointsOf_obj k θ hθ hφ hle X).symm))
    (SurfaceBoundary.ext_pts ((hobj Y).trans (pts_pointsOf_obj k θ hθ hφ hle Y).symm))
    (hEf.trans hDf.symm)

/-- **Renumbering the planes renumbers the variables.** -/
theorem pointsOf_reindex {n : ℕ} (e : Fin n ≃ Fin r)
    (hφe : PlaneEmbedding.PairwiseDisjoint fun i => φ (e i)) :
    Pi.comap (fun _ => C) e ⋙ pointsOf k θ hθ hφe (fun i => hle (e i)) =
      pointsOf k θ hθ hφ hle := by
  refine eq_pointsOf k θ hθ hφ hle (fun X => ?_) fun {X Y} f => ?_
  · show (boundary k θ ((pointsOf k θ hθ hφe _).obj fun i => X (e i))).pts = _
    rw [pts_pointsOf_obj]
    exact e.surjective.range_comp fun i => ((φ i).framed, X i, true)
  · obtain ⟨D, hD, hDf⟩ := exists_pointsOf_map_eq_homMk k θ hθ hφe (fun i => hle (e i))
      ((Pi.comap (fun _ => C) e).map f)
    exact ⟨D, hD, hDf.trans
      (e.iSup_comp (g := fun i => (couponDiagram (f i)).toSurface.figure.map (φ i).toFun))⟩

end SkeinCat

end RibbonGraphB

end
