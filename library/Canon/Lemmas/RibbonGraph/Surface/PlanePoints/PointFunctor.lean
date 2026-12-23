/-
The functor of points and coupons at an embedded plane of a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.Embedding
import Canon.Lemmas.RibbonGraph.Surface.PlanePoints.JetIndependence

/-!
# Points and coupons at an embedded plane

The functor that sends a colour to its point at the centre of the unit square and a morphism to
its coupon, followed by the functor induced by an embedded plane, depends only on the framed
centre of the plane.

## Main definitions

* `RibbonGraphB.SkeinCat.pointCoupon`: the functor into the skein category of the plane.
* `RibbonGraphB.SkeinCat.pointCouponAt`: its composite with an embedded plane.

## Main statements

* `RibbonGraphB.SkeinCat.pointCouponAt_congr`: it depends only on the framed centre.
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

/-- The functor of points and coupons into the skein category of the plane. -/
def pointCoupon : C ⥤ SkeinCat k θ (⊤ : Opens (ℝ × ℝ)) :=
  couponFunctorAux k θ hθ (fun _ _ => trivial) (fun _ _ => trivial)

theorem pointCoupon_spec (d : C) :
    ∃ (X : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) (⊤ : Opens (ℝ × ℝ)) C) (a : C × Bool),
      (pointCoupon k θ hθ).obj d = obj k θ X ∧ X.pts = {(centreFramed, a)} :=
  ⟨SurfaceBoundary.single ⊤ centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) d true,
    (d, true), congrArg (obj k θ) (point_toSurface_inclusion (U := ⊤) _ trivial _ d true), rfl⟩

/-- The functor of points and coupons is linear. -/
theorem pointCoupon_map_smul_add {V W : C} (a : k) (f g : V ⟶ W) :
    (pointCoupon k θ hθ).map (a • f + g) =
      a • (pointCoupon k θ hθ).map f + (pointCoupon k θ hθ).map g :=
  functor_point_coupon_map_smul_add k θ (U := ⊤) (hc := trivial) (hv := by simp) hθ
    (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ _ f T hT => (arrow_mk_homMk_single k θ _ (E := couponDiagram f)
      (by rw [couponDiagram_figure]; exact hT)).symm) a f g

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (ℝ × ℝ) N]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N] [IsOrientedAtlas N] {W : Opens N}

/-- Points and coupons at an embedded plane inside an open set. -/
def pointCouponAt (φ : PlaneEmbedding N) (hW : φ.range ≤ W) : C ⥤ SkeinCat k θ W :=
  pointCoupon k θ hθ ⋙
    induced k θ φ.toFun (fun p _ => hW (φ.mem_range p)) φ.injective.injOn fun p _ => φ.det_pos p

/-- The value on a colour is its point at the framed centre. -/
theorem pointCouponAt_obj (φ : PlaneEmbedding N) (hW : φ.range ≤ W) (d : C) :
    (pointCouponAt k θ hθ φ hW).obj d = obj k θ (SurfaceBoundary.single W φ.framed
      (hW (φ.mem_range _)) φ.framed_snd_ne_zero d true) := by
  show (induced k θ φ.toFun _ _ _).obj ((pointCoupon k θ hθ).obj d) = _
  rw [show (pointCoupon k θ hθ).obj d = obj k θ (SurfaceBoundary.single (⊤ : Opens (ℝ × ℝ))
      centreFramed trivial (show ((1, 0) : ℝ × ℝ) ≠ 0 by simp) d true) from
    congrArg (obj k θ) (point_toSurface_inclusion (U := ⊤) _ trivial _ d true),
    induced_obj k θ φ.toFun φ.contMDiff φ.injective φ.det_pos]
  exact congrArg (obj k θ) (SurfaceBoundary.map_single _ _ _ _ _ φ.toFun W _ _ _)

/-- **Only the framed centre matters.** -/
theorem pointCouponAt_congr {φ ψ : PlaneEmbedding N} (h : φ.framed = ψ.framed)
    (hφ : φ.range ≤ W) (hψ : ψ.range ≤ W) :
    pointCouponAt k θ hθ φ hφ = pointCouponAt k θ hθ ψ hψ :=
  comp_induced_eq_of_jet k θ (pointCoupon_spec k θ hθ) φ.contMDiff ψ.contMDiff φ.injective
    ψ.injective φ.det_pos ψ.det_pos (fun p => hφ (φ.mem_range p)) (fun p => hψ (ψ.mem_range p))
    (congrArg (·.proj) h) (congrArg (fun x : TangentBundle 𝓘(ℝ, ℝ × ℝ) N => (x.snd : ℝ × ℝ)) h)

end SkeinCat

end RibbonGraphB

end
