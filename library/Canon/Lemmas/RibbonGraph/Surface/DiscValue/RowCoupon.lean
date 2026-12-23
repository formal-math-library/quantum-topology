/-
Every object of the skein category of a convex part of the plane is a single point.
-/
import Canon.Lemmas.RibbonGraph.Surface.CouponFunctor
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PointPaths
import Canon.Lemmas.RibbonGraph.Surface.Verticals

/-!
# Every object is a point

Over a convex open subset of the plane that contains the closed unit square, a boundary gives the
same object, up to isomorphism, as the points of a row of signed colours, and the coupons
coloured by identities between the row and the single colour of its value are inverse to each
other. So every object is isomorphic to a value of the functor of points and coupons.

## Main definitions

* `RibbonGraphB.SkeinCat.couponIso`: the isomorphism of a row and the point of its value.

## Main statements

* `RibbonGraphB.SkeinCat.exists_nonempty_iso_couponFunctorAux_obj`,
  `RibbonGraphB.SkeinCat.essSurj_couponFunctorAux`: every object is a point.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u}

/-- The row of a list of signed colours, bracketed to the right. -/
def rowOfList : List (C × Bool) → FreeMonoidalCategory (C × Bool)
  | [] => FreeMonoidalCategory.unit
  | a :: l => FreeMonoidalCategory.tensor (FreeMonoidalCategory.of a) (rowOfList l)

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The entries of the row of a list are the list. -/
theorem ends_rowOfList : ∀ l : List (C × Bool), RibbonDiagramB.ends (rowOfList l) = l
  | [] => rfl
  | a :: l => by
    show [a] ++ RibbonDiagramB.ends (rowOfList l) = _
    rw [ends_rowOfList l]
    rfl

namespace SkeinCat

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C) {U : Opens (ℝ × ℝ)}

/-- The coupons coloured by the identity between a row and the single colour of its value are
inverse to each other. -/
def couponIso (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (X : FreeMonoidalCategory (C × Bool)) :
    obj k θ ((RibbonDiagramB.boundary X).toSurface.inclusion hle) ≅
      (couponFunctorAux k θ hθ hU hle).obj (RibbonDiagramB.obj X) :=
  let Y : FreeMonoidalCategory (C × Bool) := .of (RibbonDiagramB.obj X, true)
  let f : RibbonDiagramB C X Y := .coupon X Y (𝟙 (RibbonDiagramB.obj X))
  let g : RibbonDiagramB C Y X := .coupon Y X (𝟙 (RibbonDiagramB.obj X))
  have key : ∀ {P Q : FreeMonoidalCategory (C × Bool)} (p : RibbonDiagramB C P Q)
      (q : RibbonDiagramB C Q P), RibbonDiagramB.eval θ (p.comp q) = 𝟙 (RibbonDiagramB.obj P) →
      homMk k θ ((RibbonDiagramB.isDrawn p).choose.toSurface.inclusion hle) ≫
          homMk k θ ((RibbonDiagramB.isDrawn q).choose.toSurface.inclusion hle) =
        𝟙 (obj k θ ((RibbonDiagramB.boundary P).toSurface.inclusion hle)) := by
    intro P Q p q h
    obtain ⟨H, hH⟩ := RibbonDiagramB.isDrawn (p.comp q)
    obtain ⟨I, hI⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.id P : RibbonDiagramB C P P)
    have hS : (RibbonDiagramB.isDrawn p).choose.IsStack (RibbonDiagramB.isDrawn q).choose H := by
      refine ⟨?_, ?_⟩ <;>
      · rw [hH, (RibbonDiagramB.isDrawn p).choose_spec, (RibbonDiagramB.isDrawn q).choose_spec]
        rfl
    rw [homMk_comp_homMk k θ
      (SurfaceDiagram.IsStack.inclusion hle ((Diagram.isStack_toSurface_iff _ _ _).2 hS))]
    exact (homMk_toSurface_eq_of_eval_eq k θ hθ hU hle hH hI h).trans
      (homMk_eq_id k θ
        (SurfaceDiagram.IsVertical.inclusion hle ((Diagram.isVertical_toSurface_iff I).2 hI)))
  { hom := homMk k θ ((RibbonDiagramB.isDrawn f).choose.toSurface.inclusion hle)
    inv := homMk k θ ((RibbonDiagramB.isDrawn g).choose.toSurface.inclusion hle)
    hom_inv_id := key f g (Category.comp_id _)
    inv_hom_id := key g f (Category.comp_id _) }

/-- **Every object is a point.** Over a convex open subset of the plane that contains the closed
unit square every object is isomorphic to a value of the functor of points and coupons. -/
theorem exists_nonempty_iso_couponFunctorAux_obj (hθ : TensorCat.IsRibbon θ)
    (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U) (hle : openSquareOpens ≤ U)
    (hconv : Convex ℝ (U : Set (ℝ × ℝ))) (P : SkeinCat k θ U) :
    ∃ V : C, Nonempty ((couponFunctorAux k θ hθ hU hle).obj V ≅ P) := by
  obtain ⟨A, rfl⟩ := (obj_bijective k θ).2 P
  set n := Nat.card A.pts
  set col : Fin n → C × Bool := fun i => (A.enum i).1.2 with hcol
  set X := rowOfList (List.ofFn col) with hX
  have he : RibbonDiagramB.ends X = List.ofFn col := ends_rowOfList _
  have hlen : n = (RibbonDiagramB.ends X).length := by simp [he]
  set q : Fin n → ℝ × ℝ := fun i => (1 / 2, RibbonDiagramB.rowY X (Fin.cast hlen i)) with hq
  have hend : ∀ i, RibbonDiagramB.rowEnd X (Fin.cast hlen i) = col i := fun i => by
    simp only [RibbonDiagramB.rowEnd, he, List.getElem_ofFn]
    rfl
  have hB : ((RibbonDiagramB.boundary X).toSurface.inclusion hle).pts =
      range fun i => planePt (q i) ((1 : ℝ), (0 : ℝ)) (col i) := by
    show (fun a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool =>
      ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) ''
        (RibbonDiagramB.boundary X).pts = _
    ext z
    simp only [mem_image, RibbonDiagramB.mem_boundary_pts_iff, mem_range]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      refine ⟨Fin.cast hlen.symm j, ?_⟩
      simp only [planePt, ← hend]
      rfl
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨Fin.cast hlen i, rfl⟩, by simp only [planePt, ← hend]; rfl⟩
  have hA : A.pts = range fun i =>
      planePt (A.enum i).1.1.proj (A.enum i).1.1.snd (col i) := by
    ext z
    exact ⟨fun hz => ⟨A.enum.symm ⟨z, hz⟩,
        show (A.enum (A.enum.symm ⟨z, hz⟩)).1 = z by rw [A.enum.apply_symm_apply]⟩,
      by rintro ⟨i, rfl⟩; exact (A.enum i).2⟩
  obtain ⟨φ⟩ := nonempty_iso_of_convex k θ hconv (A := A)
    (B := (RibbonDiagramB.boundary X).toSurface.inclusion hle)
    (fun i j h => A.enum.injective (Subtype.ext
      (A.position_injective _ (A.enum i).2 _ (A.enum j).2 h)))
    (q := q) (fun i j h => Fin.cast_injective hlen
      ((RibbonDiagramB.strictMono_rowY X).injective (congrArg Prod.snd h :))) col hA hB
  exact ⟨_, ⟨(φ ≪≫ couponIso k θ hθ hU hle X).symm⟩⟩

/-- Over a convex open subset of the plane that contains the closed unit square the functor of
points and coupons is essentially surjective. -/
theorem essSurj_couponFunctorAux (hθ : TensorCat.IsRibbon θ) (hU : Icc (0 : ℝ × ℝ) 1 ⊆ U)
    (hle : openSquareOpens ≤ U) (hconv : Convex ℝ (U : Set (ℝ × ℝ))) :
    (couponFunctorAux k θ hθ hU hle).EssSurj :=
  ⟨fun P => exists_nonempty_iso_couponFunctorAux_obj k θ hθ hU hle hconv P⟩

end SkeinCat

end RibbonGraphB

end
