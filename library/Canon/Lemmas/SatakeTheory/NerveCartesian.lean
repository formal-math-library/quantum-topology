import Canon.Lemmas.InfinityCat.CartesianEdgeDual
import Canon.Lemmas.InfinityCat.NFinOperad
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.SSet.NerveOppositeCategory

/-!
# Cartesian edges of nerves of categories

The edge of a morphism is Cartesian for the map of nerves induced by a functor exactly when the
morphism is strongly Cartesian for that functor.

## Main results

* `SatakeTheory.isCartesianEdge_nerveMap_mk₁_iff`.
-/

universe u v

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace SatakeTheory

/-- coCartesian edges correspond under an isomorphism of maps. -/
theorem isCoCartesianEdge_iff_of_iso {X S Y T : SSet.{u}} {q : X ⟶ S} {p : Y ⟶ T} (ψ : X ≅ Y)
    (φ : S ≅ T) (w : ψ.hom ≫ p = q ≫ φ.hom) (e : X _⦋1⦌) :
    IsCoCartesianEdge p (ψ.hom.app _ e) ↔ IsCoCartesianEdge q e :=
  ⟨fun h => isCoCartesianEdge_of_iso ψ φ w (isCocartesianEdge_of_iso (.refl Y) (.refl T) rfl h),
    fun h => isCoCartesianEdge_of_iso (.refl Y) (.refl T) rfl (isCocartesianEdge_of_iso ψ φ w h)⟩

variable {E B : Type u} [Category.{v} E] [Category.{v} B]

/-- The edge of a morphism `f` of `E` is Cartesian for the map of nerves induced by a functor
`P : E ⥤ B` exactly when every `g` into the target of `f` whose image factors as `w ≫ P f` factors
uniquely as `h ≫ f` with `P h = w`. -/
theorem isCartesianEdge_nerveMap_mk₁_iff (P : E ⥤ B) {x y : E} (f : x ⟶ y) :
    SSet.IsCartesianEdge (nerveMap P) (ComposableArrows.mk₁ f) ↔
      ∀ ⦃z : E⦄ (g : z ⟶ y) (w : P.obj z ⟶ P.obj x), w ≫ P.map f = P.map g →
        ∃! h : z ⟶ x, P.map h = w ∧ h ≫ f = g := by
  have e : (nerveOppositeIso E).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op) =
      opObjEquiv.symm (ComposableArrows.mk₁ f) :=
    opObjEquiv.injective (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine (isCartesianEdge_iff_isCoCartesianEdge_op _).trans (Iff.trans (e ▸
    isCoCartesianEdge_iff_of_iso (nerveOppositeIso E) (nerveOppositeIso B) (q := nerveMap P.op)
      rfl (ComposableArrows.mk₁ f.op)) ((isCoCartesianEdge_nerveMap_mk₁_iff P.op f.op).trans
        ⟨fun H z g w h => ?_, fun H z g w h => ?_⟩))
  · obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := H (z := op z) g.op w.op (congrArg Quiver.Hom.op h)
    exact ⟨k.unop, ⟨congrArg Quiver.Hom.unop hk, congrArg Quiver.Hom.unop hk'⟩, fun l hl =>
      congrArg Quiver.Hom.unop (hu l.op ⟨congrArg Quiver.Hom.op hl.1, congrArg Quiver.Hom.op hl.2⟩)⟩
  · obtain ⟨k, ⟨hk, hk'⟩, hu⟩ := H (z := z.unop) g.unop w.unop (congrArg Quiver.Hom.unop h)
    exact ⟨k.op, ⟨congrArg Quiver.Hom.op hk, congrArg Quiver.Hom.op hk'⟩, fun l hl =>
      congrArg Quiver.Hom.op (hu l.unop ⟨congrArg Quiver.Hom.unop hl.1,
        congrArg Quiver.Hom.unop hl.2⟩)⟩

end SatakeTheory
