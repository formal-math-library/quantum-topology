import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassicalEmbed.QuasiCoherent.AffineCartesian
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Descent.SupportedPullback
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.GlobalTransport.Cocartesian

/-!
# The crystal of a supported tuple is Cartesian along restriction to an open

A tuple of D-modules whose complexes are supported in an affine open `W` has a crystal whose
values do not change by restriction of a point to the inverse image of `W`: along such a map of
affine points the family of modules has a Cartesian edge, so a crystal extended from `W` has
Cartesian values along the universal maps to the points in `W`.

## Main results

* `DerivedGeometry.SmoothCrystals.CrystalPoint.isCartesianEdge_affineFamily_crystalTuples`.
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry
  InfinityCat SSet

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.CrystalPoint

open SatakeTheory.RankOne _root_.DerivedGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  [∀ X : P.FullSubcategory, Smooth X.obj.hom] [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]
  {C : Type (u + 1)} [Category.{u} C] (H : C ⥤ CrystalPoint P (qcsSchemes k))
  (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
  (h : (H ⋙ crystalTuples P (qcsSchemes k)) ⋙ Scheme.KFlatTuple.proj =
    b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))

/-- **Crystals supported in an affine open are Cartesian along restriction to it.** -/
theorem isCartesianEdge_affineFamily_crystalTuples {c d : C} (f : c ⟶ d)
    (hF : (Scheme.KFlatTuple.proj.{u} (P := P)).IsStronglyCocartesian
      ((Scheme.KFlatTuple.proj.{u} (P := P)).map (DModuleTuple.forget.map (H.map f).tuple))
      (DModuleTuple.forget.map (H.map f).tuple))
    {ha : (H.obj c).tuple.arity = (H.obj d).tuple.arity}
    (hi : (H.map f).tuple.1.index = fun a => some (Fin.cast ha a))
    [IsOpenImmersion (H.map f).source.left]
    {W : (H.obj c).tuple.base.obj.left.Opens} (hW : IsAffineOpen W)
    (hK : ∀ a n, IsAffineOpen.IsSupported W
      (((forgetActionComplex (H.obj c).tuple.base.obj).obj ((H.obj c).tuple.complex a).obj).X n))
    (hr : (H.map f).source.left.opensRange = (H.obj c).point.left ⁻¹ᵁ W) :
    SSet.IsCartesianEdge (moduleFamilyProj k)
      ((affineFamily (H ⋙ crystalTuples P (qcsSchemes k)) b h).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) := by
  let p := Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)
  let G := H ⋙ crystalTuples P (qcsSchemes k)
  have hb : (G.map f).base = (H.map f).source := crystalMap_base (H.map f)
  have : (H.obj c).tuple.base.obj.left.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (H.obj c).tuple.base.obj.hom]; infer_instance⟩
  have : IsOpenImmersion (G.map f).base.left := by
    rw [hb]
    infer_instance
  have : p.IsStronglyCocartesian (p.map (G.map f)) (G.map f) :=
    isStronglyCocartesian_crystalTuples_map (H.map f) hF
  refine isCartesianEdge_affineFamily_of_isOpenImmersion G b h f (ha := ha)
    ((crystalMap_index (H.map f)).trans hi) fun a m => ?_
  have : ∀ n, (((forgetActionComplex (H.obj c).tuple.base.obj).obj
      ((H.obj c).tuple.complex a).obj).X n).IsQuasicoherent :=
    ((H.obj c).tuple.complex a).property.1
  have key := hW.bijective_res_pullback (H.obj c).point.left
    (((forgetActionComplex (H.obj c).tuple.base.obj).obj ((H.obj c).tuple.complex a).obj).X m)
    (hK a m) ⊤
  suffices ∀ (V : (H.obj c).source.obj.left.Opens) (hV : V = (H.obj c).point.left ⁻¹ᵁ W),
      Function.Bijective (((Scheme.Modules.pullback (H.obj c).point.left).obj
        (((forgetActionComplex (H.obj c).tuple.base.obj).obj
          ((H.obj c).tuple.complex a).obj).X m)).res (inf_le_left : ⊤ ⊓ V ≤ ⊤)) from
    this _ ((TopologicalSpace.Opens.ext
      (congrArg (fun g : (G.obj d).base.obj ⟶ (G.obj c).base.obj => Set.range g.left) hb) :
        (G.map f).base.left.opensRange = (H.map f).source.left.opensRange).trans hr)
  rintro V rfl
  exact key

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.CrystalPoint

end
