import Canon.Lemmas.SatakeTheory.RankOne.SmoothCrystalsLight.Forgetful.StrictComparison

/-!
# The crystal family at strict points, for cheap affine points

Strict points are affine points, and the modules of the crystals at them are the modules of the
underlying tuples pulled back.

## Main results

* `SatakeTheory.SmoothCrystalsLight.strictToAffine_family`;
* `SatakeTheory.SmoothCrystalsLight.areNaturallyEquivalentOver_strictToAffine_family`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace SatakeTheory.RankOne.SmoothCrystalsLight

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

open _root_.DerivedGeometry SatakeTheory.RankOne.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals
  SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

variable {k : Type u} [Field k] [CharZero k]

/-- Equal diagrams have equal families. -/
theorem affineFamily_congr {C : Type (u + 1)} [Category.{u} C]
    {G G' : C ⥤ Scheme.KFlatTuple (qcsSchemes k)} {b b' : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1}}
    (hG : G = G') (hb : b = b')
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    (h' : G' ⋙ Scheme.KFlatTuple.proj = b' ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) :
    affineFamily G b h = affineFamily G' b' h' := by
  subst hG hb
  rfl

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P ≤ qcsSchemes k)

omit [CharZero k] in
/-- As affine points, strict points are the strict points. -/
theorem strictToAffine_toCrystalPoint :
    strictToAffine hP ⋙ IndexedCrystalPoint.toCrystalPoint P (affineSchemes k) =
      DTuplePoint.toCrystalPoint hP :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

omit [CharZero k] in
/-- The algebras and positions of strict points. -/
theorem strictToAffine_base :
    strictToAffine hP ⋙ IndexedCrystalPoint.base P (affineSchemes k) =
      DTuplePoint.forget hP ⋙ TuplePoint.base hP :=
  rfl

variable [∀ X : P.FullSubcategory, Smooth X.obj.hom]
  [∀ X : P.FullSubcategory, IsSeparated X.obj.hom]

/-- The crystals at strict points, through the affine points. -/
theorem strictToAffine_crystal :
    strictToAffine hP ⋙ IndexedCrystalPoint.crystal P (affineSchemes k) = DTuplePoint.crystal hP :=
  (Functor.assoc (strictToAffine hP) (IndexedCrystalPoint.toCrystalPoint P (affineSchemes k))
      (CrystalPoint.crystalTuples P (qcsSchemes k))).symm.trans
    (congrArg (· ⋙ CrystalPoint.crystalTuples P (qcsSchemes k)) (strictToAffine_toCrystalPoint hP))

/-- They lie over the spectra and the positions of the affine points. -/
theorem strictToAffine_crystal_proj :
    (strictToAffine hP ⋙ IndexedCrystalPoint.crystal P (affineSchemes k)) ⋙
        Scheme.KFlatTuple.proj =
      (strictToAffine hP ⋙ IndexedCrystalPoint.base P (affineSchemes k)) ⋙
          (affineSchemes k).prod (𝟭 FinPtd.{u + 1}) :=
  (congrArg (fun G : DTuplePoint hP ⥤ Scheme.KFlatTuple (qcsSchemes k) =>
      G ⋙ Scheme.KFlatTuple.proj) (strictToAffine_crystal hP)).trans
    ((DTuplePoint.crystal_proj hP).trans
      (congrArg (fun b : DTuplePoint hP ⥤ CommAlgCat.{u} k × FinPtd.{u + 1} =>
        b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1})) (strictToAffine_base hP).symm))

/-- The crystal family at strict points. -/
theorem strictToAffine_family :
    nerveMap (strictToAffine hP) ≫ AffineCrystalPoint.family P =
      affineFamily (DTuplePoint.crystal hP) (DTuplePoint.forget hP ⋙ TuplePoint.base hP)
        (DTuplePoint.crystal_proj hP) := by
  rw [AffineCrystalPoint.family]
  exact (affineFamily_comp (strictToAffine hP) (IndexedCrystalPoint.crystal P (affineSchemes k))
      (IndexedCrystalPoint.base P (affineSchemes k)) (IndexedCrystalPoint.crystal_proj P _)
      (strictToAffine_crystal_proj hP)).trans
    (affineFamily_congr (strictToAffine_crystal hP) (strictToAffine_base hP)
      (strictToAffine_crystal_proj hP) (DTuplePoint.crystal_proj hP))

variable (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))

/-- **The crystal family at strict points has the modules of the underlying tuples.** -/
theorem areNaturallyEquivalentOver_strictToAffine_family :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (strictToAffine hP) ≫ AffineCrystalPoint.family P)
      (nerveMap (DTuplePoint.forget hP) ≫ TuplePoint.family hP c) := by
  rw [strictToAffine_family]
  exact DTuplePoint.areNaturallyEquivalentOver_family hP c

end SatakeTheory.RankOne.SmoothCrystalsLight

end
