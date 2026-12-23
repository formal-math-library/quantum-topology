import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.InverseImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RepresentedSections

/-!
# Sheaves of maps on a smaller site

Let `v` be a functor of sites, and let `E X` be exact functors that depend on an object `X` of the
second site. Let objects `P X` represent the sections over the objects of the first site, and let
an exact functor `G` take them to the objects `E (v X) M`. Then the restriction to the first site of
the sheaf of the maps from the objects `E X M` to a complex is given by the right adjoint of `G`.

## Main results

* `WebsterWilliamson.nonempty_sheafify_adjoint_iso`: the presheaves on the first site.
* `WebsterWilliamson.nonempty_restriction_mapsSheaf_iso`: the restriction of the sheaf of maps.
-/

open CategoryTheory DerivedCategory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {A : Type*} [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  [EnoughInjectives A] [LocallySmall.{0} (Plus A)] {T : A ⥤ Sheaf J (ModuleCat.{0} R)}
  [T.Additive] [T.Linear R] [PreservesFiniteLimits T] [PreservesFiniteColimits T] {P : C ⥤ A}
  {e : ∀ X, (T.obj (P.obj X)).obj.obj (op X)} {B : Type*} [Category* B] [Abelian B] [Linear R B]
  [HasDerivedCategory B] [LocallySmall.{0} (Plus B)] {G : A ⥤ B} [G.Additive]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] {H : Plus B ⥤ Plus A} [H.Additive]
  [H.Linear R]

/-- Let objects `P X` represent the sections of the values of an exact functor `T`. The sheaf of the
maps from their images `Q X` under an exact functor `G` to a complex is the value of `T` on the
cohomology of the right adjoint of `G`. -/
theorem nonempty_sheafify_adjoint_iso
    (he : ∀ X I, Function.Bijective fun f : P.obj X ⟶ I ↦ (T.map f).hom.app (op X) (e X))
    (hP : ∀ {X Y : C} (a : X ⟶ Y), (T.obj (P.obj Y)).obj.map a.op (e Y) =
      (T.map (P.map a)).hom.app (op X) (e X)) {Q : C ⥤ B} (i : P ⋙ G ≅ Q)
    (adj : G.mapDerivedPlus ⊣ H) (L : Plus B) :
    Nonempty ((presheafToSheaf J _).obj ((Q ⋙ Plus.singleFunctor _ 0).op ⋙ (mapsTo R).obj L) ≅
      T.obj ((Plus.homologyFunctor _ 0).obj (H.obj L))) := by
  obtain ⟨t⟩ := nonempty_sheafify_mapsTo_iso he hP
  let s : Q ⋙ Plus.singleFunctor _ 0 ≅ (P ⋙ Plus.singleFunctor _ 0) ⋙ G.mapDerivedPlus :=
    (Functor.isoWhiskerLeft P (singlePlusIso G) ≪≫
      Functor.isoWhiskerRight i (Plus.singleFunctor _ 0)).symm
  let m : G.mapDerivedPlus.op ⋙ (mapsTo R).obj L ≅ (mapsTo R).obj (H.obj L) :=
    mapsToIso (linearHomEquiv adj R · L) fun f x ↦ adj.homEquiv_naturality_left f x
  exact ⟨(presheafToSheaf J _).mapIso (Functor.isoWhiskerRight (NatIso.op s).symm _ ≪≫
    Functor.isoWhiskerLeft (P ⋙ Plus.singleFunctor _ 0).op m) ≪≫ t.app (H.obj L)⟩

variable {D : Type 1} [Category.{0} D] [EssentiallySmall.{0} D] {K : GrothendieckTopology D}
  {v : C ⥤ D} [v.IsContinuous J K] [v.IsCocontinuous J K] {E : D ⥤ B ⥤ B} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]

/-- Let an exact functor `G` take the objects `P X`, which represent the sections of the values of
an exact functor `T`, to the objects `E (v X) M`. Then the restriction along `v` of the sheaf of the
maps from the objects `E X M` is the value of `T` on the cohomology of the right adjoint of `G`. -/
theorem nonempty_restriction_mapsSheaf_iso
    (he : ∀ X I, Function.Bijective fun f : P.obj X ⟶ I ↦ (T.map f).hom.app (op X) (e X))
    (hP : ∀ {X Y : C} (a : X ⟶ Y), (T.obj (P.obj Y)).obj.map a.op (e Y) =
      (T.map (P.map a)).hom.app (op X) (e X)) {M : B} (i : P ⋙ G ≅ v ⋙ E.flip.obj M)
    (adj : G.mapDerivedPlus ⊣ H) (L : Plus B) :
    Nonempty ((v.sheafPushforwardContinuous _ J K).obj
        (((mapsSheaf K R (derivedFamily E)).obj L).obj (op ((Plus.singleFunctor _ 0).obj M))) ≅
      T.obj ((Plus.homologyFunctor _ 0).obj (H.obj L))) := by
  obtain ⟨t⟩ := nonempty_sheafify_adjoint_iso he hP i adj L
  exact ⟨(v.sheafPushforwardContinuous _ J K).mapIso ((mapsSheafSingleIso E M K).app L) ≪≫
    ((sheafifyInverseImageIso R v J K).app _).symm ≪≫ t⟩

/-- The sheaves `Ext^j` are sheaves of maps. -/
theorem extSheaf_obj_obj [HasDerivedCategory.{1} (Sheaf K (ModuleCat.{0} R))]
    [LocallySmall.{0} (Plus (Sheaf K (ModuleCat.{0} R)))] (j : ℤ)
    (M L : Plus (Sheaf K (ModuleCat.{0} R))) : ((extSheaf K R j).obj (op M)).obj L =
      ((mapsSheaf K R (derivedFamily (extendedRestriction K R))).obj (L⟦j⟧)).obj (op M) := by
  rw [extSheaf, show sheafMaps K R = mapsSheaf K R (derivedFamily (extendedRestriction K R)) from
    rfl, Functor.flip_obj_obj, Functor.comp_obj]

end WebsterWilliamson
