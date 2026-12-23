import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalDModule
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.CrystalTensor

/-!
# The crystal of an external product of D-modules

In a family that compares complexes of D-modules with crystals, the crystal of an external product
is the tensor product of the inverse images of the crystals of the factors, naturally on derived
categories.

## Main results

* `SatakeTheory.nonempty_iso_tensor_of_localization`: a functor of pairs on localised categories that
  comes from inverse images and tensor products.
* `SatakeTheory.nonempty_derivedExternalDModule_iso`: external products of complexes.
-/

universe w w' w'' u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack InfinityCat InfinityCat.SymmetricMonoidalInfinityCategory SSet
open SSet.Truncated (mapHomotopyCategory)
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open InfinityCat.Operators (underlyingToColours)
open LanglandsSpectral (sheafTensor sheafColours toSheafColours)

noncomputable section

namespace SatakeTheory

/-- Let `B` be a functor of pairs on localised categories that comes from inverse images `tX` and
`tY` and a product `m`.  If a functor to a monoidal category takes `m` to tensor products, it takes
`B` to the tensor products of the functors that belong to `tX` and `tY`. -/
theorem nonempty_iso_tensor_of_localization {AX AY AZ KX KY KZ DX DY DZ 𝒞 : Type*} [Category* AX]
    [Category* AY] [Category* AZ] [Category* KX] [Category* KY] [Category* KZ] [Category* DX]
    [Category* DY] [Category* DZ] [Category* 𝒞] [MonoidalCategory 𝒞] (WX : MorphismProperty KX)
    (WY : MorphismProperty KY) [WX.ContainsIdentities] [WY.ContainsIdentities] {FX : KX ⥤ AX}
    {FY : KY ⥤ AY} {FZ : KZ ⥤ AZ} {QX : AX ⥤ DX} {QY : AY ⥤ DY} {QZ : AZ ⥤ DZ}
    [(FX ⋙ QX).IsLocalization WX] [(FY ⋙ QY).IsLocalization WY] {tX : KX ⥤ KZ} {tY : KY ⥤ KZ}
    {m : KZ × KZ ⥤ KZ} {P : AX × AY ⥤ AZ} {B : DX × DY ⥤ DZ} {W : DZ ⥤ 𝒞} {V : KZ ⥤ 𝒞}
    {UX : DX ⥤ 𝒞} {UY : DY ⥤ 𝒞} (p : QX.prod QY ⋙ B ≅ P ⋙ QZ)
    (q : (tX.prod tY ⋙ m) ⋙ FZ ≅ FX.prod FY ⋙ P) (v : (FZ ⋙ QZ) ⋙ W ≅ V)
    (t : m ⋙ V ≅ V.prod V ⋙ tensor 𝒞) (eX : tX ⋙ (FZ ⋙ QZ) ⋙ W ≅ (FX ⋙ QX) ⋙ UX)
    (eY : tY ⋙ (FZ ⋙ QZ) ⋙ W ≅ (FY ⋙ QY) ⋙ UY) :
    Nonempty (B ⋙ W ≅ UX.prod UY ⋙ tensor 𝒞) := by
  let L := (FX ⋙ QX).prod (FY ⋙ QY)
  let i : L ⋙ B ⋙ W ≅ L ⋙ UX.prod UY ⋙ tensor 𝒞 :=
    Functor.isoWhiskerLeft (FX.prod FY) (Functor.isoWhiskerRight p W) ≪≫
      Functor.isoWhiskerRight q.symm (QZ ⋙ W) ≪≫
      Functor.isoWhiskerLeft (tX.prod tY ⋙ m) v ≪≫ Functor.isoWhiskerLeft (tX.prod tY) t ≪≫
      Functor.isoWhiskerRight (NatIso.prod (Functor.isoWhiskerLeft tX v.symm ≪≫ eX)
        (Functor.isoWhiskerLeft tY v.symm ≪≫ eY)) (tensor 𝒞)
  have : Localization.Lifting L (WX.prod WY) (L ⋙ B ⋙ W) (B ⋙ W) := ⟨Iso.refl _⟩
  have : Localization.Lifting L (WX.prod WY) (L ⋙ UX.prod UY ⋙ tensor 𝒞)
    (UX.prod UY ⋙ tensor 𝒞) := ⟨Iso.refl _⟩
  exact ⟨Localization.liftNatIso L (WX.prod WY) _ _ (B ⋙ W) (UX.prod UY ⋙ tensor 𝒞) i⟩

variable {k : Type u} [Field k] [CharZero k] {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
  {G : P.FullSubcategory ⥤ Prestack k}
  {Φ : (familyPairs (DModuleTuple.proj (P := P)) G : SSet.{u + 1}) ⟶ moduleFamily k}
  {Λ : ∀ X, (dModuleOver X).toSSet ⟶ QCohTensor (G.obj X)}

/-- **The crystal of an external product of complexes of D-modules is the tensor product of the
inverse images of the crystals**, naturally in both complexes. -/
theorem nonempty_derivedExternalDModule_iso (hP : ∀ X, P X → Smooth X.hom)
    (h : IsFamilyOver DModuleTuple.proj G Φ Λ) {X Y : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Y.hom] (hZ : P (X ⨯ Y)) [HasDerivedCategory.{w} (DModule X)]
    [HasDerivedCategory.{w'} (DModule Y)] [HasDerivedCategory.{w''} (DModule (X ⨯ Y))]
    [(fromKFlat X ⋙ DerivedCategory.Q).IsLocalization ((qcQuasiIso X).inverseImage (fromKFlat X))]
    [(fromKFlat Y ⋙ DerivedCategory.Q).IsLocalization ((qcQuasiIso Y).inverseImage (fromKFlat Y))]
    {s : nerve (isKFlatDModuleComplex (X ⨯ Y)).FullSubcategory ⟶
      (dModuleOver ⟨X ⨯ Y, hZ⟩).toSSet}
    (hs : s ≫ (operatorFibre DModuleTuple.proj ⟨X ⨯ Y, hZ⟩).ι =
      nerveMap (DModuleTuple.single ⟨X ⨯ Y, hZ⟩))
    {l : nerve (isKFlatDModuleComplex (X ⨯ Y)).FullSubcategory ⟶ QCoh (G.obj ⟨X ⨯ Y, hZ⟩)}
    (hl : l ≫ (QCoh (G.obj ⟨X ⨯ Y, hZ⟩)).ι = s ≫ Λ ⟨X ⨯ Y, hZ⟩)
    {E : DerivedCategory (DModule (X ⨯ Y)) ⥤
      hoFunctor.obj (QCoh (G.obj ⟨X ⨯ Y, hZ⟩) : SSet.{u + 1})}
    (e : (fromKFlat (X ⨯ Y) ⋙ DerivedCategory.Q) ⋙ E ≅
      nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map l))
    {UX : DerivedCategory (DModule X) ⥤ sheafColours (G.obj ⟨X ⨯ Y, hZ⟩)}
    {UY : DerivedCategory (DModule Y) ⥤ sheafColours (G.obj ⟨X ⨯ Y, hZ⟩)}
    (eX : transferKFlat (prod.fst : X ⨯ Y ⟶ X) ⋙ (fromKFlat (X ⨯ Y) ⋙ DerivedCategory.Q) ⋙ E ⋙
      toSheafColours (G.obj ⟨X ⨯ Y, hZ⟩) ≅ (fromKFlat X ⋙ DerivedCategory.Q) ⋙ UX)
    (eY : transferKFlat (prod.snd : X ⨯ Y ⟶ Y) ⋙ (fromKFlat (X ⨯ Y) ⋙ DerivedCategory.Q) ⋙ E ⋙
      toSheafColours (G.obj ⟨X ⨯ Y, hZ⟩) ≅ (fromKFlat Y ⋙ DerivedCategory.Q) ⋙ UY) :
    Nonempty (derivedExternalDModule X Y ⋙ E ⋙ toSheafColours (G.obj ⟨X ⨯ Y, hZ⟩) ≅
      UX.prod UY ⋙ tensor _) := by
  have : Smooth (X ⨯ Y).hom := hP _ hZ
  obtain ⟨m, hm, ⟨t⟩⟩ := exists_kFlatTensor_iso (X := ⟨X ⨯ Y, hZ⟩) hP h hs hl
  obtain ⟨q⟩ := nonempty_externalDModuleFunctor_iso X Y hm
  exact nonempty_iso_tensor_of_localization ((qcQuasiIso X).inverseImage (fromKFlat X))
    ((qcQuasiIso Y).inverseImage (fromKFlat Y)) (derivedExternalDModuleFactors X Y) q
    (Functor.isoWhiskerRight e (toSheafColours (G.obj ⟨X ⨯ Y, hZ⟩))) t eX eY

end SatakeTheory

end
