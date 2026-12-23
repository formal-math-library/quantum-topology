import Canon.Lemmas.MainEquivalence.Exponential.Proofs.AffineTwist
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.StratumProducts

/-!
# Products with crystals on the base

Pushforward of crystals along a smooth map of affine schemes satisfies the projection formula. So if
the direct image of a complex of modules over the operators is zero, then it stays zero when the
complex is multiplied with a crystal on the base.

## Main results

* `SatakeTheory.MainEquivalence.isZero_pushforward_tensor`: sheaves on prestacks.
* `SatakeTheory.MainEquivalence.isZero_directImage_tensor`: complexes of modules.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  InfinityCat.Operators LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.CoarseFunctor.Frame (leftFibrations_points_functorDeRham)

/-- The values of right adjoints of functors that correspond under equivalences vanish together. -/
theorem CategoryTheory.Adjunction.isZero_obj_iff_of_square {A A' B B' : Type*} [Category* A]
    [Category* A'] [Category* B] [Category* B'] {L : A ⥤ B} {R : B ⥤ A} (adj : L ⊣ R) {L' : A' ⥤ B'}
    {R' : B' ⥤ A'} (adj' : L' ⊣ R') {E : A ⥤ A'} [E.IsEquivalence] {F : B ⥤ B'} [F.IsEquivalence]
    (e : L ⋙ F ≅ E ⋙ L') (X : B) : IsZero (R.obj X) ↔ IsZero (R'.obj (F.obj X)) := by
  let i : E.asEquivalence.functor ⋙ L' ⋙ F.asEquivalence.inverse ≅ L :=
    Functor.isoWhiskerRight e.symm F.asEquivalence.inverse ≪≫
      Functor.isoWhiskerLeft L F.asEquivalence.unitIso.symm
  let j : R'.obj (F.obj X) ≅ E.obj (R.obj X) := E.asEquivalence.counitIso.symm.app _ ≪≫
    E.mapIso ((((E.asEquivalence.toAdjunction.comp (adj'.comp
      F.asEquivalence.symm.toAdjunction)).ofNatIsoLeft i).rightAdjointUniq adj).app X)
  refine ⟨fun h => IsZero.of_iso ?_ j, fun h =>
    IsZero.of_full_of_faithful_of_isZero E _ (h.of_iso j.symm)⟩
  exact IsZero.of_full_of_faithful_of_isZero E.inv _ (h.of_iso (E.asEquivalence.unitIso.symm.app _))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Direct images of sheaves that are zero stay zero after products with sheaves on the target. -/
theorem isZero_pushforward_tensor {U V : Prestack k} {φ : U ⟶ V}
    {G : sheafColours U ⥤ sheafColours V} (adj : colourPullback φ ⊣ G)
    (h : ∀ A B, IsIso (adj.projectionMapRight A B)) (N : sheafColours V) {M : sheafColours U}
    (hM : IsZero (G.obj M)) : IsZero (G.obj ((colourPullback φ).obj N ⊗ M)) :=
  have := h M N
  (Tori.isZero_tensor_sheafColours N hM).of_iso (G.mapIso (β_ _ _) ≪≫
    (asIso (adj.projectionMapRight M N)).symm ≪≫ β_ _ _)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {S A : Type u} [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing A] [Algebra k A]
  [Algebra.Smooth k A]

instance isEquivalence_moduleCrystalColour : (moduleCrystalColour k A).IsEquivalence :=
  have := isEquivalence_moduleCrystal k A
  have : (toSheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k A)))).IsEquivalence :=
    isEquivalence_underlyingToColours _
  Functor.isEquivalence_trans _ _

/-- Inverse images of complexes are pullbacks of sheaves. -/
def derivedPullbackCompColours (f : S →ₐ[k] A) : derivedPullback f ⋙ moduleCrystalColour k A ≅
    moduleCrystalColour k S ⋙ colourPullback ((deRhamSpec k).map (CommAlgCat.ofHom f).op) :=
  let φ := (deRhamSpec k).map (CommAlgCat.ofHom f).op
  let i : sheafPullback φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ colourPullback φ :=
    toSheafColoursIso φ
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedPullbackCompModuleCrystal f) (toSheafColours _) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (moduleCrystal k S) i ≪≫
        (Functor.associator _ _ _).symm

/-- **Direct images along smooth maps stay zero** after products with crystals on the base. -/
theorem isZero_directImage_tensor {f : S →ₐ[k] A} (hf : f.toRingHom.Smooth)
    {M M' : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}
    {N : sheafColours ((deRhamSpec k).obj (op (CommAlgCat.of k S)))}
    (e : (moduleCrystalColour k A).obj M' ≅ (colourPullback ((deRhamSpec k).map
      (CommAlgCat.ofHom f).op)).obj N ⊗ (moduleCrystalColour k A).obj M)
    (h : IsZero ((directImage f).obj M)) : IsZero ((directImage f).obj M') := by
  have := quasicategory_dgAlgebra k
  obtain ⟨G, adj, hG⟩ := exists_projection_of_hasCompactUnits
    (φ := (deRhamSpec k).map (CommAlgCat.ofHom f).op)
    (leftFibrations_dgPointsMap _ (leftFibrations_points_functorDeRham _))
    (Vanishing.hasCompactUnits_of_smooth _ hf)
  have key := (directImageAdjunction f).isZero_obj_iff_of_square adj (derivedPullbackCompColours f)
  exact (key M').2 ((isZero_pushforward_tensor adj hG N ((key M).1 h)).of_iso (G.mapIso e))

end SatakeTheory.MainEquivalence

end
