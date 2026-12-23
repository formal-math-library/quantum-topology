import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordBounds
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordsWithFactor
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.TruncatedValues
import Canon.MainEquivalence.HighestPart

/-!
# Bounds for words with a fixed factor

The left adjoint of a Langlands functor takes the products of a word with any labels at a point to
half-twisted crystals whose degrees have one bound.

## Main results

* `SatakeTheory.MainEquivalence.exists_forall_le_sheavesWith`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsTheory LanglandsSpectral ClassicalLanglands FDComod
  SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {P : HopfAlgebra.Pinning k H Λ}
  {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)} {θ : X.left.Modules}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

/-- **One bound** for the products of a word and a fixed factor with any labels at a point. -/
theorem exists_forall_le_sheavesWith (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η)
    (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
    (hL : IsDetLine L) (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
    (hcoeff : IsVacuumCoefficient P θ coeff) (hc : SSet.PreservesSmallColimits.{u} c)
    (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (x : point k ⟶ schemeDeRham X) {G : _} (hR : IsRealisation η G)
    {φ : Hd →ₐc[k] AddMonoidAlgebra k ℤ} (W : ℕ → (levelRepresentations φ).FullSubcategory)
    (N : (levelRepresentations φ).FullSubcategory)
    (a : LabelWord x (levelRepresentations φ).FullSubcategory)
    (ha : compactCrystals X _ a.crystal) :
    let V := (levelRepresentations φ).ι ⋙
      corestrict (graphHom (.id k Hd) 1).toCoalgHom ⋙ hR.sheaves
    ∃ b : ℤ, ∀ n, (halfTwistedTStructure hG L).le b (e.obj ((ofSheafColours _).obj
      ((LabelWord.sheavesWith V N).obj ((LabelWord.mul (W n)).obj a)))) := by
  intro V
  let E := (levelRepresentations φ).ι ⋙ corestrict (graphHom (.id k Hd) 1).toCoalgHom
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_halfTwisted L) (isCocomplete_halfTwisted L)
  have ht := isReadOn_halfTwistedTStructure hG L
  obtain ⟨b, hb⟩ := exists_forall_le_leftAdjoint_labelWords hG hGd hη hS hc hc' adj
    (fun _ => ht.exists_isLE_of_factorsFiniteSums) (fun h p O F hF =>
      (isZero_langlands_trunc hθω hG hGd hdual hη hL hS hcoeff hc hc' h p O F).1 hF)
    (x := x) hR.isRepresentationClass_sheaves (E := E) a.labels.2 ha
  exact ⟨b, fun n => ((halfTwistedTStructure hG L).le b).prop_of_iso (e.mapIso
    ((ofSheafColours _).mapIso (β_ _ _ ≪≫ multiplyWord x V (𝟭 _) N _ _ _).symm))
      (hb (E.obj (N ⊗ (W n ⊗ a.labels.1))))⟩

end SatakeTheory.MainEquivalence

end
