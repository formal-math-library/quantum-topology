import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.UnitArrows
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport

/-!
# Universal arrows of joins, naturally in the colours

A sheaf on the local Hecke spaces over two colours has a crystal at each of them.  The two colours
are joined by an operation.  On the chains over the operation the product of the two crystals has an
arrow to the pullback of the crystal of the join, which is universal, and natural in the sheaf.

## Main definitions and results

* `SatakeTheory.LocalHecke.crystalAtInput`, `SatakeTheory.LocalHecke.outputPullback`: crystals at inputs
  and outputs, on the chains over an operation.
* `SatakeTheory.LocalHecke.exists_productArrow`: the universal arrow.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands MonoidalCategory
  InfinityCat LanglandsStatement SSet LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)

namespace SatakeTheory.LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))]
  {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z} {c : Fin Z.index.card}

/-- The crystal at an input of an operation, on the chains over the operation. -/
abbrev crystalAtInput {a : Fin Y.index.card}
    (h : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c) :
    StableHomotopy (isStableCategory_fibreQCat (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X) Y) ⥤ sheafColours (localFibre hL ⟨Y, Z, f, c⟩).deRham :=
  (colourCrystalHo hL hH Y a ⋙ toSheafColours _) ⋙
    colourPullback (deRhamMap (localTransport hL (toInputIdentity h)))

variable (f c) in
/-- Pullback from the chains at an output of an operation to those over the operation. -/
abbrev outputPullback : sheafColours (localFibre hL (colourIdentity Z c)).deRham ⥤
    sheafColours (localFibre hL ⟨Y, Z, f, c⟩).deRham :=
  colourPullback (deRhamMap (localTransport hL (toOutputIdentity c f)))

/-- **The universal arrow of a join of two colours is natural.** -/
theorem exists_productArrow (hq : IsCoCartesianFibration (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))
    {a b : Fin Y.index.card}
    (ha : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c)
    (hb : InfinityCat.positionMap FactorisationOperad.toFinPtd f b = some c) (hab : a < b)
    (h : ∀ i, InfinityCat.positionMap FactorisationOperad.toFinPtd f i = some c → i = a ∨ i = b) :
    ∃ η : crystalAtInput hL hH ha ⊗ crystalAtInput hL hH hb ⟶
        ((sheafTransport hq f ⋙ colourCrystalHo hL hH Z c) ⋙ toSheafColours _) ⋙
          outputPullback hL f c,
      ∀ x, (outputPullback hL f c).IsUniversalArrowTo (η.app x) := by
  obtain ⟨n, i, h', x, pr, b', t, hi, ht, L, adj, ⟨φ⟩⟩ := exists_crystalTransport hL hH hq f c
  obtain rfl : n = 2 := by
    have hr : Finset.univ.image i = {a, b} := by
      ext j
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hj => h j ((h' j).2 hj), by rintro (rfl | rfl) <;> exact (h' _).1 ‹_›⟩
    have := congrArg Finset.card hr
    rwa [Finset.card_image_of_injective _ hi.injective, Finset.card_univ, Fintype.card_fin,
      Finset.card_pair hab.ne] at this
  have h₀ : i 0 < i 1 := hi (by decide)
  obtain ⟨rfl, rfl⟩ : i 0 = a ∧ i 1 = b := by
    have h₁ := h (i 0) ((h' _).2 ⟨0, rfl⟩)
    have h₂ := h (i 1) ((h' _).2 ⟨1, rfl⟩)
    omega
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct
    (LanglandsSpectral.sheafTensor (localFibre hL ⟨Y, Z, f, c⟩).deRham)
  let P := colourCrystal hL hH Y (i 0) ≫ dmodPullback (localTransport hL (toInputIdentity ha))
  let Q := colourCrystal hL hH Y (i 1) ≫ dmodPullback (localTransport hL (toInputIdentity hb))
  obtain ⟨η, hη⟩ := exists_unitArrow hT adj P Q
  obtain ⟨_, _, _, h₂⟩ := exists_isPointwiseTensorOf_pair hT
    (areNaturallyEquivalent_refl (CartesianMonoidalCategory.lift P Q ≫ T))
  have := quasicategory_dgAlgebra k
  have := Prestack.isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k)
    (localFibre hL ⟨Y, Z, f, c⟩).deRham
  obtain ⟨e⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_fibreQCat _ _ Y)
    (hD := Prestack.isStableCategory_qcoh _) (ht.areNaturallyEquivalent h₂ fun j => match j with
      | 0 => areNaturallyEquivalent_refl _
      | 1 => areNaturallyEquivalent_refl _)
  let e₀ {a} (h : InfinityCat.positionMap FactorisationOperad.toFinPtd f a = some c) :
      crystalAtInput hL hH h ≅ (colourCrystalHo hL hH Y a ⋙ transportPullbackHo hL
        (toInputIdentity h)) ⋙ toSheafColours _ :=
    Functor.isoWhiskerLeft (colourCrystalHo hL hH Y a)
      (Operators.underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
  let e₁ : crystalAtInput hL hH ha ≅ (hoFunctor.map P).toFunctor ⋙ toSheafColours _ := e₀ ha ≪≫
    Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp _ _).symm) (toSheafColours _)
  let e₂ : crystalAtInput hL hH hb ≅ (hoFunctor.map Q).toFunctor ⋙ toSheafColours _ := e₀ hb ≪≫
    Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp _ _).symm) (toSheafColours _)
  let j := Functor.isoWhiskerRight (φ ≪≫ Functor.isoWhiskerRight e L) (toSheafColours _)
  exact Functor.IsUniversalArrowTo.exists_natTrans (e₁ ⊗ᵢ e₂) j.symm hη

end SatakeTheory.LocalHecke
