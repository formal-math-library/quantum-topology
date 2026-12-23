import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.LabelledReadings
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.ColouredMaps
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SymmetricImages
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.UniversalCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.LanglandsFunctors

/-!
# Values of symmetric colours under Langlands functors

Let `c` be a Langlands functor with a left adjoint `e` on homotopy categories, and `T` a
half-twisted crystal.  Let a symmetric sheaf on tuples of points be the direct image of the values
of a symmetric sheaf near tuples at local systems, times `c T`.  Then it is the universal sheaf on
tuples with a map from its product with `e 𝒪` to the value of the symmetric colour on `T`.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_symmetricValue`: the value and the universal map.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral LanglandsSpectral.RankOne InfinityCat
  LanglandsTheory DerivedGeometry SSet SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (isStableCategory_qcoh QCoh)
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})} {n : ℕ}
  {hev : ∀ σ : Equiv.Perm (Labels.{u} n),
    Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ restrictToTuple X BG _ =
      restrictToTuple X BG _ ≫ spreadDiagonal X BG σ}
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X BG σ)
    fun σ τ => (spreadDiagonal_comp X BG τ σ).symm}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)} {T : HoHalfTwisted L}
  {M : MainEquivalence.TupleSheaf X (Labels.{u} n)}
  {α : (colourPullback (Prestack.prod.snd (localSystems X BG) _)).obj M.obj ⟶
    (valueTimesSheaf hev Q ((toSheafColours _).obj (hoObj (c.app _ T.as.as)))).obj}
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}

/-- The values, for given maps. -/
private theorem exists_symmetricValue_of_maps {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
    (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (hG : HopfAlgebra.IsReductive k H)
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S) (hL : IsDetLine L)
    (hLS : (localSystems X BG).IsPerfectArtinStack) (hc : SSet.PreservesSmallColimits.{u} c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
    (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (indexFunctor (spectralFamily.proj X BG))
      (mapHo (spectralFamily.keepColours X BG)) (mapHo (Φ ≫ pullback.fst _ _)))
    {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
      globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
    {J : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ fibre (plainProj (spectralFamily.proj X BG))
      (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = spectralFamily.fromSheaves X BG ≫ (fibre _ _).ι)
    (hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj (satakeFamily.proj hχ S))
    (hcolim : ∀ s, SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Φ hΦ s))
    (hF : AreNaturallyEquivalent (i ≫ InfinityCat.fibreMap Φ hΦ _) (c ≫ J))
    (hα : IsDirectImage _ α) (hM : ∀ σ : Equiv.Perm (Labels.{u} n),
      (colourPullback (Prestack.prod.snd (localSystems X BG) _)).map (M.move σ).hom ≫
        pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α = α ≫
          ((valueTimesSheaf hev Q ((toSheafColours _).obj (hoObj (c.app _ T.as.as)))).move σ).hom) :
    ∃ (E : SymmetricAction (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd _ S))
        (actedColour (representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)) Q)
        (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule ⇑σ⁻¹) ((mapHo (i ≫ (fibre _ _).ι)).obj T))
      (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n)))
      (j : (mapHo (pullback.fst _ _)).obj E.value.obj ≅
        ((satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS).module (n + 1)).obj N)
      (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
      (ε : (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj
        (e.obj (unitObject (localSystems X BG))))) M).obj ⟶ (valueSheaf hG hS E j hj).obj),
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj =>
        (colourPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj ((toSheafColours _).obj
            ((ofHalfTwisted L).obj (e.obj (unitObject (localSystems X BG))))) ◁
          (colourPullback (Tori.tuplePart (squareRootGerbe L) _)).map φ ≫ ε) ∧
      (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj
        (e.obj (unitObject (localSystems X BG))))) M).IsEquivariant
          (valueSheaf hG hS E j hj) ε := by
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hR, hL'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hI₀ := isColouring_satakeFamily hχ hS (hL' L χ hχ) hR hA
  obtain ⟨t, ht⟩ := exists_moduleSheaf hJ hΦ hF x₀ T
  have hv : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj
      ((mapHo (i ≫ (fibre _ _).ι)).obj T) = PlainOperator.moduleObject 0 :=
    Functor.congr_obj ((congrArg (· ⋙ indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo_comp i _)).trans (congrArg (mapHo i ⋙ ·) (indexFunctor_fibre _ _))) T
  obtain ⟨E⟩ := nonempty_symmetricAction (V := actedColour (representationReading X BG hm) Q) hI₀ hv
    (ρ' := fun σ : Equiv.Perm (Fin (n + 1)) => changeModule.{u} ⇑σ⁻¹) (relabelModule_id _ _)
      (fun σ τ => (relabelModule_comp ⇑σ⁻¹ ⇑τ⁻¹).symm) fun σ =>
        besideModule_permutation_comp_actAt σ⁻¹
  obtain ⟨N, j, hj⟩ := (satakeRead (hχ := hχ) hG hm hS).exists_iso (n := n + 1)
    (T := (mapHo (pullback.fst _ _)).obj E.value.obj) (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
      ((keepsLifts_plainPart (isCoCartesianFibration_satake hG hS)).isHomLift
        (IsHomLift.id E.value.obj_eq)))
  obtain ⟨M₀, i₀, hi₀, e₀, hU⟩ := exists_universalValue x₀ hG hL hLS hS hI hc adj hJ hi
    hΦ hcolim hF hC
  exact ⟨E, N, j, hj, exists_symmetricImage x₀ hG hS hI hC hα hM E ht hi
    (e.obj (unitObject (localSystems X BG))) hi₀ hj fun hj₁ _ x => hU x hj₁⟩

variable {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : HopfAlgebra.BorelTorus k H Λ}
  {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)} {η : classifyingPoints k Hd ⟶ BG.obj}

/-- **Values of symmetric colours on half-twisted crystals**, from direct images of their values on
local systems. -/
theorem exists_symmetricValue (hG : HopfAlgebra.IsReductive k H) (hSat : IsSatakeMap P Pd η S)
    (hL : IsDetLine L) (hLS : (localSystems X BG).IsPerfectArtinStack)
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c)
    (hα : IsDirectImage _ α) (hM : ∀ σ : Equiv.Perm (Labels.{u} n),
      (colourPullback (Prestack.prod.snd (localSystems X BG) _)).map (M.move σ).hom ≫
        pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α = α ≫
          ((valueTimesSheaf hev Q ((toSheafColours _).obj (hoObj (c.app _ T.as.as)))).move σ).hom) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
        (nerveEquiv.symm (PlainOperator.moduleObject 0)))
      (_ : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
        globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι)
      -- the action of the colour of `Q` on `T`
      (E : SymmetricAction (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd _ S))
        (actedColour (representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)) Q)
        (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule ⇑σ⁻¹) ((mapHo (i ≫ (fibre _ _).ι)).obj T))
      -- its value
      (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n)))
      (j : (mapHo (pullback.fst _ _)).obj E.value.obj ≅
        ((satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hSat.1).module (n + 1)).obj N)
      (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
        (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)
      (ε : (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj
        (e.obj (unitObject (localSystems X BG))))) M).obj ⟶ (valueSheaf hG hSat.1 E j hj).obj),
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj =>
        (colourPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj ((toSheafColours _).obj
            ((ofHalfTwisted L).obj (e.obj (unitObject (localSystems X BG))))) ◁
          (colourPullback (Tori.tuplePart (squareRootGerbe L) _)).map φ ≫ ε) ∧
      (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj
        (e.obj (unitObject (localSystems X BG))))) M).IsEquivariant
          (valueSheaf hG hSat.1 E j hj) ε := by
  obtain ⟨J, -, hJ⟩ := Tori.exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hJ
  obtain ⟨-, χ, hχ, i, hi, Φ, hΦ, hcc, hcolim, hcol, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hSat hLS hc' hJ
  obtain ⟨hC⟩ := nonempty_colouredFunctor (isCoCartesianFibration_satake hG hSat.1) hΦ hcc hcol
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint (X := X)
  exact ⟨χ, hχ, i, hi, exists_symmetricValue_of_maps x₀ hG hSat.1 hSat.2.1 hL hLS hc adj hC hi hJ hΦ
    hcolim hF hα hM⟩

end SatakeTheory.MainEquivalence
