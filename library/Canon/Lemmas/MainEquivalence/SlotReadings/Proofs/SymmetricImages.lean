import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeModules
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.AutomorphicPairs
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralValues
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.SpectralCrystals
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.VacuumModules

/-!
# Values of symmetric colours on half-twisted crystals

Let a functor take modules over the sources of a Satake map to sheaves on local systems, and let a
symmetric sheaf on tuples of points be the direct image of the values of a symmetric colour on a
module.  Then the value of the colour is a half-twisted crystal with a universal map from the
symmetric sheaf beside the crystal of the structure sheaf.

## Main definitions and results

* `SatakeTheory.MainEquivalence.besideTuples`: a symmetric sheaf on tuples beside a sheaf on bundles.
* `SatakeTheory.MainEquivalence.valueSheaf`: the value as a sheaf with an action.
* `SatakeTheory.MainEquivalence.exists_symmetricImage`: the universal map.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral LanglandsSpectral.RankOne InfinityCat
  LanglandsTheory DerivedGeometry SSet SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsTheory.RanTuples (Labels wholeObj)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Permutations of the labels of a colour permute the labels of its values. -/
theorem besideModule_permutation_comp_actAt {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    PlainOperator.besideModule.map
        (NewLabels.colour.map (permutation (Equiv.ulift.{u}.permCongr.symm σ))) ≫
      actAt id (Fin.elim0 : Fin 0 → Fin (n + 1)) = actAt id Fin.elim0 ≫ changeModule.{u} ⇑σ := by
  let f : ModuleFibre.withModule (wholeObj.{u} n) 0 ⟶ ModuleFibre.withModule (wholeObj n) 0 :=
    PlainOperator.besideModule.map
      (NewLabels.colour.map (permutation (Equiv.ulift.{u}.permCongr.symm σ)))
  have h : f ≫ pairAction true id (Fin.elim0 : Fin 0 → Fin (n + 1)) =
      pairAction.{u} true ⇑σ Fin.elim0 :=
    eq_pairAction (compAct_of_index f (pairAction true id Fin.elim0) (a := (0 : Fin 1))
      (b := (0 : Fin 1)) rfl) (funext fun i => i.elim0)
  have h' : pairAction.{u} true id (Fin.elim0 : Fin 0 → Fin (n + 1)) ≫ relabelModule _ ⇑σ =
      pairAction true ⇑σ Fin.elim0 :=
    (pairAction_comp_relabelModule _).trans (congrArg (pairAction true _) (funext fun i => i.elim0))
  rw [actAt_eq]
  exact h.trans h'.symm

/-- Permutations of the points keep maps of sheaves apart. -/
theorem faithful_pullSheaves {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (W : Prestack k) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((systemSpaces X W).pullSheaves σ).Faithful := by
  let ψ := tupleChange X W fun i : ULift.{u} (Fin n) => (⟨σ⁻¹ i.down⟩ : ULift.{u} (Fin n))
  have h : ψ ≫ tupleChange X W (fun i => ⟨σ i.down⟩) = 𝟙 _ :=
    (tupleChange_comp X W _ _).symm.trans ((congrArg (tupleChange X W) (funext fun i =>
      ULift.ext _ _ (σ.symm_apply_apply i.down))).trans (tupleChange_id X W))
  obtain ⟨e, -⟩ := exists_colourPullback_id h
  exact ⟨fun {A B f g} hfg => ((e.app A).cancel_iso_hom_left _ _).1 ((e.hom.naturality f).symm.trans
    ((congrArg (fun x => (colourPullback ψ).map x ≫ e.hom.app B) hfg).trans (e.hom.naturality g)))⟩

attribute [local instance] quasicategory_dgAlgebra Tori.locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}

/-- A sheaf on bundles beside a symmetric sheaf on tuples of points. -/
abbrev besideTuples (F : sheafColours (squareRootGerbe L).deRham)
    (M : MainEquivalence.TupleSheaf X (Labels.{u} n)) :
    ActedSheaf (BundleRead.relabel_mul (G := prodSpaces X (squareRootGerbe L)) (labelPerm.{u} n)) :=
  (ActedSheaf.ofBase (fun _ => Tori.bundleRelabel_bundlePart (squareRootGerbe L) _) F).tensor
    (ActedSheaf.pullback M _ (Tori.tuplePart (squareRootGerbe L) _) fun _ =>
      Tori.bundleRelabel_tuplePart (squareRootGerbe L) _)

section Values

variable (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  {V : Deck.ActedOver (indexFunctor (representationFamily.proj X BG))
    fun σ : Equiv.Perm (Fin (n + 1)) => (NewLabels.colour.map (permutation
      (Equiv.ulift.{u}.permCongr.symm σ⁻¹)) : wholeObj.{u} n ⟶ wholeObj n)}
  {v : hoFunctor.obj (plainPart (satakeFamily.proj hχ S))}
  (E : SymmetricAction (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) V
    (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule ⇑σ⁻¹) v)
  {N : HoHalfTwistedProd L (pointsStack X (Labels.{u} n))}
  (j : (mapHo (pullback.fst _ _)).obj E.value.obj ≅
    ((satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS).module (n + 1)).obj N)
  (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

/-- **The value of a symmetric colour** on a half-twisted crystal as a sheaf with an action. -/
def valueSheaf :
    ActedSheaf (BundleRead.relabel_mul (G := prodSpaces X (squareRootGerbe L)) (labelPerm.{u} n)) :=
  (satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS).actedSheaf _
    (E.value.map (keepsLifts_plainPart (isCoCartesianFibration_satake hG hS))) j hj

end Values

variable (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S) (hI : IsIdentityOnTuples S)
  {Φ : plainPart (satakeFamily.proj hχ S) ⟶ plainPart (spectralFamily.proj X BG)}
  (hC : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) (indexFunctor (spectralFamily.proj X BG))
    (mapHo (spectralFamily.keepColours X BG)) (mapHo (Φ ≫ pullback.fst _ _)))
  {hev : ∀ σ : Equiv.Perm (Labels.{u} n),
    Prestack.prod.map (𝟙 _) (tuplesDiagonal X σ) ≫ restrictToTuple X BG _ =
      restrictToTuple X BG _ ≫ spreadDiagonal X BG σ}
  {Q : ActedSheaf (s := fun σ : Equiv.Perm (Labels.{u} n) => spreadDiagonal X BG σ)
    fun σ τ => (spreadDiagonal_comp X BG τ σ).symm} {D : sheafColours (localSystems X BG)}
  {M : MainEquivalence.TupleSheaf X (Labels.{u} n)}
  {α : (colourPullback (Prestack.prod.snd (localSystems X BG) _)).obj M.obj ⟶
    (valueTimesSheaf hev Q D).obj} (hα : IsDirectImage _ α)
  (hM : ∀ σ : Equiv.Perm (Labels.{u} n),
    (colourPullback (Prestack.prod.snd (localSystems X BG) _)).map (M.move σ).hom ≫
      pullImage (Prestack.prod.map_snd (𝟙 _) (tuplesDiagonal X σ)) α =
        α ≫ ((valueTimesSheaf hev Q D).move σ).hom)
  {v : hoFunctor.obj (plainPart (satakeFamily.proj hχ S))}
  (E : SymmetricAction (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd _ S))
    (actedColour (representationReading X BG (isCoCartesianFamily_moduleFamilyProj k)) Q)
    (fun σ : Equiv.Perm (Fin (n + 1)) => changeModule.{u} ⇑σ⁻¹) v)
  {t : (mapHo (Φ ≫ pullback.fst _ _)).obj v ≅
    ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0).obj
      ((colourPullback (forgetTuple X BG _)).obj D)}
  (ht : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) t.hom)
  {i : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (plainProj (satakeFamily.proj hχ S))
    (nerveEquiv.symm (PlainOperator.moduleObject 0))}
  (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ ≫ pullback.fst _ S =
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫ (fibre _ _).ι) (F : HoHalfTwisted L)
  {M₀ : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsWithTuples X BG (ULift.{u} (Fin 0)))}
  {i₀ : (mapHo (Φ ≫ pullback.fst _ _)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj F) ≅
    ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 0).obj M₀}
  (hi₀ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) i₀.hom) {e₀ : 𝟙_ _ ⟶ M₀}
  {N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin (n + 1))))}
  {j : (mapHo (pullback.fst _ _)).obj E.value.obj ≅
    ((satakeRead hG (isCoCartesianFamily_moduleFamilyProj k) hS).module (n + 1)).obj N}
  (hj : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j.hom)

include hα hM ht hi hi₀ hI in
/-- The value on half-twisted crystals. -/
theorem exists_symmetricImage
    (hU : ∀ {P : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k)
          (localSystemsWithTuples X BG (ULift.{u} (Fin (n + 1))))}
        {j₁ : (mapHo (Φ ≫ pullback.fst _ _)).obj E.value.obj ≅
          ((spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module (n + 1)).obj P}
        (hj₁ : (indexFunctor (spectralFamily.proj X BG)).IsHomLift
          (𝟙 (HeckeActionOperad.moduleObject.{u + 1} (n + 1))) j₁.hom)
        {A : ColoursQCoh (isCoCartesianFamily_moduleFamilyProj k) (tuplesDeRham X (Labels.{u} n))}
        (x : CrystalPair (indexFunctor (plainProj (satakeFamily.proj hχ S)))
          (sheafFamily.pullback_proj (representationPoints X BG).hom rfl rfl)
          (mapHo (pullback.fst _ _ ≫ pullback.snd _ S)) A 0 ((mapHo (i ≫ (fibre _ _).ι)).obj F)),
        Function.Bijective fun f : {f : x.object ⟶ E.value.obj //
            (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
              (actingCrystal n (Fin.elim0 : Fin 0 → Fin (n + 1))) f} =>
          _ ◁ ((systemSpaces X BG).pullSheaves (Fin.elim0 : Fin 0 → Fin (n + 1))).map e₀ ≫
            (hC.crystals _).value (spectralCrystals x₀ BG) x hi₀ f.2 hj₁) :
    ∃ ε : (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj F)) M).obj ⟶
        (valueSheaf hG hS E j hj).obj,
      (∀ A, Function.Bijective fun φ : A ⟶ M.obj =>
        (colourPullback (Tori.bundlePart X (squareRootGerbe L) _)).obj
            ((toSheafColours _).obj ((ofHalfTwisted L).obj F)) ◁
          (colourPullback (Tori.tuplePart (squareRootGerbe L) _)).map φ ≫ ε) ∧
      (besideTuples ((toSheafColours _).obj ((ofHalfTwisted L).obj F)) M).IsEquivariant
        (valueSheaf hG hS E j hj) ε := by
  obtain ⟨j₁, hj₁, h⟩ := exists_symmetricValue_iso hC hev E ht
  obtain ⟨β, hβ, hβ'⟩ := exists_systemUnit hα hM (N := (spectralReading x₀ BG
    (isCoCartesianFamily_moduleFamilyProj k)).bundleRead.actedSheaf (labelPerm n)
      (E.value.map hC.keepsLifts) j₁ hj₁) (θ := Iso.refl _) h
  have hm := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨hR, hL⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hI₀ := isColouring_satakeFamily hχ hS (hL L χ hχ) hR hA
  have hv : (indexFunctor (plainProj (satakeFamily.proj hχ S))).obj
      ((mapHo (i ≫ (fibre _ _).ι)).obj F) = PlainOperator.moduleObject 0 :=
    Functor.congr_obj ((congrArg (· ⋙ indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo_comp i _)).trans (congrArg (mapHo i ⋙ ·) (indexFunctor_fibre _ _))) F
  have e : (mapHo (pullback.fst _ _)).obj ((mapHo (i ≫ (fibre _ _).ι)).obj F) =
      ((satakeRead (hχ := hχ) hG hm hS).module 0).obj ((hoHalfTwistedFst L _).obj F) :=
    Functor.congr_obj (mapHo_fst_eq_module hG hS hm hi) F
  have he : (indexFunctor (satakeFamily.proj hχ S)).IsHomLift
      (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) (eqToIso e).hom :=
    IsHomLift.eqToHom_domain_lift_id e (@IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _
      ((keepsLifts_plainPart (isCoCartesianFibration_satake hG hS)).isHomLift (IsHomLift.id hv)))
  obtain ⟨ε, hε, hε'⟩ := exists_symmetricTransfer (spectralCrystals x₀ BG) (hC.crystals _)
    (satakeCrystals hG hS hm) (satakeCrystalFunctor hG hS hI) hi₀ hj₁ he hj hI₀ hv
    (hU hj₁) (existsUnique_plainMap (isCoCartesianFibration_satake hG hS))
    (faithful_pullSheaves X BG) hβ hβ'
  let G := prodSpaces X (squareRootGerbe L)
  exact ActedSheaf.exists_fromBeside (hs := BundleRead.relabel_mul (G := G) (labelPerm n))
    (fun σ => G.relabel_tuple (labelPerm n σ)) (r := G.relabel (Fin.elim0 : Fin 0 → Fin (n + 1)))
      (fun σ => G.relabel_elim0 (labelPerm n σ))
        (Tori.bundleRelabel_bundlePart (squareRootGerbe L) _)
          (fun _ => Tori.bundleRelabel_bundlePart (squareRootGerbe L) _)
            (crystalsAtStartFst L 0 F) hε hε'

end SatakeTheory.MainEquivalence
