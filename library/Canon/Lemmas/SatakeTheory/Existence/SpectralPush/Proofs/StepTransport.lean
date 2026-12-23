import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.AdjointableTransfer
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.ComponentArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.TransportedFinal
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula

/-!
# Transport of final arrows of sheaves

Let a space of points over the operations lie over another.  A final arrow from a pulled back sheaf
over a tuple of colours is transported along an operator to one colour if the points over this
operator are those over its output, pullback is fully faithful there, and all inputs but one have
the same points in both spaces.

## Main definitions and results

* `SatakeTheory.LiftedMaps`: maps to the inputs and the output that lie over given ones.
* `SatakeTheory.transportsFinal_of_liftedMaps`
-/

universe u

open CategoryTheory Functor SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.LocalHecke (colourIdentity)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {V V' : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  {ω' : V' ⟶ nerve FactorisationOperation.{u + 1}} {a' : V' ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (hV' : leftFibrations (lift ω' a')) {g : V' ⟶ V}
  (hω : g ≫ ω = ω') (ha : g ≫ a = a') {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin Z.index.card}

/-- Maps from the points over an output to those at the inputs and the output that lie over given
maps for another space. -/
structure LiftedMaps (M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c) where
  /-- The map to the points at an input. -/
  toInput : ∀ i, outputPrestack hV' f c ⟶ colourPrestack hV' Y (M.input i)
  isOperationMap_toInput : ∀ i,
    IsOperationMap hV' (toInputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) (f := f)
      ((M.mem_range (M.input i)).2 ⟨i, rfl⟩)) (toInput i)
  toInput_comp : ∀ i, toInput i ≫ operationPrestackMap hω ha hV hV' (colourIdentity Y (M.input i)) =
    operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩ ≫ M.toInput i
  /-- The map to the points at the output. -/
  toOutput : outputPrestack hV' f c ⟶ colourPrestack hV' Z c
  isOperationMap_toOutput :
    IsOperationMap hV' (toOutputPosition (π := FactorisationOperad.toFinPtd.{u + 1}) f c) toOutput
  toOutput_comp : toOutput ≫ operationPrestackMap hω ha hV hV' (colourIdentity Z c) =
    operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩ ≫ M.toOutput

variable {hV hV' hω ha} {M : OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV f c}

/-- These are maps to the inputs and the output. -/
def LiftedMaps.outputMaps (N : LiftedMaps hV hV' hω ha M) :
    OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV' f c :=
  ⟨M.card, M.input, M.strictMono, M.mem_range, N.toInput, N.isOperationMap_toInput, N.toOutput,
    N.isOperationMap_toOutput⟩

variable [InnerFibration (sheafFamily.proj ω a)] [InnerFibration (sheafFamily.proj ω' a')]

/-- Pullback of sheaves in a model of the fibres. -/
theorem tuplePullbackHo_comp_fibreHo (Y : FactorisationOperad.{u + 1}) :
    fibreHo (sheafFamily.proj ω a) Y ⋙
        mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback g hω ha)) =
      tuplePullbackHo hω ha Y ⋙ fibreHo (sheafFamily.proj ω' a') Y :=
  (mapHomotopyCategory_comp _ _).symm.trans ((congrArg (fun F => mapHomotopyCategory
    ((truncation 2).map F)) (Straightening.fibreMap_ι _ _ _).symm).trans
      (mapHomotopyCategory_comp _ _))

section

variable {A B A' B' C D : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Category* C] [Category* D] {Φ : A ⥤ B} {E : A ⥤ A'} {E' : B ⥤ B'} {Ψ : A' ⥤ B'}

/-- Components of equalities with functors to a model of the fibre lie over the identity. -/
private theorem isHomLift_eqToIso_fibre {P : B ⥤ C} {c : C} {ι : A' ⥤ B} (hι : P.IsFibreModel c ι)
    {F : A ⥤ B} {G : A ⥤ A'} (h : F = G ⋙ ι) (x : A) :
    P.IsHomLift (𝟙 c) ((eqToIso h).hom.app x) := by
  subst h
  simpa using hι.isHomLift (𝟙 (G.obj x))

/-- Arrows out of values are colocal when they are so after another description of their source. -/
theorem isColocal_of_component (α : Φ ⋙ E' ≅ E ⋙ Ψ) {P : C ⥤ D} {T : B' ⥤ D} {x : A} {y : B}
    {e : Φ.obj x ⟶ y} (h : IsColocal P (T.map (α.inv.app x ≫ E'.map e))) :
    IsColocal P (T.map (E'.map e)) :=
  h.of_iso (T.mapIso (α.app x)) (Iso.refl _) (by
    rw [Functor.mapIso_hom, ← T.map_comp, Iso.app_hom, Iso.hom_inv_id_app_assoc]
    exact (Category.comp_id _).symm)

/-- Universal arrows for an equivalence are isomorphisms after another description of their source,
which is a value of any functor that continues the equivalence. -/
theorem isIso_and_essImage_of_component [Ψ.IsEquivalence] (α : Φ ⋙ E' ≅ E ⋙ Ψ) {P : C ⥤ D}
    {S : A' ⥤ C} {T : B' ⥤ D} (σ : S ⋙ P = Ψ ⋙ T) {x : A} {y : B} {e : Φ.obj x ⟶ y}
    (h : ∀ b, Function.Bijective fun ψ : b ⟶ E.obj x => Ψ.map ψ ≫ α.inv.app x ≫ E'.map e) :
    IsIso (T.map (E'.map e)) ∧ P.essImage (T.obj (E'.obj (Φ.obj x))) := by
  have := (isIso_comp_left_iff (α.inv.app x) _).1 (isColocal_of_universal h).isIso
  exact ⟨inferInstance, _, ⟨eqToIso (congr_obj σ (E.obj x)) ≪≫ T.mapIso (α.app x).symm⟩⟩

end

variable (hq' : IsCoCartesianFibration (sheafFamily.proj ω' a')) (N : LiftedMaps hV hV' hω ha M)

include hq' in
/-- **Final arrows of sheaves are transported** along an operator to one colour. -/
theorem transportsFinal_of_liftedMaps
    (hF : ∀ {x y} (γ : x ⟶ y), (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian f γ →
      (indexFunctor (sheafFamily.proj ω' a')).IsStronglyCocartesian f
        ((mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback g hω ha))).map γ))
    (hZ : ∀ c', c' = c) (hM : IsPointwiseEquivalence M.toOutput)
    (hN : IsPointwiseEquivalence N.toOutput) (hfull : (colourPullbackHo hV hV' hω ha Z c).Full)
    (hfaithful : (colourPullbackHo hV hV' hω ha Z c).Faithful)
    {G : sheafColours (outputPrestack hV' f c) ⥤ sheafColours (outputPrestack hV f c)}
    (adj : colourPullback (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩) ⊣ G)
    (hadj : ∀ A B, IsIso (adj.projectionMapRight A B))
    (hcol : ∀ i, ¬ (colourPullbackHo hV hV' hω ha Y (M.input i)).IsEquivalence →
      ∀ ⦃x y⦄ (θ : (colourPullbackHo hV hV' hω ha Y (M.input i)).obj x ⟶ y),
        (∀ b, Function.Bijective fun ψ : b ⟶ x =>
          (colourPullbackHo hV hV' hω ha Y (M.input i)).map ψ ≫ θ) →
            IsColocal (sheafPullback (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩))
              ((sheafPullback (N.toInput i)).map θ))
    (hone : ∀ i j, ¬ (colourPullbackHo hV hV' hω ha Y (M.input i)).IsEquivalence →
      ¬ (colourPullbackHo hV hV' hω ha Y (M.input j)).IsEquivalence → i = j) :
    TransportsFinal (indexFunctor (sheafFamily.proj ω a)) (indexFunctor (sheafFamily.proj ω' a'))
      (mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback g hω ha))) f := by
  have hp : mapHomotopyCategory ((truncation 2).map (sheafFamily.pullback g hω ha)) ⋙
      indexFunctor (sheafFamily.proj ω' a') = indexFunctor (sheafFamily.proj ω a) :=
    (mapHomotopyCategory_comp_indexFunctor _ _).trans
      (congrArg _ (sheafFamily.pullback_proj g hω ha))
  have : (colourSheafHo hV Z c).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_colourSheaf hV hZ)
  have : (colourSheafHo hV' Z c).IsEquivalence :=
    StableHomotopy.isEquivalence_map (isEquivalence_colourSheaf hV' hZ)
  obtain ⟨α⟩ := nonempty_tuplePullbackHo_comp hV hV' hω ha Z c
  have : (tuplePullbackHo hω ha Z ⋙ colourSheafHo hV' Z c).Full := .of_iso α.symm
  have : (tuplePullbackHo hω ha Z ⋙ colourSheafHo hV' Z c).Faithful := .of_iso α.symm
  have h₁ : (tuplePullbackHo hω ha Z).Full := .of_comp_faithful _ (colourSheafHo hV' Z c)
  have h₂ : (tuplePullbackHo hω ha Z).Faithful := .of_comp _ (colourSheafHo hV' Z c)
  refine transportsFinal_of_isColocal hp (isFibreModel_fibreHo Y) (isFibreModel_fibreHo Z)
    (isFibreModel_fibreHo Y) (isFibreModel_fibreHo Z) (Φ := tuplePullbackHo hω ha Y) h₁ h₂
    (eqToIso (tuplePullbackHo_comp_fibreHo Y)) (fun x => ?_)
    (eqToIso (tuplePullbackHo_comp_fibreHo Z)) (fun x => ?_) (T := sheafTransport hq' f)
    (chosenTransport hq' f).arrowAt (chosenTransport hq' f).isStronglyCocartesian_arrowAt
    (chosenTransport hq' f).map_comp_arrowAt hF fun x y e he => ?_
  · exact isHomLift_eqToIso_fibre (isFibreModel_fibreHo Y) _ x
  · exact isHomLift_eqToIso_fibre (isFibreModel_fibreHo Z) _ x
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : Quasicategory (fibre (sheafFamily.proj ω' a') (nerveEquiv.symm Y) : SSet.{u + 1}) :=
    (isStableCategory_fibreQCat ω' a' Y).quasicategory
  -- the sheaf at the output
  refine (isColocal_map_iff α).1 ?_
  have := hM.isEquivalence_qcohHo_map
  have hN' := hN.isEquivalence_qcohHo_map
  refine (isColocal_map_iff (Φ := sheafPullback (operationPrestackMap hω ha hV hV' _))
    (E := sheafPullback M.toOutput) (E' := sheafPullback N.toOutput)
    (eqToIso (sheafPullback_square N.toOutput_comp))).1 ?_
  let M' : ∀ c', OutputMaps (π := FactorisationOperad.toFinPtd.{u + 1}) hV' f c' := fun c' =>
    (hZ c').symm ▸ N.outputMaps
  have hM' : ∀ c', IsUniversallyLeftAdjointable (M' c').toOutput := fun c' => by
    obtain rfl := hZ c'
    exact LanglandsTheory.Hecke.isUniversallyLeftAdjointable_of_isPointwiseEquivalence hN
  obtain ⟨v, r, b, t, ht, L, hL, ⟨i⟩⟩ := exists_sheafTransport_adjunction hV' hq' M' hM' c
  have ht : IsPointwiseTensorOf (qcohProj (outputPrestack hV' f c)) (fun i : Fin M.card =>
    colourSheaf hV' Y (M.input i) ≫ underlyingPullback (N.toInput i)) v r b t := ht
  -- the sheaves at the inputs
  have : (Functor.pi' (colourSheafHo hV Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV Y
  have : (Functor.pi' (colourSheafHo hV' Y)).IsEquivalence := isEquivalence_pi'_colourSheaf hV' Y
  let β := fun i => (nonempty_tuplePullbackHo_comp hV hV' hω ha Y i).some
  have hθ := bijective_component β he
  have key : ∀ i, (hoFunctor.map (colourSheaf hV' Y (M.input i) ≫
      underlyingPullback (N.toInput i))).toFunctor =
        colourSheafHo hV' Y (M.input i) ⋙ sheafPullback (N.toInput i) := fun i =>
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  have hP : ∀ i, (colourPullbackHo hV hV' hω ha Y (M.input i)).IsEquivalence →
      IsPulledIso (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩)
        ((hoFunctor.map (colourSheaf hV' Y (M.input i) ≫
          underlyingPullback (N.toInput i))).toFunctor.map e) := fun i hi => by
    rw [key i]
    exact isIso_and_essImage_of_component (β (M.input i))
      (sheafPullback_square (N.toInput_comp i)).symm (hθ (M.input i))
  -- the tensor product
  have hb : IsColocal (sheafPullback (operationPrestackMap hω ha hV hV' ⟨Y, Z, f, c⟩))
      ((hoFunctor.map b).toFunctor.map e) := by
    refine isColocal_tensor ht adj hadj e (fun i => ?_) fun i j hi hj => ?_
    · by_cases hi : (colourPullbackHo hV hV' hω ha Y (M.input i)).IsEquivalence
      · exact @isColocal_of_isIso _ _ _ _ _ _ _ _ (hP i hi).1
      · have h := isColocal_of_component (β (M.input i)) (hcol i hi _ (hθ (M.input i)))
        exact (congrArg (fun F => IsColocal _ (F.map e)) (key i)).mpr h
    · exact hone i j (fun h => hi (hP i h)) fun h => hj (hP j h)
  have hL : L ⊣ sheafPullback N.toOutput := hL
  have hL' := @Adjunction.isEquivalence_left_of_isEquivalence_right _ _ _ _ _ _ hL hN'
  have := @Adjunction.unit_isIso_of_L_fully_faithful _ _ _ _ _ _ hL hL'.full hL'.faithful
  let ν : (sheafTransport hq' f ⋙ colourSheafHo hV' Z c) ⋙ sheafPullback N.toOutput ≅
      (hoFunctor.map b).toFunctor :=
    isoWhiskerRight i _ ≪≫ associator _ _ _ ≪≫ isoWhiskerLeft _ (asIso hL.unit).symm ≪≫
      rightUnitor _
  exact hb.of_iso (ν.app _) (ν.app y) (ν.hom.naturality e).symm

end SatakeTheory

end
