import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChangedLabels
import Canon.Lemmas.MainEquivalence.InducedRoots.Proofs.AloneProducts

/-!
# Representations with changed labels

If the labels of a representation without a module are changed, its sheaf at the chains by which it
acts is the inverse image of the sheaf of the representation.

## Main results

* `SatakeTheory.MainEquivalence.ColourReadings.ChangesLabels.of_comp`: inverse images of readings.
* `SatakeTheory.MainEquivalence.changesLabels_satakeReadings`
-/

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands HopfAlgebra
  InfinityCat LanglandsStatement LanglandsTheory
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {Q Q' : Type (u + 1)} [Category.{u} Q]
  [Category.{u} Q'] {q : Q ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {q' : Q' ⥤ Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q.obj a ⟶ d), ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : Q') {d : Operation HeckeActionOperad.toFinPtd.{u + 1} × CommAlgCat.{u} k}
    (f : q'.obj a ⟶ d), ∃ (b : Q') (φ : a ⟶ b), q'.IsHomLift f φ}
  {hfac' : ∀ {a b c : Q'} (φ : a ⟶ b) (g : a ⟶ c) (w : q'.obj b ⟶ q'.obj c),
    q'.map φ ≫ w = q'.map g → ∃! χ : b ⟶ c, q'.map χ = w ∧ φ ≫ χ = g}
  {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {R : ColourReadings hlift hfac P} {R' : ColourReadings hlift' hfac' P}

/-- **Images of readings** that change labels do so. -/
theorem ColourReadings.ChangesLabels.of_comp (h : R.ChangesLabels)
    (E : ∀ ρ, ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (ImagedTuples hlift' hfac' ρ)).HomotopyCategory)
    (e : ∀ ρ, R.read ρ ⋙ E ρ = R'.read ρ) : R'.ChangesLabels := by
  intro n m s T K hT hK a ha
  have h₁ := (@isIso_comp_right_iff _ _ _ _ _ _ _
    (eqToIso (R.read_joined hK (NewLabels.colour.map s))).isIso_hom).1 (h s hT hK ha)
  refine (@isIso_comp_right_iff _ _ _ _ _ _ _
    (eqToIso (R'.read_joined hK (NewLabels.colour.map s))).isIso_hom).2 ?_
  exact (NatIso.isIso_map_iff (eqToIso (e _)) _).1 (@Functor.map_isIso _ _ _ _ _ _ (E _) _ h₁)

end

section

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q Q' : Type (u + 1)} [Category.{u} Q] [Category.{u} Q']
  {q : Q ⥤ Operation π × CommAlgCat.{u} k} {q' : Q' ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {hlift' : ∀ (a : Q') {d : Operation π × CommAlgCat.{u} k} (f : q'.obj a ⟶ d),
    ∃ (b : Q') (φ : a ⟶ b), q'.IsHomLift f φ}
  {hfac' : ∀ {a b c : Q'} (φ : a ⟶ b) (g : a ⟶ c) (w : q'.obj b ⟶ q'.obj c),
    q'.map φ ≫ w = q'.map g → ∃! χ : b ⟶ c, q'.map χ = w ∧ φ ≫ χ = g}
  {𝒴 𝒴' : Type*} [Category* 𝒴] [Category* 𝒴'] {P : 𝒴 ⥤ O} {P' : 𝒴' ⥤ O}
  {R : ImagedReadings hlift hfac P} {R' : ImagedReadings hlift' hfac' P} (F : 𝒴' ⥤ 𝒴)
  (hF : ∀ {a b : 𝒴'} {S T : O} {f : S ⟶ T} {φ : a ⟶ b}, P'.IsHomLift f φ →
    P.IsHomLift f (F.map φ))

/-- Images of readings, along a functor. -/
theorem ImagedReadings.comap_read_comp {ρ : Operation π}
    (E : ((SSet.truncation 2).obj (ImagedTuples hlift hfac ρ)).HomotopyCategory ⥤
      ((SSet.truncation 2).obj (ImagedTuples hlift' hfac' ρ)).HomotopyCategory)
    (e : R.read ρ ⋙ E = R'.read ρ) : (R.comap F hF).read ρ ⋙ E = (R'.comap F hF).read ρ :=
  congrArg (Functor.BaseChange.lift (RootTuple.operator ρ) P (Functor.BaseChange.toBase _ P')
    (Functor.BaseChange.toTotal _ P' ⋙ F) (fun f => hF f.isHomLift) ⋙ ·) e

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ HeckeOperationWithAlgebra k}
  {hlift : ∀ (a : Q) {d : HeckeOperationWithAlgebra k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {F : Q ⥤ HeckeChain χ hχ} (hF : F ⋙ HeckeChain.toBase χ hχ = q)

/-- **Representations with changed labels** are read as inverse images, at all objects that a
functor carries to chains. -/
theorem changesLabels_satakeReadings (hH : IsReductive k H) (z : RepresentationsAlone hχ S) :
    ColourReadings.ChangesLabels (z.readings (satakeReadings hS hG hL hA hlift hfac hF)) := by
  have h := ColourReadings.HasProducts.changesLabels
    (hlift := exists_isHomLift_of_leftFibrations hG)
    (hfac := existsUnique_factor_of_leftFibrations hG)
    (fun o ho => isEquivalence_pullImaged _ (objectsCorrespond_of_isNodeBijective hG o ho))
    (hasProducts_satakeReadings hS hG hL hA (F := 𝟭 _) rfl hH
      (fun _ _ _ => inferInstanceAs (𝟭 _).IsEquivalence) z)
  refine h.of_comp (fun ρ => mapHo (pullValues (ClassicalPrestack.deRhamMap (imagedMap
    (hlift := hlift) (hfac := hfac) (hlift' := exists_isHomLift_of_leftFibrations hG)
      (hfac' := existsUnique_factor_of_leftFibrations hG) hF ρ)))) fun ρ => ?_
  have e := homotopyReading_imagedMap (hlift := hlift) (hfac := hfac)
    (hlift' := exists_isHomLift_of_leftFibrations hG)
    (hfac' := existsUnique_factor_of_leftFibrations hG) (isPullback_globalChains χ hχ) hF ρ hA
      (globalAutomorphicFamily χ hχ).ι rfl
  exact ImagedReadings.comap_read_comp (R := (keepsLifts_satakeValues hχ hS hG hL hA).readings
    (ownReadings hG hA)) z.alone z.isHomLift_toHecke _ (ImagedReadings.comap_read_comp
      (R := ownReadings hG hA) (satakeValues hχ S)
        (keepsLifts_satakeValues hχ hS hG hL hA).isHomLift_of_comp _ e)

end SatakeTheory.MainEquivalence

end
