import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledFunctor
import Canon.Lemmas.MainEquivalence.Commutators.ModuleActions
import Canon.Lemmas.MainEquivalence.Hecke.ChangedColourValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.DualActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.UniversalPairs

/-!
# Half-twisted crystals as modules on which colours act

Half-twisted crystals on the bundles with a tuple of points are modules with labels of the family
over the sources of a Satake map.  The action of a sheaf on the spread of a classifying stack on
these crystals is the value of its colour on the modules.

Crystals on the bundles are modules with one label at a point of the curve, by an embedding that
keeps the actions.  So the values of the colours on these modules are again crystals on the bundles.

## Main definitions and results

* `SatakeTheory.MainEquivalence.labelledModules`: crystals as modules with labels.
* `SatakeTheory.MainEquivalence.exists_colourValues_of_isSheafAction`: actions are values of colours.
* `SatakeTheory.MainEquivalence.exists_pointValues`: the same after an embedding.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The colours of a family of objects over one operator. -/
theorem exists_familyColours {O O' : Type u} [Category.{0} O] [Category.{0} O'] {Y R K : SSet.{u}}
    [Quasicategory K] {q : Y ⟶ nerve O} {r : R ⟶ nerve O'} (hr : InnerFibration r) {s : O} {s' : O'}
    {c : Y ⟶ R} {c' : (fibre q (nerveEquiv.symm s) : SSet.{u}) ⟶ fibre r (nerveEquiv.symm s')}
    (hc : c' ≫ (fibre _ _).ι = (fibre _ _).ι ≫ c)
    {g : K ⟶ (fibre q (nerveEquiv.symm s) : SSet.{u})}
    {v : K ⟶ (fibre r (nerveEquiv.symm s') : SSet.{u})} (h : AreNaturallyEquivalent (g ≫ c') v) :
    ∃ γ : mapHo (g ≫ (fibre _ _).ι) ⋙ mapHo c ≅ mapHo (v ≫ (fibre _ _).ι),
      ∀ a, (indexFunctor r).IsHomLift (𝟙 s') (γ.hom.app a) := by
  have := quasicategory_of_innerFibration r
  have := quasicategory_fibre r (nerveEquiv.symm s')
  obtain ⟨e⟩ := h.nonempty_iso_hoFunctor
  let γ := Functor.isoWhiskerRight e
    (fibreToFiber r (nerveEquiv.symm s') ⋙ Functor.Fiber.fiberInclusion)
  have e₁ : mapHo (g ≫ c') ⋙ mapHo (fibre r (nerveEquiv.symm s')).ι =
      mapHo (g ≫ (fibre _ _).ι) ⋙ mapHo c := by
    rw [← mapHo_comp, ← mapHo_comp, Category.assoc, Category.assoc, hc]
  rw [← e₁, mapHo_comp v]
  exact ⟨γ, fun _ => ((fibreToFiber r (nerveEquiv.symm s')).map (e.hom.app _)).2⟩

section Crystals

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

/-- **Half-twisted crystals** on the bundles with a tuple of points **as modules with labels**, on
homotopy categories. -/
def labelledModules (n : ℕ) : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) ⥤
    ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory :=
  mapHo (labelledCrystals hS hG n ≫ (fibre _ _).ι)

theorem isHomLift_labelledModules {n : ℕ}
    {M N : HoHalfTwistedProd L (pointsStack X (ULift.{u} (Fin n)))} (f : M ⟶ N) :
    (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift
      (𝟙 (PlainOperator.moduleObject.{u + 1} n)) ((labelledModules hS hG n).map f) := by
  unfold labelledModules
  rw [mapHo_comp]
  exact ((fibreToFiber _ _).map ((mapHo (labelledCrystals hS hG n)).map f)).2

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ)) {K : SSet.{u + 1}}
  [Quasicategory K] {m s : ℕ} {e : Fin (m + 1) → Fin s}
  {c : K ⟶ (fibre (representationFamily.proj X BG) (nerveEquiv.symm (wholeObj m)) : SSet.{u + 1})}
  {M N : K ⟶ (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1})}

include hL hA in
/-- **Actions of colours on half-twisted crystals** are values of colours on modules. -/
theorem exists_colourValues_of_isAction (h : IsAction χ hχ e (c ≫ fibreMap S hS.choose _)
    (M ≫ crystalsToFibre hG s) (N ≫ crystalsToFibre hG s)) :
    Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      ((Functor.const _).map (actAt.{u} e id)) (mapHo (c ≫ (fibre _ _).ι))
      (mapHo (M ≫ labelledCrystals hS hG s ≫ (fibre _ _).ι))
      (mapHo (N ≫ labelledCrystals hS hG s ≫ (fibre _ _).ι))) := by
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hq := (hQ.of_isPullback (IsPullback.of_hasPullback _ (nerveMap PlainOperator.toHecke))).1
  let E := plainFibreIso (satakeFamily.proj hχ S)
  let D (s : ℕ) : (halfTwistedProd L (pointsStack X (ULift.{u} (Fin s))) : SSet.{u + 1}) ⟶
    fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject.{u + 1} s)) :=
      labelledCrystals hS hG s ≫ (E (PlainOperator.moduleObject s)).hom
  have hD' (A : K ⟶ _) : (A ≫ D s) ≫ forgetSource hχ S _ = A ≫ crystalsToFibre hG s :=
    (Category.assoc _ _ _).trans (congrArg (A ≫ ·) ((Category.assoc _ _ _).trans
      (labelledCrystals_plainForget (hχ := hχ) hS hG s)))
  have hD (A : K ⟶ _) : (A ≫ D s) ≫ (E (PlainOperator.moduleObject s)).inv =
      A ≫ labelledCrystals hS hG s :=
    (Category.assoc _ _ _).trans (congrArg (A ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.hom_inv_id _)).trans (Category.comp_id _))))
  -- the colours beside the modules
  obtain ⟨g, hg, ha⟩ := exists_isPair_carries hS hG hL hA (m := m) (e := e) (c := c)
    (M := M ≫ D s) (N := N ≫ D s) (by rw [hD', hD']; exact h)
  have hf : PlainOperator.toHecke.map (actAt.{u} e id) = colourAction m e :=
    (congrArg (· ≫ colourAction m e) (relabelModule_id (wholeObj m) s)).trans (Category.id_comp _)
  obtain ⟨t, ht⟩ := ((congrArg (Carries _ _ _) (hD M)).mp (Carries.comp_plainFibreIso_inv hQ
    (f := PlainOperator.toModule ⟨wholeObj m, s⟩) hg.2)).exists_natTrans_ι hq
  obtain ⟨η, hη⟩ := ((congrArg (Carries _ _ _) (hD N)).mp (Carries.comp_plainFibreIso_inv hQ
    (f := actAt.{u} e id) (hf ▸ ha))).exists_natTrans_ι hq
  have hP {P : PlainOperator.{u + 1}} {A : K ⟶ (fibre (plainProj (satakeFamily.proj hχ S))
      (nerveEquiv.symm P) : SSet.{u + 1})} {a b} (f : a ⟶ b) :
      (indexFunctor (plainProj (satakeFamily.proj hχ S))).IsHomLift (𝟙 P)
        ((mapHo (A ≫ (fibre _ _).ι)).map f) := by
    rw [mapHo_comp]
    exact ((fibreToFiber _ _).map ((mapHo A).map f)).2
  obtain ⟨γ, hγ⟩ := exists_familyColours (isCoCartesianFibration_representationFamily X BG).1
    (q := plainProj (satakeFamily.proj hχ S)) (s := ⟨wholeObj m, s⟩)
    (c := pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S)
    (c' := (E ⟨wholeObj m, s⟩).hom ≫ coloursAt (satakeFamily_colours_proj hχ hS) _)
    (g := g ≫ (E ⟨wholeObj m, s⟩).inv) (by
      rw [Category.assoc, coloursAt_ι, plainFibreIso_hom_ι_assoc])
    ((congrArg (AreNaturallyEquivalent · _) ((Category.assoc _ _ _).trans
      (congrArg (g ≫ ·) (Iso.inv_hom_id_assoc _ _)))).mpr hg.1)
  rw [← Category.assoc M, ← Category.assoc N]
  exact ⟨⟨_, t, γ, η, hP, hP, ht, hγ, hη⟩⟩

end Crystals

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}
  {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))} (h : IsSheafAction hS hG O a)

include hH h

/-- **The action of a sheaf** on half-twisted crystals is the value of its colour on modules. -/
theorem exists_colourValues_of_isSheafAction :
    Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      ((Functor.const _).map (actAt.{u} (id : Fin (m + 1) → Fin (m + 1)) id))
      ((Functor.const _).obj ((mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O)))
      (labelledModules hS hG (m + 1))
      (StableHomotopy.map _ _ a ⋙ labelledModules hS hG (m + 1))) := by
  have hC := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} m))
  have := hC.quasicategory
  have h' := exists_colourValues_of_isAction hS hG (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (K := halfTwistedProd L _) (c := SSet.const O ≫ fromSpreadSheaves X BG m) (M := 𝟙 _) (N := a) h
  have e₁ : mapHo ((SSet.const O ≫ fromSpreadSheaves X BG m) ≫ (fibre _ _).ι :
      (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶ _) =
      (Functor.const _).obj ((mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O)) := by
    rw [Category.assoc, SSet.const_comp]
    exact mapHomotopyCategory_const _
  have e₂ : mapHo (a ≫ labelledCrystals hS hG (m + 1) ≫ (fibre _ _).ι) =
    StableHomotopy.map hC hC a ⋙ labelledModules hS hG (m + 1) := mapHo_comp _ _
  rw [e₁, e₂, Category.id_comp] at h'
  exact h'

/-- **Actions of sheaves at a point**: when an embedding `I` turns an endofunctor `W` into the
action of a sheaf, the values of its colour on the modules `I T` are the modules `I (W T)`. -/
theorem exists_pointValues {𝒞 : Type*} [Category* 𝒞]
    {I : 𝒞 ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} m))} {W : 𝒞 ⥤ 𝒞}
    (i : W ⋙ I ≅ I ⋙ StableHomotopy.map _ _ a) {A}
    (e : (mapHo (fromSpreadSheaves X BG m ≫ (fibre _ _).ι)).obj (hoObj O) ≅ A)
    (he : (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (wholeObj m)) e.hom) :
    Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
      (indexFunctor (plainProj (satakeFamily.proj hχ S)))
      (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
      ((Functor.const 𝒞).map (actAt.{u} (id : Fin (m + 1) → Fin (m + 1)) id))
      ((Functor.const 𝒞).obj A) (I ⋙ labelledModules hS hG (m + 1))
      (W ⋙ I ⋙ labelledModules hS hG (m + 1))) := by
  obtain ⟨v⟩ := exists_colourValues_of_isSheafAction hH h
  exact ⟨(v.restrict I).ofIso ((Functor.const 𝒞).mapIso e) (fun _ => he)
    (NatIso.ofComponents (fun T => (labelledModules hS hG (m + 1)).mapIso (i.symm.app T))
      fun f => by exact (Functor.whiskerRight i.inv (labelledModules hS hG (m + 1))).naturality f)
    fun T => isHomLift_labelledModules hS hG (i.inv.app T)⟩

end SatakeTheory.MainEquivalence

end
