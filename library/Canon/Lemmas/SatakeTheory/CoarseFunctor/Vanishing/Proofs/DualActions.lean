import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.CompactOrbits
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.Proofs.TrivialActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.HalfTwistedIntegral

/-!
# Tensor products and duals of sheaves that act on half-twisted crystals

Sheaves on the spread of a classifying stack act on the half-twisted crystals on the product of the
stack of bundles with a power of the curve.  Tensor products act in turn, and at one of the points
the action of a dualisable sheaf is left adjoint to that of its dual.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.IsSheafAction`: the action of a sheaf.
* `SatakeTheory.CoarseFunctor.exists_act_action_iso`: sheaves act by their words.
* `SatakeTheory.CoarseFunctor.nonempty_action_comp_iso`: tensor products act in turn.
* `SatakeTheory.CoarseFunctor.nonempty_action_iso_id`: structure sheaves act trivially.
* `SatakeTheory.CoarseFunctor.nonempty_dualAdjunction`: dual sheaves act by adjoint functors.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre SegalAction
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open LabelledOperator

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m : ℕ}

variable (hS hG) in
/-- **The action of a sheaf** on the spread of a classifying stack on half-twisted crystals on the
bundles with a tuple of points. -/
def IsSheafAction (O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌)
    (a : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))) : Prop :=
  IsAction χ hχ id (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
    (crystalsToFibre hG (m + 1)) (a ≫ crystalsToFibre hG (m + 1))

include hH in
/-- The action of a sheaf on half-twisted crystals is that on the modules over the sources of a
Satake map. -/
theorem areNaturallyEquivalent_action
    {O : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    {D : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1)))}
    (hD : D ≫ forgetSource hχ S _ = crystalsToFibre hG (m + 1))
    {g : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S)
        (nerveEquiv.symm (ModuleFibre.withModule (wholeObj m) (m + 1)))}
    {a : (fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1))) :
      SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (moduleObject (m + 1)))}
    (hg : IsPair (satakeFamily_colours_proj hχ hS) (forgetColours (wholeObj m) (m + 1))
      (SSet.const O ≫ fromSpreadSheaves X BG m) (𝟙 _) g)
    (ha : Carries (satakeFamily.proj hχ S) (colourAction m id) g a)
    {b : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb : IsSheafAction hS hG O b) : AreNaturallyEquivalent (D ≫ a) (b ≫ D) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hfst := isCoCartesianEdge_fst_satakeFamily hS hG hL hA
  have hg' : IsColoured χ hχ (SSet.const O ≫ fromSpreadSheaves X BG m ≫ fibreMap S hS.choose _)
      (crystalsToFibre hG (m + 1)) ((D ≫ g) ≫ forgetSource hχ S _) := by
    refine ⟨?_, ?_⟩
    · have e := (hg.1.comp_left D).comp_right (fibreMap S hS.choose _)
      rw [Category.assoc, Category.assoc, ← forgetSource_coloursAt hS] at e
      exact (congrArg₂ AreNaturallyEquivalent (by simp only [Category.assoc]) rfl).mp e
    · exact (congrArg (Carries _ _ _) ((congrArg (· ≫ _) (Category.comp_id D)).trans hD)).mp
        ((hg.2.precomp D).map rfl hfst)
  exact (ha.precomp D).unique hQ (carries_of_forgetSource hS hG hL hA rfl
    ((congrArg (Carries _ _ _) ((congrArg (b ≫ ·) hD.symm).trans (Category.assoc _ _ _).symm)).mp
      (hb.carries hG hL hA hg')))

include hH hS in
/-- **Sheaves act on half-twisted crystals by their words**, through one equivalence. -/
theorem exists_act_action_iso :
    ∃ (hcol : (pullback.fst (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke) ≫
          pullback.snd _ S) ≫ representationFamily.proj X BG =
        plainProj (satakeFamily.proj hχ S) ≫ nerveMap PlainOperator.colours)
      (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X BG)
          (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo (moduleColours hcol))
        (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
      (P : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X BG)
          (nerveMap (relabel ⋙ PlainOperator.colours)))
            (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      (ht : ForgetsColours m (toModuleAlone
        (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
      (E : HoHalfTwistedProd L (pointsStack X (Labels.{u} m)) ⥤ _),
      P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι ∧
        E.IsEquivalence ∧ ∀ {O a}, IsSheafAction hS hG O a →
          Nonempty (StableHomotopy.map _ _ a ⋙ E ≅ E ⋙ act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
            fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hQ := isCoCartesianFibration_satakeFamily hχ hS hG hL hA
  have hR := isCoCartesianFibration_representationFamily X BG
  have hq : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _) hQ
  have hcol := plainPart_colours (satakeFamily_colours_proj hχ hS)
  have hten := isTensored_moduleColours hq hR hcol (isCoCartesianEdge_plainPart_colours hQ
    (isCoCartesianEdge_satakeFamily_colours hχ hS hG hL hA))
      (fun f ha hl => exists_value_satakeFamily hχ hS hG hL hA f ha hl hcol) m
  have ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X BG)
        (nerveMap (relabel ⋙ PlainOperator.colours)))
          (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m)),
      P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X BG m ≫ (fibre _ _).ι := by
    obtain ⟨c, hc⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
      (representationFamily.proj X BG) (nerveMap (relabel ⋙ PlainOperator.colours)))
      (s := nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))
      (v := nerveEquiv.symm (wholeObj.{u} m)) (ComposableArrows.ext₀
        (colours_moduleObject (Fin.elim0 : Fin 0 → _)))
    exact ⟨fromSpreadSheaves X BG m ≫ c.inv, by rw [Category.assoc, ← hc, c.inv_hom_id_assoc]⟩
  -- half-twisted crystals as modules over the sources
  have := isIso_fibreMap_of_card_eq_zero (hχ := hχ) (S := S) hS.choose
    (Y := moduleObject.{u + 1} (m + 1)) rfl
  obtain ⟨D, hD, hD'⟩ := exists_isEquivalence_comp_eq this
    (isEquivalence_crystalsToFibre (hχ := hχ) hG (m + 1))
  have := hD.1
  have := hD.2.1
  have : (mapHo D).IsEquivalence := isEquivalence_hoFunctor_map hD
  obtain ⟨Θ, _, hΘ⟩ := exists_act_sheaf_iso hQ hten hP ht
  refine ⟨hcol, hten, P, ht, mapHo D ⋙ Θ, hP, Functor.isEquivalence_trans (mapHo D) Θ,
    fun {O a} ha => ?_⟩
  obtain ⟨g, a', hg, ha', -⟩ := exists_action_satakeFamily hH hS hG O
  obtain ⟨i⟩ := hΘ hg ha'
  obtain ⟨l⟩ := (areNaturallyEquivalent_action hH (hS := hS) hD' hg ha' ha).nonempty_iso_hoFunctor
  let l' : mapHo a ⋙ mapHo D ≅ mapHo D ⋙ mapHo a' :=
    eqToIso (mapHo_comp a D).symm ≪≫ l.symm ≪≫ eqToIso (mapHo_comp D a')
  exact ⟨Functor.isoWhiskerRight l' Θ ≪≫ Functor.isoWhiskerLeft (mapHo D) i⟩

variable {O O' O'' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
  {a b c : (halfTwistedProd L (pointsStack X (Labels.{u} m)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} m))}

include hH

/-- **Tensor products of sheaves act in turn** on half-twisted crystals. -/
theorem nonempty_action_comp_iso (h : sheafClass O'' = sheafClass O * sheafClass O')
    (ha : IsSheafAction hS hG O a) (hb : IsSheafAction hS hG O' b)
    (hc : IsSheafAction hS hG O'' c) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) c ≅
      StableHomotopy.map _ (isStableCategory_halfTwistedProd L _) a ⋙
        StableHomotopy.map _ _ b) := by
  obtain ⟨_, hten, P, ht, E, hP, _, hE⟩ := exists_act_action_iso hH (m := m) (hS := hS) (hG := hG)
  obtain ⟨i⟩ := hE ha
  obtain ⟨j⟩ := hE hb
  obtain ⟨l⟩ := hE hc
  obtain ⟨Q⟩ := nonempty_wordProduct hP ht (h.trans (mul_comm _ _))
  exact ⟨((Functor.FullyFaithful.ofFullyFaithful E).whiskeringRight _).preimageIso
    (l ≪≫ Functor.isoWhiskerLeft E (Q.actIso hten) ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight i.symm _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ j.symm)⟩

variable (hone : ∀ {s : ℕ} (e : Fin (0 + 1) → Fin s)
  {O : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}, sheafClass O = 1 →
    ∀ N : Δ[0] ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (moduleObject s)) : SSet.{u + 1}), IsAction χ hχ e
        (SSet.const O ≫ fromSpreadSheaves X BG 0 ≫ fibreMap S hS.choose _) N N)

include hone

/-- **Structure sheaves act trivially** on half-twisted crystals, naturally, if they do so with one
label on each module. -/
theorem nonempty_action_iso_id (hO : sheafClass O = 1) (ha : IsSheafAction hS hG O a) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
      (isStableCategory_halfTwistedProd L _) a ≅ 𝟭 _) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨_, hten, P, ht, E, hP, _, hE⟩ := exists_act_action_iso hH (m := m) (hS := hS) (hG := hG)
  obtain ⟨i⟩ := hE ha
  have := isEquivalence_act_satakeFamily hH hS hG hten hP ht (fun hg =>
    carries_colourAction_of_isPair hS hG hL hA hone (sheafClass_structureSheaf _) hg)
      (O := O) (by rw [hO]; exact isUnit_one)
  let F := StableHomotopy.map (isStableCategory_halfTwistedProd L _)
    (isStableCategory_halfTwistedProd L _) a
  have : (F ⋙ E).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have : F.IsEquivalence := Functor.isEquivalence_of_comp_right F E
  obtain ⟨μ⟩ := nonempty_action_comp_iso hH (by rw [hO, one_mul]) ha ha ha
  exact ⟨F.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft F F.asEquivalence.unitIso ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight μ.symm _ ≪≫
      F.asEquivalence.unitIso.symm⟩

/-- **Dual sheaves act on half-twisted crystals by adjoint functors**, at one of the points. -/
theorem nonempty_dualAdjunction (j : Labels.{u} m) (V A : sheafColours BG) [ExactPairing V A]
    (hO : sheafClass O = pullbackClass (Tori.entryValue X BG j) (toSkeleton V))
    (hO' : sheafClass O' = pullbackClass (Tori.entryValue X BG j) (toSkeleton A))
    (ha : IsSheafAction hS hG O a) (hb : IsSheafAction hS hG O' b) :
    Nonempty (StableHomotopy.map (isStableCategory_halfTwistedProd L _)
        (isStableCategory_halfTwistedProd L _) a ⊣ StableHomotopy.map _ _ b) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨_, hten, P, ht, E, hP, _, hE⟩ := exists_act_action_iso hH (m := m) (hS := hS) (hG := hG)
  obtain ⟨i⟩ := hE ha
  obtain ⟨i'⟩ := hE hb
  have := isEquivalence_act_satakeFamily hH hS hG hten hP ht (fun hg =>
    carries_colourAction_of_isPair hS hG hL hA hone (sheafClass_structureSheaf _) hg)
      (O := structureSheaf _) (by rw [sheafClass_structureSheaf]; exact isUnit_one)
  obtain ⟨adj⟩ := nonempty_act_adjunction hten hP ht j V A hO hO'
  exact ⟨adj.restrictFullyFaithful (.ofFullyFaithful E) (.ofFullyFaithful E) i.symm i'.symm⟩

end SatakeTheory.CoarseFunctor

end
