import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.CouniversalPoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.LabelledCrystals

/-!
# Couniversal arrows from values of colours, with further labels

A colour acts on the modules of the family over the sources of a Satake map.  An arrow from a value
of the action that is couniversal stays so after the pullback to any further labels.  On
half-twisted crystals this says that colours commute with integrals over other labels.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_of_couniversalSquares`: squares that keep couniversal arrows.
* `SatakeTheory.CoarseFunctor.isCouniversalAction_satakeFamily`: couniversal arrows and labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo mapHo_comp)
open LanglandsTheory.RanTuples (Labels)
open LanglandsStatement.HeckeActionOperad (heckeMap leftLabel rightLabel)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Squares

variable {V H V' H' T D T' D' : Type*} [Category* V] [Category* H] [Category* V'] [Category* H']
  [Category* T] [Category* D] [Category* T'] [Category* D']
  {Ψ : V ⥤ H} {Ψ' : V' ⥤ H'} {J : V ⥤ V'} {K : H ⥤ H'} {P : V ⥤ T}
  {κ : T ⥤ D} {a : H ⥤ D} {P' : V' ⥤ T'} {κ' : T' ⥤ D'} {a' : H' ⥤ D'} {L : T ⥤ T'} {M : D ⥤ D'}

/-- **Squares that keep couniversal arrows** give such squares on equivalent categories, whatever
isomorphisms fill them. -/
theorem bijective_of_couniversalSquares [J.IsEquivalence] [L.IsEquivalence] [K.IsEquivalence]
    [M.Full] [M.Faithful] (sP : P ⋙ L ≅ J ⋙ P') (sκ : κ ⋙ M ≅ L ⋙ κ') (s : Ψ ⋙ K ≅ J ⋙ Ψ')
    (sa : a ⋙ M ≅ K ⋙ a')
    (h : ∀ (i : P ⋙ κ ≅ Ψ ⋙ a) {E F} {θ : Ψ.obj E ⟶ F},
      (∀ U, Function.Bijective fun φ : U ⟶ E => Ψ.map φ ≫ θ) →
        ∀ U, Function.Bijective fun φ : U ⟶ P.obj E => κ.map φ ≫ i.hom.app E ≫ a.map θ)
    (i' : P' ⋙ κ' ≅ Ψ' ⋙ a') {E F} {θ : Ψ'.obj E ⟶ F}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ E => Ψ'.map φ ≫ θ) (U) :
    Function.Bijective fun φ : U ⟶ P'.obj E => κ'.map φ ≫ i'.hom.app E ≫ a'.map θ := by
  let t : (P ⋙ κ) ⋙ M ≅ (Ψ ⋙ a) ⋙ M := Functor.isoWhiskerLeft P sκ ≪≫
    Functor.isoWhiskerRight sP κ' ≪≫ Functor.isoWhiskerLeft J i' ≪≫
    Functor.isoWhiskerRight s.symm a' ≪≫ Functor.isoWhiskerLeft Ψ sa.symm
  let i : P ⋙ κ ≅ Ψ ⋙ a := NatIso.ofComponents (fun X => M.preimageIso (t.app X)) fun f =>
    M.map_injective (by simpa using t.hom.naturality f)
  let e := J.objObjPreimageIso E
  let f := K.objObjPreimageIso F
  let θ₀ : Ψ.obj (J.objPreimage E) ⟶ K.objPreimage F :=
    K.preimage (s.hom.app _ ≫ Ψ'.map e.hom ≫ θ ≫ f.inv)
  have hθ₀ := (bijective_iff_of_square s θ₀).2 fun U => by
    refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      ((f.symm.homToEquiv (Z := Ψ'.obj U)).bijective.comp
        ((hθ U).comp (e.homToEquiv (Z := U)).bijective))
    simp [θ₀]
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
    ((((sa.app _) ≪≫ a'.mapIso f).homToEquiv (Z := κ'.obj U)).bijective.comp
      (((bijective_iff_of_square sκ _).1 (h i hθ₀) U).comp
        ((sP.app _ ≪≫ P'.mapIso e).symm.homToEquiv (Z := U)).bijective))
  have h₃ : M.map (a.map θ₀) ≫ sa.hom.app _ = sa.hom.app _ ≫ a'.map (K.map θ₀) :=
    sa.hom.naturality θ₀
  have h₄ : i'.hom.app _ ≫ a'.map (Ψ'.map e.hom) = κ'.map (P'.map e.hom) ≫ i'.hom.app E :=
    (i'.hom.naturality e.hom).symm
  have h₅ : K.map θ₀ = s.hom.app _ ≫ Ψ'.map e.hom ≫ θ ≫ f.inv := K.map_preimage _
  have h₆ : a'.map (s.inv.app (J.objPreimage E)) ≫ a'.map (K.map θ₀) ≫ a'.map f.hom =
      a'.map (Ψ'.map e.hom) ≫ a'.map θ := by
    simp only [← a'.map_comp, h₅]
    simp
  have h₇ : κ'.map (P'.map e.inv) ≫ κ'.map (P'.map e.hom) ≫ i'.hom.app E ≫ a'.map θ =
      i'.hom.app E ≫ a'.map θ := by
    rw [← κ'.map_comp_assoc, ← P'.map_comp, e.inv_hom_id, P'.map_id, κ'.map_id, Category.id_comp]
  simp [i, t, reassoc_of% h₃, h₆, reassoc_of% h₄, h₇]

end Squares

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {η : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η))

include hS hG hH hI hU

/-- **Couniversal arrows from the values of a colour** stay couniversal after further labels are
added. -/
theorem isCouniversalAction_satakeFamily {Q : NewLabels.{u + 1} 0}
    {C : (fibre (representationFamily.proj X BG) (nerveEquiv.symm (NewLabels.colour.obj Q)) :
      SSet.{u + 1}) _⦋0⦌}
    {b : modulesOver (plainProj (satakeFamily.proj hχ S)) 0 ⟶
      modulesOver (plainProj _) (Q.card + 1)}
    (hb : IsColourAction (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
      C (heckeMap Q.card) b) {F G} {ε : (mapHo b).obj F ⟶ G}
    (hε : ∀ M, Function.Bijective fun g : M ⟶ F => (mapHo b).map g ≫ ε) :
    IsCouniversalAction (plainProj (satakeFamily.proj hχ S)) (pullback.fst _ _ ≫ pullback.snd _ S)
      C ε := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  have := hA.1
  have := hR.1
  intro J p a ψ hp hψ ha α W
  -- the crystals on bundles with tuples of points
  let E := labelledCrystals (hχ := hχ) hS hG
  have hE := isEquivalence_labelledCrystals (hχ := hχ) hS hG
  have h n := (hE n).1
  have h' n := (hE n).2.1
  have hq m : Quasicategory (fibre (globalAutomorphicFamily.proj χ hχ)
    (ModuleFibre.moduleTuple m) : SSet.{u + 1}) := quasicategory_fibre _ _
  let D := halfTwistedFst L (pointsStack X (ULift.{u} (Fin 0))) ≫ E 0
  have hD : IsEquivalence D := (isEquivalence_halfTwistedFst hG).comp (hE 0)
  have := hD.1
  have hP : AreNaturallyEquivalent (halfTwistedFst L _ ≫ E (J.card + 1)) (D ≫ p) :=
    areNaturallyEquivalent_halfTwistedFst hS hG hL hA hp
  have hψ' := areNaturallyEquivalent_labelPullback hS hG hL hA
    (φ := rightLabel J.card Q.card) rfl hψ
  have eqv {K C D : SSet.{u + 1}} {E : C ⟶ D} (hE : IsEquivalence E) (f : K ⟶ D) :
      ∃ g : K ⟶ C, AreNaturallyEquivalent (g ≫ E) f := by
    obtain ⟨_, _, G, -, h⟩ := hE
    exact ⟨f ≫ G, (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _).symm
      (Category.comp_id f)).mp (h.comp_left f)⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : (QCoh (spreadPrestack X BG (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌,
      ∀ K : SSet.{u + 1}, AreNaturallyEquivalent (X := K) (SSet.const C)
        (SSet.const C₀ ≫ fromSpreadSheaves X BG Q.card) := by
    obtain ⟨_, _, G, -, h⟩ := isEquivalence_fromSpreadSheaves X BG Q.card
    refine ⟨G.app _ C, fun K => ?_⟩
    exact (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fromSpreadSheaves X BG Q.card) (const_comp C G)))).mp
        (h.comp_left (SSet.const (X := K) C)).symm
  obtain ⟨a', ha'⟩ := eqv (hE _) (E (J.card + 1) ≫ a)
  obtain ⟨b', hb'⟩ := eqv (hE _) (D ≫ b)
  have hbb : IsAction χ hχ id (SSet.const C₀ ≫ fromSpreadSheaves X BG _ ≫ fibreMap S hS.choose _)
      (halfTwistedFst L _ ≫ crystalsToFibre hG (Q.card + 1))
        (b' ≫ crystalsToFibre hG (Q.card + 1)) :=
    (hb.isAction hS hG hL hA (relabelModule_comp_colourAction Q.card)
      (carries_halfTwistedFst hG hA _) hb').of_areNaturallyEquivalent hA hR.1
        ((hC₀ _).comp_right (fibreMap S hS.choose _)) (areNaturallyEquivalent_refl _)
          (areNaturallyEquivalent_refl _)
  have haa : IsAction χ hχ (rightLabel J.card Q.card)
      (SSet.const C₀ ≫ fromSpreadSheaves X BG _ ≫ fibreMap S hS.choose _)
        (labelPullback L (leftLabel J.card Q.card) ≫ crystalsToFibre hG (J.card + Q.card + 1 + 1))
          (a' ≫ crystalsToFibre hG (J.card + Q.card + 1 + 1)) :=
    (ha.isAction hS hG hL hA (relabelModule_comp_colourAction_rightLabel J.card Q.card)
      (M := 𝟙 _) (carries_crystalsToFibre hG hA _ ((congrArg (AreNaturallyEquivalent _)
        (labelPullback_ι L _)).mpr (areNaturallyEquivalent_refl _))) ha').of_areNaturallyEquivalent
          hA hR.1 ((hC₀ _).comp_right (fibreMap S hS.choose _)) (areNaturallyEquivalent_refl _)
            (areNaturallyEquivalent_refl _)
  have sq {A B C D : SSet.{u + 1}} [Quasicategory A] [Quasicategory D] {f : A ⟶ B} {g : B ⟶ D}
      {f' : A ⟶ C} {g' : C ⟶ D} (h : AreNaturallyEquivalent (f ≫ g) (f' ≫ g')) :
      Nonempty (mapHo f ⋙ mapHo g ≅ mapHo f' ⋙ mapHo g') := by
    rw [← mapHo_comp, ← mapHo_comp]
    exact h.nonempty_iso_hoFunctor
  obtain ⟨sP⟩ := sq hP
  obtain ⟨sκ⟩ := sq ha'
  obtain ⟨s⟩ := sq hb'
  obtain ⟨sa⟩ := sq hψ'
  have : (mapHo D).IsEquivalence := isEquivalence_hoFunctor_map hD
  have hEe n : (mapHo (E n)).IsEquivalence := isEquivalence_hoFunctor_map (hE n)
  have hlr : Function.Bijective
      (Sum.elim (leftLabel J.card Q.card) (rightLabel J.card Q.card)) := by
    refine (congrArg Function.Bijective (funext fun i => ?_)).mp
      (unionLabels J.card Q.card).bijective
    rcases i with i | i <;> rfl
  exact bijective_of_couniversalSquares sP sκ s sa
    (fun i _ _ _ hθ => bijective_map_comp_action hS hH hI hU hlr haa hbb i hθ) α hε W

end SatakeTheory.CoarseFunctor

end
