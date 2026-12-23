import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactorSteps
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactorValues
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactoredWords

/-!
# The values of words with factors from the point

Words act on modules.  When sheaves from the point act on them by equivalences, words whose sheaves
have such a factor act on the modules before it, with the values of the words without it.

## Main definitions and results

* `MainEquivalence.LabelWord.FactorActsFirst`: a factor from the point acts before a word.
* `MainEquivalence.LabelWord.actInTurn_joinedColourWith`,
  `MainEquivalence.LabelWord.actsFirst_of_factors`: the further label of a word acts first.
* `MainEquivalence.LabelWord.nonempty_valuesWith`: the values of words with factors.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence InfinityCat

noncomputable section

/-- Colours that act in turn do so at the objects of another category. -/
theorem SatakeTheory.ColourValues.ActInTurn.restrict_comp {𝒳 𝒴 𝒜 𝒞 𝒟 : Type*} [Category* 𝒳]
    [Category* 𝒴] [Category* 𝒜] [Category* 𝒞] [Category* 𝒟] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    {P' : 𝒴 ⥤ PlainOperator.{u}} {c : 𝒴 ⥤ 𝒳} {X₁ Y₁ X₃ : 𝒞 ⥤ PlainOperator.{u}} {β₁ : X₁ ⟶ Y₁}
    {X Y : 𝒜 ⥤ PlainOperator.{u}} {β : X ⟶ Y} {V : 𝒞 ⥤ 𝒳} {C T : 𝒜 ⥤ 𝒳} {M M₁ N N' : 𝒜 ⥤ 𝒴}
    {G : 𝒞 ⥤ 𝒜} {v₁ : ColourValues P P' c β₁ V (G ⋙ M) (G ⋙ M₁)}
    {v₂ : ColourValues P P' c β C M₁ N} {v : ColourValues P P' c β T M N'} {π : X₃ ⟶ X₁}
    {α κ : X₃ ⟶ G ⋙ X} {K : 𝒞 ⥤ 𝒳} {k₁ : K ⟶ V} {k₂ : K ⟶ G ⋙ C} {k : K ⟶ G ⋙ T}
    {i : G ⋙ N ≅ G ⋙ N'} (h : v₁.ActInTurn (v₂.restrict G) (v.restrict G) π α κ k₁ k₂ k i)
    (W : 𝒟 ⥤ 𝒞) : (v₁.restrict W).ActInTurn (v₂.restrict (W ⋙ G)) (v.restrict (W ⋙ G))
      (Functor.whiskerLeft W π) (Functor.whiskerLeft W α) (Functor.whiskerLeft W κ)
        (Functor.whiskerLeft W k₁) (Functor.whiskerLeft W k₂) (Functor.whiskerLeft W k)
          (Functor.isoWhiskerLeft W i) :=
  h.restrict W

namespace MainEquivalence.LabelWord

open NewLabels (actMarked forgetMarks allMarked)

theorem labelSet_mul_obj {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (U : 𝒱)
    (a : LabelWord x 𝒱) (s : ℕ) : ((mul U).obj a).labelSet s = a.labelSet s :=
  rfl

section Step

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {𝒳 𝒴 𝒦 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒦]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Monoidal] {U : 𝒱} {a : LabelWord x 𝒱}
  {E E' E'' : sheafColours (point k)} {M M₁ L L₁ N N₁ : 𝒦 ⥤ 𝒴}
  {vU : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨0, Fin.elim0⟩).obj (pointValue V U))) M M₁}
  {vC : ColourValues P P' c
    (Functor.whiskerLeft ((Functor.const 𝒦).obj (a.labelSet 1)) (actMarked 1))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj (a.colour V))) M₁ N}
  {vD : ColourValues P P' c
    (Functor.whiskerLeft ((Functor.const 𝒦).obj (a.labelSet 1)) (actMarked 1))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
      (((mul U).obj a).colour V))) M N₁}
  {vE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj E''))) L M}
  {vDE : ColourValues P P' c
    (Functor.whiskerLeft ((Functor.const 𝒦).obj (a.labelSet 1)) (actMarked 1))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
      (withFactor E'' (((mul U).obj a).colour V)))) L N₁}
  {vUE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨0, Fin.elim0⟩).obj (withFactor E'' (pointValue V U)))) L M₁}
  {uE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj E'))) L₁ M₁}
  {uCE : ColourValues P P' c
    (Functor.whiskerLeft ((Functor.const 𝒦).obj (a.labelSet 1)) (actMarked 1))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks 0).obj (a.labelSet 0))).obj
      (withFactor E' (a.colour V)))) L₁ N}
  {uUE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U)))) L L₁}

/-- **A further label of a word acts first**, with factors from the point. -/
theorem actInTurn_joinedColourWith (hK : K.JoinsInOrder) (hP : HasTuples P)
    (hc : IsColouring P P' c) (hL : ∀ {Z Z' : 𝒦} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (L.map f)) (m : E' ⊗ E ≅ E'') {i : N ≅ N₁}
    (h : K.ActInTurn (joinedColour V U a) vU vC vD i)
    (hE : K.ActInTurn (factorColour V hm E'' ((mul U).obj a)) vE vD vDE (Iso.refl N₁))
    (hE' : K.ActInTurn (factorColour V hm E' a) uE vC uCE (Iso.refl N))
    (hU : K.ActInTurn (Q := allMarked 0) ((colourPullbacks hm).diagonalProduct
      (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) _ _ ≪≫
        (colourPullbacks hm).firstFactor (toPoint _) E'' (pointValue V U)) vE vU.allMarked
          vUE.allMarked (Iso.refl M₁))
    (hU' : K.ActInTurn (Q := allMarked 0) ((colourPullbacks hm).diagonalProduct
      (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) _ _ ≪≫
        (colourPullbacks hm).besideFactor m (toPoint _) (pointValue V U)) uUE uE.allMarked
          vUE.allMarked (Iso.refl M₁)) :
    K.ActInTurn (joinedColourWith V U a m) uUE uCE vDE i := by
  have hj : (joinedColourWith (hm := hm) V U a m).hom =
      (colourPullbacks hm).joinFactors (fun g => comp_toPoint g) m.hom _ _ _ _ _ ≫
        (joinedColour (hm := hm) V U a).hom ▷ _ :=
    congrArg (· ≫ (joinedColour (hm := hm) V U a).hom ▷ _) (joinWithFactors_eq hm m.hom _ _ _ _ _)
  unfold factorColour at hE hE'
  dsimp only [labelSet_mul_obj] at hE
  intro T a₀ b₀ ha hb
  exact hK.actInTurn_factors (Q := a.labelSet 1) (U := pointValue V U) (C := a.colour V)
    (D := ((mul U).obj a).colour V) (E := E) (E' := E') (E'' := E'') (vU := vU) (vC := vC)
    (vD := vD) (vE := vE) (vDE := vDE) (vUE := vUE) (uE := uE) (uCE := uCE) (uUE := uUE)
    (fun g => comp_toPoint g) hP hc hL @h @hE @hE' @hU @hU' hj ha hb

end Step

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {x : point k ⟶ schemeDeRham X} {B : Prestack k} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  [BraidedCategory 𝒱] {𝒳 𝒴 𝒞 : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒞]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳}
  {K : SheafColours P (colourPullbacks hm) (labelledSpreads X B) (firstLabels X B)
    (secondLabels X B)} (hK : K.JoinsInOrder) (hP : HasTuples P) (hc : IsColouring P P' c)
  {V : 𝒱ᵒᵖ ⥤ sheafColours B} [V.Braided] {U : 𝒱} {M : 𝒞 ⥤ 𝒴} {W : 𝒞 ⥤ 𝒞}
  (A : ActingWords P' c K x V U M W)

section First

variable {E : sheafColours (point k)} {L : 𝒞 ⥤ 𝒴} {N : (Paths (LabelWord x 𝒱))ᵒᵖ × 𝒞 ⥤ 𝒴}
  (vE : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj E))) L M)
  (v : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ colours (x := x) K V) (CategoryTheory.Prod.snd _ _ ⋙ M) N)
  (v' : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E)
        (CategoryTheory.Prod.snd _ _ ⋙ L) N) (a : LabelWord x 𝒱)

/-- A factor from the point acts before a word. -/
def FactorActsFirst : Prop :=
  K.ActInTurn (factorColour V hm E a) vE (v.restrict (atWord 𝒞 a)) (v'.restrict (atWord 𝒞 a))
    (Iso.refl _)

variable {vE v v' a}

theorem FactorActsFirst.actInTurn (h : FactorActsFirst vE v v' a) (W : 𝒞 ⥤ 𝒞) :
    K.ActInTurn (factorColour V hm E a) (vE.restrict W) (v.restrict (W ⋙ atWord 𝒞 a))
      (v'.restrict (W ⋙ atWord 𝒞 a)) (Iso.refl _) := by
  intro T b b' ha hb
  exact ColourValues.ActInTurn.restrict_comp (G := atWord 𝒞 a) (v₂ := v) (v := v') (h ha hb) W

end First

section Label

variable {E E' E'' : sheafColours (point k)} (m : E' ⊗ E ≅ E'') {L L' : 𝒞 ⥤ 𝒴}
  (hL : ∀ {S T : 𝒞} (f : S ⟶ T), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (L.map f))
  {vE : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj E''))) L M}
  {v : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E'')
        (CategoryTheory.Prod.snd _ _ ⋙ L) A.value}
  (hv : ∀ a, FactorActsFirst vE A.colourValues v a)
  {uE : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj E'))) L' M}
  {v' : ColourValues P P' c
    (Functor.whiskerLeft (CategoryTheory.Prod.fst _ 𝒞 ⋙ labelSets 1) (actMarked 1))
      (CategoryTheory.Prod.fst _ _ ⋙ coloursWith (x := x) V K E')
        (CategoryTheory.Prod.snd _ _ ⋙ L') A.value}
  (hv' : ∀ a, FactorActsFirst uE A.colourValues v' a)
  {vU : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (withFactor E'' (pointValue V U)))) L
      (W ⋙ M)}
  (hU : K.ActInTurn (Q := allMarked 0) ((colourPullbacks hm).diagonalProduct
    (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) _ _ ≪≫
      (colourPullbacks hm).firstFactor (toPoint _) E'' (pointValue V U)) vE A.labelValues.allMarked
        vU.allMarked (Iso.refl _))
  {u : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj (withFactor E (pointValue V U)))) L
      (W ⋙ L')}
  (hu : K.ActInTurn (Q := allMarked 0) ((colourPullbacks hm).diagonalProduct
    (joinMarks_firstLabels X B 0) (joinMarks_secondLabels X B 0) _ _ ≪≫
      (colourPullbacks hm).besideFactor m (toPoint _) (pointValue V U)) u (uE.restrict W).allMarked
        vU.allMarked (Iso.refl _))

include hK hP hc hL hv hv' hU hu

/-- **A further label of a word acts first**, with factors from the point that act before it. -/
theorem actsFirst_of_factors (a : LabelWord x 𝒱) : ActsFirst m u v' v a (A.step a) :=
  actInTurn_joinedColourWith (a := a) (vU := A.labelValues)
    (vC := A.colourValues.restrict (W ⋙ atWord 𝒞 a))
    (vD := A.colourValues.restrict (atWord 𝒞 ((mul U).obj a))) (vE := vE)
    (vDE := v.restrict (atWord 𝒞 ((mul U).obj a))) (vUE := vU)
    (uE := uE.restrict W) (uCE := v'.restrict (W ⋙ atWord 𝒞 a)) (uUE := u)
    hK hP hc hL m (A.isWordStep a).actInTurn (hv ((mul U).obj a))
    (FactorActsFirst.actInTurn (hv' a) W) hU hu

end Label

variable
  -- modules with one label
  (hM : ∀ {S T : 𝒞} (f : S ⟶ T), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (M.map f))
  (hM' : ∀ {S T : 𝒞} (f : M.obj S ⟶ M.obj T),
    P'.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} 1)) f → ∃! g, M.map g = f)
  -- sheaves from the point act by equivalences
  (J : Discrete ℕ ⥤ sheafColours (point k)) [J.Monoidal] (F : ℕ → (𝒞 ≌ 𝒞))
  (e : ∀ w, ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (((colourPullbacks hm).map (toPoint _)).obj (J.obj ⟨w⟩)))) M ((F w).functor ⋙ M)) {m : ℕ}
  {W' : 𝒞 ⥤ 𝒞} (e' : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := 0) id id))
    ((Functor.const 𝒞).obj ((K.colour ⟨0, Fin.elim0⟩).obj
      (withFactor (J.obj ⟨m⟩) (pointValue V U)))) M (W' ⋙ M))

include hK hP hc hM hM' e e'

/-- **The values of words with factors** from the point that act by equivalences. -/
theorem nonempty_valuesWith : Nonempty (A.ValuesWith J m fun w => (F w).inverse ⋙ M) := by
  let vE w := ((e w).restrict (F w).inverse).withValue
    (Functor.isoWhiskerRight (F w).counitIso M) fun _ => hM _
  choose v hv using fun w => exists_factorValues hP.splitsColours hc (E := J.obj ⟨w⟩)
    (M' := (F w).inverse ⋙ M) (fun _ => hM _) A.colourValues (vE w)
  have hv' (w : ℕ) (a : LabelWord x 𝒱) : FactorActsFirst (vE w) A.colourValues (v w) a := hv w a
  have key (w : ℕ) := K.exists_productValues hP.splitsColours hc (M := (F (w + m)).inverse ⋙ M)
    (fun _ => hM _) ((colourPullbacks hm).firstFactor (toPoint _) (J.obj ⟨w + m⟩) (pointValue V U))
      (vE (w + m)) A.labelValues
  choose vU hU using key
  have key' (w : ℕ) := K.exists_valuesBefore hP.splitsColours hc hM hM'
    (L := (F (w + m)).inverse ⋙ M) (H := (F (w + m)).inverse ⋙ W') (fun _ => hM _)
      ((colourPullbacks hm).besideFactor (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩) (toPoint _)
        (pointValue V U)) (F w) (e w) (e'.restrict (F (w + m)).inverse) (vU w)
  choose u hu using key'
  exact ⟨v, u, fun w a => actsFirst_of_factors (L := (F (w + m)).inverse ⋙ M)
    (L' := (F w).inverse ⋙ M) (vE := vE (w + m)) (v := v (w + m)) (uE := vE w) (v' := v w)
    (vU := vU w) (u := u w) hK hP hc A (Functor.Monoidal.μIso J ⟨w⟩ ⟨m⟩) (fun _ => hM _)
    (hv' (w + m)) (hv' w) (@hU w) (@hu w) a⟩

end MainEquivalence.LabelWord

end
