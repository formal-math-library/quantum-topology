import Canon.Lemmas.MainEquivalence.Hecke.ChangedActions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.FactorColours
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.GraphFactors
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ThreeInTurn

/-!
# Sheaves with factors that act in turn

Sheaves on a space `T` give factors of sheaves on all spaces over it.  When such factors act by
equivalences on modules, sheaves with these factors act in turn as the sheaves without them.

## Main definitions and results

* `CategoryTheory.TensorPullback.firstFactor`, `CategoryTheory.TensorPullback.besideFactor`,
  `CategoryTheory.TensorPullback.lastFactor`: factors from `T`, in their order.
* `SatakeTheory.SheafColours.exists_productValues`: values of the product of two sheaves.
* `SatakeTheory.SheafColours.exists_valuesBefore`: a sheaf that acts by an equivalence may act last.
* `SatakeTheory.SheafColours.JoinsInOrder.actInTurn_factors`: sheaves with factors act in turn.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Opposite MonoidalCategory AlgebraicGeometry DerivedGeometry LanglandsStatement
  SatakeTheory.CoarseFunctor Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CategoryTheory

/-- A functor that is fully faithful over identities reflects isomorphisms of functors. -/
theorem exists_isoWhiskerRight_eq {𝒞 𝒟 𝒴 𝒮 : Type*} [Category* 𝒞] [Category* 𝒟] [Category* 𝒴]
    [Category* 𝒮] {P' : 𝒴 ⥤ 𝒮} {R : 𝒮} {M : 𝒞 ⥤ 𝒴}
    (hM : ∀ {S T : 𝒞} (f : S ⟶ T), P'.IsHomLift (𝟙 R) (M.map f))
    (hM' : ∀ {S T : 𝒞} (f : M.obj S ⟶ M.obj T), P'.IsHomLift (𝟙 R) f → ∃! g, M.map g = f)
    {G G' : 𝒟 ⥤ 𝒞} (i : G ⋙ M ≅ G' ⋙ M) (hi : ∀ Z, P'.IsHomLift (𝟙 R) (i.hom.app Z)) :
    ∃ ι : G ≅ G', Functor.isoWhiskerRight ι M = i := by
  have hi' (Z : 𝒟) : P'.IsHomLift (𝟙 R) (i.inv.app Z) :=
    @IsHomLift.lift_id_inv _ _ _ _ P' _ _ _ (i.app Z) (hi Z)
  have key {S T : 𝒞} {f g : S ⟶ T} (h : M.map f = M.map g) : f = g :=
    (hM' (M.map g) (hM g)).unique h rfl
  choose f hf using fun Z => (hM' (i.hom.app Z) (hi Z)).exists
  choose g hg using fun Z => (hM' (i.inv.app Z) (hi' Z)).exists
  refine ⟨NatIso.ofComponents (fun Z => ⟨f Z, g Z, key ?_, key ?_⟩) fun {Z Z'} h => key ?_, ?_⟩
  · rw [M.map_comp, hf, hg, M.map_id]
    exact i.hom_inv_id_app Z
  · rw [M.map_comp, hf, hg, M.map_id]
    exact i.inv_hom_id_app Z
  · change M.map (G.map h ≫ f Z') = M.map (f Z ≫ G'.map h)
    rw [M.map_comp, M.map_comp, hf, hf]
    exact i.hom.naturality h
  · ext Z
    exact hf Z

namespace TensorPullback

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {Y Y₀ Z T : S} {t : ∀ Y, Y ⟶ T} (ht : ∀ {Y Z} (g : Y ⟶ Z), g ≫ t Z = t Y) {E E' E'' : 𝒜 T}
  (m : E' ⊗ E ≅ E'')

/-- A factor from `T` that acts first. -/
def firstFactor (t : Y ⟶ T) (E : 𝒜 T) (A : 𝒜 Y) : (F.map t).obj E ⊗ A ≅ A ⊗ (F.map t).obj E :=
  β_ _ _

/-- Two factors from `T` come together. -/
def besideFactor (t : Y ⟶ T) (A : 𝒜 Y) :
    (A ⊗ (F.map t).obj E) ⊗ (F.map t).obj E' ≅ A ⊗ (F.map t).obj E'' :=
  α_ _ _ _ ≪≫ whiskerLeftIso A
    (β_ _ _ ≪≫ Functor.Monoidal.μIso (F.map t) E' E ≪≫ (F.map t).mapIso m)

/-- A factor from `T` of a sheaf at the marked labels. -/
def lastFactor (g : Y ⟶ Z) (E : 𝒜 T) {A D : 𝒜 Y} {A' : 𝒜 Z} (e : A ⊗ (F.map g).obj A' ≅ D) :
    A ⊗ (F.map g).obj (A' ⊗ (F.map (t Z)).obj E) ≅ D ⊗ (F.map (t Y)).obj E :=
  whiskerLeftIso A ((Functor.Monoidal.μIso (F.map g) _ _).symm ≪≫
    whiskerLeftIso _ ((F.comp (ht g)).app E)) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso e _

/-- A factor from `T` acts first, and then two sheaves. -/
theorem whiskerRight_comp_factor (g : Y ⟶ Z) {A D : 𝒜 Y} {A' : 𝒜 Z}
    (e : A ⊗ (F.map g).obj A' ≅ D) :
    e.hom ▷ _ ≫ (whiskerLeftIso D ((F.comp (ht g)).app E)).hom =
      (α_ _ _ _).hom ≫ A ◁ (μ (F.map g) A' ((F.map (t Z)).obj E) ≫
        (F.map g).map ((β_ _ _).hom ≫ (F.firstFactor (t Z) E A').hom)) ≫
          (F.lastFactor ht g E e).hom := by
  rw [firstFactor, SymmetricCategory.symmetry, CategoryTheory.Functor.map_id, Category.comp_id]
  simp [lastFactor, ← whisker_exchange]

variable {φ : Y ⟶ Z} {s : Z ⟶ Y} {f : Z ⟶ Y₀} (hs : φ ≫ s = 𝟙 Y) {A D : 𝒜 Y} {A' : 𝒜 Y₀}
  (e : (F.map φ).obj ((F.map s).obj A ⊗ (F.map f).obj A') ≅ D)

/-- A factor from `T` acts after a sheaf with such a factor. -/
theorem factor_comp_joinFactors {j : (F.map φ).obj ((F.map s).obj (A ⊗ (F.map (t Y)).obj E') ⊗
      (F.map f).obj (A' ⊗ (F.map (t Y₀)).obj E)) ≅ D ⊗ (F.map (t Y)).obj E''}
    (hj : j.hom = F.joinFactors ht m.hom φ s f A A' ≫ e.hom ▷ _) :
    (whiskerLeftIso A ((F.comp (ht (φ ≫ f))).app E')).hom ▷ _ ≫
        ((F.graphProduct hs f _ _).symm ≪≫ j).hom =
      (α_ _ _ _).hom ≫ A ◁ (μ (F.map (φ ≫ f)) ((F.map (t Y₀)).obj E') _ ≫
        (F.map (φ ≫ f)).map ((β_ _ _).hom ≫ (F.besideFactor m (t Y₀) A').hom)) ≫
          (F.lastFactor ht (φ ≫ f) E'' ((F.graphProduct hs f A' A).symm ≪≫ e)).hom := by
  have h := F.joinFactors_comp_graphProduct ht m.hom f hs A A'
  have h' := (Iso.eq_comp_inv (whiskerRightIso (F.graphProduct hs f A' A) _)).mpr h
  rw [Iso.trans_hom, hj, h']
  simp [lastFactor, besideFactor, pullFactor]

end TensorPullback

end CategoryTheory

namespace SatakeTheory

open NewLabels FactorisationOperad SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {𝒜 : Prestack k → Type u₂} [∀ A, Category.{v₂} (𝒜 A)] [∀ A, MonoidalCategory (𝒜 A)]
  [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜} {𝒳 : Type*} [Category* 𝒳]
  {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {K : SheafColours P F (labelledSpreads X W) (firstLabels X W) (secondLabels X W)}
  {r : ℕ} {Q : NewLabels.{u + 1} (r + 1)}
  {A V A₁ : 𝒜 ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))} {𝒴 𝒦 : Type*} [Category* 𝒴]
  [Category* 𝒦] {P' : 𝒴 ⥤ PlainOperator.{u + 1}} {c : 𝒴 ⥤ 𝒳} {M M₁ M₂ : 𝒦 ⥤ 𝒴}

/-- The value of a sheaf on the value of another one is that of their product. -/
theorem SheafColours.exists_productValues (hP : SplitsColours P) (hc : IsColouring P P' c)
    (hM : ∀ {Z Z' : 𝒦} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M.map f)) (e : A ⊗ V ≅ A₁)
    (vA : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) M M₁)
    (vV : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj V)) M₁ M₂) :
    ∃ v : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
        ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj A₁)) M M₂,
      K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
        (joinMarks_secondLabels X W r) A V ≪≫ e) vA vV.allMarked v.allMarked (Iso.refl M₂) := by
  obtain ⟨N', ⟨v⟩⟩ := hc.exists_colourValues ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    (F := (Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj A₁)) (M := M)
    (fun _ => IsHomLift.id (K.obj_colour A₁)) (fun f => ⟨𝟙 _, by simp, hM f⟩)
  obtain ⟨i, hi, h⟩ := K.exists_actInTurn (Q := allMarked r) (F.diagonalProduct
    (joinMarks_firstLabels X W r) (joinMarks_secondLabels X W r) A V ≪≫ e) hP hc vA vV.allMarked
      v.allMarked hM
  have hi' (Z : 𝒦) : P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (i.symm.hom.app Z) :=
    @IsHomLift.lift_id_inv _ _ _ _ P' _ _ _ (i.app Z) (hi Z)
  refine ⟨v.withValue i.symm hi', (congrArg (K.ActInTurn (Q := allMarked r) _ vA vV.allMarked
    (v.withValue i.symm hi').allMarked) i.self_symm_id).mp ?_⟩
  exact SheafColours.ActInTurn.withValue @h i.symm hi'

/-- **A sheaf that acts by an equivalence** may act last. -/
theorem SheafColours.exists_valuesBefore {𝒞 : Type*} [Category* 𝒞] {M L : 𝒞 ⥤ 𝒴}
    (hP : SplitsColours P) (hc : IsColouring P P' c)
    (hM : ∀ {Z Z' : 𝒞} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (M.map f))
    (hM' : ∀ {Z Z' : 𝒞} (f : M.obj Z ⟶ M.obj Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject.{u + 1} (r + 1))) f → ∃! g, M.map g = f)
    (hL : ∀ {Z Z' : 𝒞} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (L.map f)) (e : A ⊗ V ≅ A₁)
    (G : 𝒞 ≌ 𝒞) (vV : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj V)) M (G.functor ⋙ M)) {H W' : 𝒞 ⥤ 𝒞}
    (u : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) L (H ⋙ M))
    (w : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
      ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A₁)) L (W' ⋙ M)) :
    ∃ u' : ColourValues P P' c ((Functor.const 𝒞).map (actAt.{u} (r := r) id id))
        ((Functor.const 𝒞).obj ((K.colour ⟨r, Fin.elim0⟩).obj A)) L (W' ⋙ G.inverse ⋙ M),
      K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
        (joinMarks_secondLabels X W r) A V ≪≫ e) u'
          (((vV.restrict G.inverse).withValue (Functor.isoWhiskerRight G.counitIso M)
            fun _ => hM _).restrict W').allMarked w.allMarked (Iso.refl _) := by
  obtain ⟨i, hi, h⟩ := K.exists_actInTurn (Q := allMarked r) (F.diagonalProduct
    (joinMarks_firstLabels X W r) (joinMarks_secondLabels X W r) A V ≪≫ e) hP hc u
      (vV.restrict H).allMarked w.allMarked hL
  obtain ⟨ι, hι⟩ := exists_isoWhiskerRight_eq hM hM' (G := H ⋙ G.functor) (G' := W') i hi
  let η : H ≅ W' ⋙ G.inverse :=
    Functor.isoWhiskerLeft H G.unitIso ≪≫ Functor.isoWhiskerRight ι G.inverse
  refine ⟨u.withValue (Functor.isoWhiskerRight η M) fun _ => hM _, ?_⟩
  have h₁ : K.ActInTurn (Q := allMarked r) (F.diagonalProduct
      (joinMarks_firstLabels X W r) (joinMarks_secondLabels X W r) A V ≪≫ e)
      (u.withValue (Functor.isoWhiskerRight η M) fun _ => hM _)
      (vV.allMarked.restrict (W' ⋙ G.inverse)) w.allMarked
        (Functor.isoWhiskerRight η.symm (G.functor ⋙ M) ≪≫ i) :=
    SheafColours.ActInTurn.withFirstValue (v₂ := vV.allMarked) @h η fun _ => hM _
  let φ : (W' ⋙ G.inverse) ⋙ G.functor ⋙ M ≅ W' ⋙ M :=
    Functor.isoWhiskerLeft W' (Functor.isoWhiskerRight G.counitIso M)
  have h₂ : φ.symm ≪≫ Functor.isoWhiskerRight η.symm (G.functor ⋙ M) ≪≫ i = Iso.refl _ := by
    ext Z
    have h₃ := NatTrans.congr_app (congrArg Iso.hom hι) Z
    change M.map (G.counitInv.app (W'.obj Z)) ≫ M.map (G.functor.map
      (G.inverse.map (ι.inv.app Z) ≫ G.unitInv.app (H.obj Z))) ≫ i.hom.app Z = 𝟙 _
    rw [← h₃]
    change _ ≫ _ ≫ M.map (ι.hom.app Z) = 𝟙 _
    rw [← M.map_comp, ← M.map_comp, ← M.map_id]
    refine congrArg M.map ?_
    simp
  have h₃ : K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
      (joinMarks_secondLabels X W r) A V ≪≫ e)
      (u.withValue (Functor.isoWhiskerRight η M) fun _ => hM _)
      ((vV.allMarked.restrict (W' ⋙ G.inverse)).withValue φ fun _ => hM _) w.allMarked
        (φ.symm ≪≫ Functor.isoWhiskerRight η.symm (G.functor ⋙ M) ≪≫ i) :=
    SheafColours.ActInTurn.withSecondValue @h₁ φ fun _ => hM _
  rw [h₂] at h₃
  exact @h₃

section Factors

variable {U : 𝒜 ((labelledSpreads X W).obj (op ⟨r, Fin.elim0⟩))}
  {C D : 𝒜 ((labelledSpreads X W).obj (op ((forgetMarks (r + 1)).obj Q)))}
  {T : Prestack k} {t : ∀ Y, Y ⟶ T} (ht : ∀ {Y Z} (g : Y ⟶ Z), g ≫ t Z = t Y) {E E' E'' : 𝒜 T}
  {M M₁ L L₁ N N₁ : 𝒦 ⥤ 𝒴}
  {vU : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj U)) M M₁}
  {vC : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj C)) M₁ N}
  {vD : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj D)) M N₁}
  -- the factor of the product
  {vE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj ((F.map (t _)).obj E''))) L M}
  {vDE : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj
      (D ⊗ (F.map (t _)).obj E''))) L N₁}
  {vUE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj (U ⊗ (F.map (t _)).obj E''))) L M₁}
  -- the factors of both sheaves
  {uE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj ((F.map (t _)).obj E'))) L₁ M₁}
  {uCE : ColourValues P P' c (Functor.whiskerLeft ((Functor.const 𝒦).obj Q) (actMarked (r + 1)))
    ((Functor.const 𝒦).obj ((K.colour ((forgetMarks (r + 1)).obj Q)).obj
      (C ⊗ (F.map (t _)).obj E'))) L₁ N}
  {uUE : ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (r := r) id id))
    ((Functor.const 𝒦).obj ((K.colour ⟨r, Fin.elim0⟩).obj (U ⊗ (F.map (t _)).obj E))) L L₁}

/-- **Sheaves with factors from `T`** act in turn as the sheaves without them. -/
theorem SheafColours.JoinsInOrder.actInTurn_factors (hK : K.JoinsInOrder) (hP : HasTuples P)
    (hc : IsColouring P P' c) (hL : ∀ {Z Z' : 𝒦} (f : Z ⟶ Z'),
      P'.IsHomLift (𝟙 (PlainOperator.moduleObject (r + 1))) (L.map f)) {m : E' ⊗ E ≅ E''}
    {e : (F.map ((labelledSpreads X W).map ((joinMarks r).app Q).op)).obj
      ((F.map ((secondLabels X W).app (op ((withFirst r).obj Q)))).obj C ⊗
        (F.map ((firstLabels X W).app (op ((withFirst r).obj Q)))).obj U) ≅ D}
    {i : N ≅ N₁} (h : K.ActInTurn e vU vC vD i)
    (hE : K.ActInTurn (F.graphFactor ht (joinMarks_allLabels X W Q)
      ((firstLabels X W).app (op ((withFirst r).obj Q))) E'' D) vE vD vDE (Iso.refl N₁))
    (hE' : K.ActInTurn (F.graphFactor ht (joinMarks_allLabels X W Q)
      ((firstLabels X W).app (op ((withFirst r).obj Q))) E' C) uE vC uCE (Iso.refl N))
    (hU : K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
      (joinMarks_secondLabels X W r) _ _ ≪≫ F.firstFactor (t _) E'' U) vE vU.allMarked
        vUE.allMarked (Iso.refl M₁))
    (hU' : K.ActInTurn (Q := allMarked r) (F.diagonalProduct (joinMarks_firstLabels X W r)
      (joinMarks_secondLabels X W r) _ _ ≪≫ F.besideFactor m (t _) U) uUE uE.allMarked
        vUE.allMarked (Iso.refl M₁))
    {j : (F.map ((labelledSpreads X W).map ((joinMarks r).app Q).op)).obj
      ((F.map ((secondLabels X W).app (op ((withFirst r).obj Q)))).obj (C ⊗ (F.map (t _)).obj E') ⊗
        (F.map ((firstLabels X W).app (op ((withFirst r).obj Q)))).obj
          (U ⊗ (F.map (t _)).obj E)) ≅ D ⊗ (F.map (t _)).obj E''}
    (hj : j.hom = F.joinFactors ht m.hom _ _ _ _ _ ≫ e.hom ▷ _) : K.ActInTurn j uUE uCE vDE i := by
  obtain ⟨l, -, hl⟩ := K.exists_actInTurn (graphColour F _ C ≪≫ F.lastFactor ht (graphSpread X W Q)
    E'' ((graphColour F U C).symm ≪≫ e)) hP.splitsColours hc vUE vC vDE hL
  obtain ⟨i', -, h'⟩ := K.exists_actInTurn j hP.splitsColours hc uUE uCE vDE hL
  have h₁ : i ≪≫ Iso.refl _ = l := by
    refine hK.actInTurn_trans hP hc
      (F.whiskerRight_comp_factor ht (graphSpread X W Q) _) @hU ?_ @hE @hl
    exact (congrArg (fun e => K.ActInTurn e vU vC vD i)
      (Iso.self_symm_id_assoc (graphColour F U C) e)).mpr @h
  have h₂ : Iso.refl _ ≪≫ i' = l := by
    refine hK.actInTurn_trans hP hc
      (F.factor_comp_joinFactors ht m (joinMarks_allLabels X W Q) e hj) @hU' @hE' ?_ @hl
    exact (congrArg (fun e => K.ActInTurn e uUE uCE vDE i')
      (Iso.self_symm_id_assoc (graphColour F _ _) j)).mpr @h'
  rw [Iso.trans_refl] at h₁
  rw [Iso.refl_trans] at h₂
  obtain rfl := h₁.trans h₂.symm
  exact @h'

end Factors

end SatakeTheory

end
