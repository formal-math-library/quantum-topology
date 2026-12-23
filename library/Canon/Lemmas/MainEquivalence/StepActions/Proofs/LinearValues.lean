import Canon.Lemmas.MainEquivalence.StepActions.FibreFunctors
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.GivenSteps
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.LabelValues
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.StepReadings
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.SystemSteps

/-!
# Functors on modules are linear by the values of colours

Let a functor take modules with colours to sheaves on spectral spaces, and keep the colours.  Let a
full subcategory of the modules with one label contain the values of the colours at this label.
Then the functor is linear on it, and its linear structure consists of these values.

## Main results

* `SatakeTheory.MainEquivalence.exists_isLinearOver_labelValue`: the functor is linear.
* `SatakeTheory.MainEquivalence.exists_isLinearOver_map_labelValue`: so are its composites with
  monoidal functors.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne SegalAction
  SatakeTheory.CoarseFunctor SatakeTheory.LabelledOperator
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal
open CategoryTheory.Functor.Fiber (fiberInclusion)
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (moduleObject)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Monoidal

variable {ℬ 𝒮 : Type*} [Category* ℬ] [Category* 𝒮]

private theorem comp_comp_eq {a b c d e f : ℬ} {u : a ⟶ b} {v : b ⟶ c} {m : a ⟶ d} {n : d ⟶ c}
    {w : c ⟶ e} {i : d ⟶ f} {t : f ⟶ e} (h : u ≫ v = m ≫ n) (h' : n ≫ w = i ≫ t) :
    (𝟙 a ≫ u) ≫ v ≫ w = (m ≫ i) ≫ t := by
  rw [Category.id_comp, reassoc_of% h, h', Category.assoc]

private theorem eq_comp_inv_of_tensor [MonoidalCategory 𝒮] {a a' b b' b₁ c d e : 𝒮}
    {v : a ⊗ b ⟶ c} {f : a ⟶ a'} {g : b ⟶ b'} {g' : b' ⟶ b₁} {s : c ≅ d} {t : d ≅ e}
    {r : a' ⊗ b₁ ⟶ e} (h : v ≫ s.hom ≫ t.hom = (f ⊗ₘ (g ≫ g')) ≫ r) :
    v = (f ⊗ₘ g) ≫ (a' ◁ g' ≫ r ≫ t.inv) ≫ s.inv := by
  rw [← MonoidalCategory.tensorHom_comp_whiskerLeft, Category.assoc] at h
  rw [← cancel_mono s.hom, ← cancel_mono t.hom]
  simpa using h

private theorem eqToHom_tensor_comp [MonoidalCategory 𝒮] (G : ℬ ⥤ 𝒮) {a a' : ℬ} {b b' c : 𝒮}
    {e : a = a'} {e' : b = b'} {v : G.obj a ⊗ b ⟶ c} {f : G.obj a' ⊗ b' ⟶ c}
    (h : v = (G.map (eqToHom e) ⊗ₘ eqToHom e') ≫ f) :
    (G.map (eqToHom e.symm) ⊗ₘ eqToHom e'.symm) ≫ v = f := by
  subst e e' h
  simp

end Monoidal

section Lifts

variable {𝒜 ℬ 𝒴 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒴] {F : 𝒜 ⥤ ℬ} {P : 𝒴 ⥤ ℬ}

theorem isHomLift_map_eqToHom {X Y : 𝒜} (e : X = Y) {a b : 𝒴} {φ : a ⟶ b}
    (h : P.IsHomLift (𝟙 (F.obj Y)) φ) : P.IsHomLift (F.map (eqToHom e)) φ := by
  subst e
  exact (F.map_id X).symm ▸ h

end Lifts

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒳 𝒴 𝒵 𝒦 ℒ : Type*} [Category* 𝒳] [Category* 𝒴] [Category* 𝒵] [Category* 𝒦]
  [Category* ℒ] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*} [∀ n, Category* (𝒞 n)]
  {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O} {P' : 𝒴 ⥤ PlainOperator.{u + 1}}
  {c : 𝒴 ⥤ 𝒳} (hc : IsColouring P P' c) {P₁ : 𝒵 ⥤ HeckeActionOperad.{u + 1}} {c₁ : 𝒵 ⥤ 𝒳}
  {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  (T : SystemReading R P₁ c₁ Z) {F : 𝒴 ⥤ 𝒵} (hF : ColouredFunctor P P' c P₁ c₁ F)

/-- All modules with labels are sheaves. -/
theorem SystemReading.isFibreEquivalence_module (n : ℕ) :
    IsFibreEquivalence P₁ (moduleObject.{u + 1} n) (T.module n) where
  isHomLift_map := T.isHomLift_module
  existsUnique := T.existsUnique
  exists_iso h := by
    obtain ⟨A, i, hi⟩ := T.exists_iso h
    exact ⟨A, i.symm, IsHomLift.lift_id_inv P₁ _ i⟩

/-- The images of modules without steps are sheaves. -/
theorem exists_stepSheaves :
    ∃ (S : (stepColouring hc ⋙ stepBase P).Fiber ⟨0⟩ ⥤
        ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0)))
      (i : fiberInclusion ⋙ slotObjects hF.keepsLifts ≅ S ⋙ T.point 1),
      ∀ m, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (i.hom.app m).total := by
  obtain ⟨S, e, he⟩ := (T.isFibreEquivalence_module 1).exists_comp_iso
    (N := fiberInclusion (p := stepColouring hc ⋙ stepBase P) (S := ⟨0⟩) ⋙
      BaseChange.toTotal _ _ ⋙ F) fun f => by
        have h := hF.keepsLifts.isHomLift (isHomLift_total_fiber f)
        rwa [PlainOperator.toHecke.map_id] at h
  have h₀ (m : (stepColouring hc ⋙ stepBase P).Fiber ⟨0⟩) :
      StepShape.slots.obj m.1.base = CommonSlots.moduleAlone.{u + 1} 1 :=
    (congrArg StepShape.slots.obj m.2).trans StepShape.slots_obj_zero
  let f (m) : (fiberInclusion ⋙ slotObjects hF.keepsLifts).obj m ⟶ (S ⋙ T.point 1).obj m :=
    ⟨eqToHom (h₀ m), e.hom.app m, isHomLift_map_eqToHom _ (he m)⟩
  let g (m) : (S ⋙ T.point 1).obj m ⟶ (fiberInclusion ⋙ slotObjects hF.keepsLifts).obj m :=
    ⟨eqToHom (h₀ m).symm, e.inv.app m, isHomLift_map_eqToHom _ (isHomLift_id_of_eq
      (@IsHomLift.lift_id_inv _ _ _ _ P₁ _ _ _ (e.app m) (he m))
        (congrArg (CommonSlots.forget _).obj (h₀ m)))⟩
  exact ⟨S, NatIso.ofComponents (fun m => ⟨f m, g m, labelledHom_ext (e.hom_inv_id_app m),
    labelledHom_ext (e.inv_hom_id_app m)⟩) fun h => labelledHom_ext (e.hom.naturality h), he⟩

variable {D : 𝒦 ⥤ 𝒴}
  (hD : ∀ {a b : 𝒦} (f : a ⟶ b), P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) (D.map f))
  (hD' : ∀ {a b : 𝒦} {φ : D.obj a ⟶ D.obj b}, P'.IsHomLift (𝟙 (PlainOperator.moduleObject 1)) φ →
    ∃! f, D.map f = φ) {S : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0))}
  {i : D ⋙ F ≅ S ⋙ T.module 1} (hi : ∀ a, P₁.IsHomLift (𝟙 (moduleObject.{u + 1} 1)) (i.hom.app a))
  (hP : HasTuples P) {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} 0)) → 𝒦 ⥤ 𝒦}
  (v : ∀ V, ColourValues P P' c ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj ((R.colour 0).obj V)) D (A V ⋙ D)) {D₀ : ℒ ⥤ 𝒴}
  (hD₀ : IsFibreEquivalence P' (PlainOperator.moduleObject 1) D₀)
  (v₀ : ColourValues P P' c ((Functor.const ℒ).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const ℒ).obj ((R.colour 0).obj (𝟙_ _))) D₀ D₀)

include hc hP hD hD' hD₀ v₀ in
/-- **Values of colours on modules are linear.** -/
theorem exists_isLinearOver_labelValue :
    ∃ w : ∀ V, A V ⋙ S ≅ S ⋙ tensorLeft ((systemRestrict hm X W 0).obj V),
      IsLinearOver (systemRestrict hm X W 0) S w ∧
        ∀ V a, hF.labelValue hi (v V) a = (w V).inv.app a := by
  let h := isPullbackFunctor_toTotal (StepShape.operators ⋙ PlainOperator.colours) P
  let hten := isTensored_stepColouring hc
  let J := withoutSteps hc hD
  have : J.Full := full_withoutSteps hc hD hD'
  have : J.Faithful := faithful_withoutSteps hc hD hD'
  obtain ⟨M, j, hj, hj₁, hj', hjμ, hM⟩ := exists_sheafWords R h hP
  obtain ⟨S₀, i₀, hi₀⟩ := exists_stepSheaves hc T hF
  have hs (V) : (M.word.obj V).s = place (Fin.last _) := by
    obtain ⟨x, hx, -⟩ := hM V
    rw [hx]
    exact s_stepWord x
  have hb (V) : (stepBase P).obj (M.word.obj V).obj = ⟨1⟩ := by
    obtain ⟨x, hx, -⟩ := hM V
    rw [hx]
    exact x.2
  let ν (V) : (M.word.obj V).obj.total ≅ (R.colour 0).obj V :=
    (BaseChange.toTotal _ _).mapIso (asIso (j V))
  choose β e he using fun V => exists_moduleAction_iso hc hD (hb V) (hs V) (ν := ν V) (hj₁ V)
    (v V).action fun f => (v V).isMap_action f
  have : (act hten (M.word.obj (𝟙_ _))).IsEquivalence := by
    have := isEquivalence_withoutSteps hc hD₀
    obtain ⟨β, -⟩ := exists_moduleAction_iso hc hD₀.isHomLift_map (A := 𝟭 ℒ) (hb (𝟙_ _))
      (hs (𝟙_ _)) (ν := ν (𝟙_ _)) (hj₁ _) v₀.action fun f => v₀.isMap_action f
    have : (withoutSteps hc hD₀.isHomLift_map ⋙ act hten (M.word.obj (𝟙_ _))).IsEquivalence :=
      Functor.isEquivalence_of_iso ((Functor.leftUnitor _).symm ≪≫ β)
    exact Functor.isEquivalence_of_comp_left (withoutSteps hc hD₀.isHomLift_map) _
  have hκ (y) : P.IsHomLift (𝟙 (PlainOperator.colours.obj (P'.obj y))) (hF.colours.hom.app y) :=
    isHomLift_id_of_eq (hF.isHomLift_colours y) (@IsHomLift.domain_eq _ _ _ _ P _ _ _ _ _ _
      (hc.isHomLift (IsHomLift.id (p := P') (a := y) rfl))).symm
  obtain ⟨w, hw, hv⟩ :=
    exists_isLinearOver_steps hc T hF.keepsLifts hF.colours hκ i₀ hj hj' hjμ hs
  obtain ⟨γ, hγ'⟩ := (T.isFibreEquivalence_module 1).exists_iso_of_comp (S := S) (S' := J ⋙ S₀)
    (i.symm ≪≫ Functor.isoWhiskerRight (Functor.isoWhiskerLeft J i₀) (BaseChange.toTotal _ _))
    fun a => (@IsHomLift.lift_id_inv _ _ _ _ P₁ _ _ _ (i.app a) (hi a)).comp_of_eq
      (hi₀ (J.obj a)) (Category.comp_id _)
  have h₀ (b) : (i₀.hom.app (J.obj b)).total = i.hom.app b ≫ (T.module 1).map (γ.hom.app b) :=
    ((congrArg (i.hom.app b ≫ ·) (hγ' b)).trans ((i.app b).hom_inv_id_assoc _)).symm
  let w₁ (V) : A V ⋙ J ⋙ S₀ ≅ (J ⋙ S₀) ⋙ tensorLeft ((systemRestrict hm X W 0).obj V) :=
    Functor.isoWhiskerRight (β V) S₀ ≪≫ Functor.isoWhiskerLeft J (w V)
  let w' (V) : A V ⋙ S ≅ S ⋙ tensorLeft ((systemRestrict hm X W 0).obj V) :=
    Functor.isoWhiskerLeft (A V) γ ≪≫ w₁ V ≪≫ Functor.isoWhiskerRight γ.symm (tensorLeft _)
  refine ⟨w', (hw.comp β (w₁ := w₁) fun _ _ => rfl).of_iso γ fun _ _ => rfl, fun V a => ?_⟩
  let x := hF.pair (T := T) ((v V).action a) (i := Iso.refl _)
    (IsHomLift.id ((R.point 0).obj V).obj_total) (j := i.app a) (hi a)
  let p : BaseChange StepShape.operators P' :=
    ⟨(M.word.obj V).obj.base, ((v V).action a).pair, obj_pair_eq (hb V) (v V).action a⟩
  have hx := x.obj_eq.symm.trans ((slotObjects hF.keepsLifts).obj p).obj_total
  let ψ₀ : x.object ⟶ (slotObjects hF.keepsLifts).obj p :=
    ⟨⟨eqToHom hx, fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _⟩, 𝟙 _,
      IsHomLift.id_lift_eqToHom_domain hx x.obj_eq⟩
  let ψ := ψ₀ ≫ (slotObjects hF.keepsLifts).map (e V a).hom
  have hα : OpTo.comp ((T.slots 1).map ψ) (SystemOp.ofColours T (SheafOp.ofHom R
      (pairColour hc T hF.keepsLifts hF.colours hκ j V (J.obj a)))) = x.colourOp.map
        ((systemRestrict hm X W 0).map (eqToHom (obj_sheafRelabel_id V))) := by
    have h₁ {x} (f : x ⟶ (R.point 0).obj V) : (SheafOp.ofPart R id f).map
        (eqToHom (obj_sheafRelabel_id V)) = SheafOp.ofHom R f := by
      rw [SheafOp.ofPart_id, ← OpTo.map_comp, eqToHom_trans, eqToHom_refl, OpTo.map_id]
    refine (SystemOp.ofColours_comp T ψ _).symm.trans ((congrArg (SystemOp.ofColours T)
      ((SheafOp.ofHom_comp R _ _).symm.trans ((congrArg (SheafOp.ofHom R) (labelledColour_ext
        ?_)).trans (h₁ _).symm))).trans (SystemOp.ofColours_map T _ _))
    change c₁.map (𝟙 _ ≫ F.map (e V a).hom.total) ≫ hF.colours.hom.app _ ≫
      (hten.wordIso (M.word.obj V) (J.obj a)).hom.total ≫ (ν V).hom =
        hF.colours.hom.app ((v V).action a).pair ≫ ((v V).action a).colour.hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id, ← (he V a).1]
    exact hF.colours.hom.naturality_assoc (e V a).hom.total _
  have hβ : OpTo.comp ((T.slots 1).map ψ) (SystemOp.ofModule T ((slotObjects hF.keepsLifts).map
      (hten.proj (M.word.obj V) (J.obj a)) ≫ i₀.hom.app (J.obj a))) = x.moduleOp.map
        (eqToHom (obj_systemRelabel_id (S.obj a)) ≫ γ.hom.app a) := by
    refine (SystemOp.ofModule_comp ψ _).symm.trans ((congrArg (SystemOp.ofModule T)
      (labelledHom_ext ?_)).trans ((SystemOp.ofModule_map T _ _).trans
        ((congrArg (OpTo.map · _) (SystemOp.map_ofHom_id T _).symm).trans
          (OpTo.map_comp _ _ _).symm)))
    exact comp_comp_eq ((F.map_comp _ _).symm.trans ((congrArg F.map (he V a).2.1).trans
      (Category.comp_id _).symm)) ((Category.id_comp _).trans (h₀ a))
  have hγ : OpTo.comp ((T.slots 1).map ψ) (SystemOp.ofModule T ((slotObjects hF.keepsLifts).map
      (hten.toValue (M.word.obj V) (J.obj a)) ≫ i₀.hom.app _)) = (SystemOp.ofModule T (x.action
        (hF.isStronglyCocartesian_value ((v V).action a) (m := i.app _) (hi _)).toIsHomLift)).map
          (γ.hom.app ((A V).obj a) ≫ S₀.map ((β V).hom.app a)) := by
    refine (SystemOp.ofModule_comp ψ _).symm.trans ((congrArg (SystemOp.ofModule T)
      (labelledHom_ext ?_)).trans (SystemOp.ofModule_map T _ _))
    exact comp_comp_eq ((F.map_comp _ _).symm.trans ((congrArg F.map (he V a).2.2).trans
      (F.map_comp _ _))) ((congrArg BaseChange.Hom.total
        (i₀.hom.naturality ((β V).hom.app a))).trans ((congrArg (· ≫ _) (h₀ _)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((T.module 1).map_comp _ _).symm))))
  exact eqToHom_tensor_comp _ (eq_comp_inv_of_tensor (s := γ.app _) (t := S₀.mapIso ((β V).app a))
    ((x.isValue _).square (hv V (J.obj a)) x.isUniversalArrow_colourOp x.isUniversalArrow_moduleOp _
      hα hβ hγ))

variable {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
  (ρ : ColoursQCoh hm (localSystemsWithTuples X W (Labels.{u} 0)) ⥤ 𝒮) [ρ.Monoidal]
  {S' : 𝒦 ⥤ 𝒮} (γ : S' ≅ S ⋙ ρ)

include hc hP hD hD' hD₀ v₀ γ in
/-- **Restrictions of values of colours are linear.** -/
theorem exists_isLinearOver_map_labelValue :
    ∃ w : ∀ V, A V ⋙ S' ≅ S' ⋙ tensorLeft ((systemRestrict hm X W 0 ⋙ ρ).obj V),
      IsLinearOver (systemRestrict hm X W 0 ⋙ ρ) S' w ∧
        ∀ V, hF.IsLabelValue hi (v V) γ rfl (w V) := by
  obtain ⟨w, hw, hv⟩ := exists_isLinearOver_labelValue hc T hF hD hD' hi hP v hD₀ v₀
  let w₁ (V) : A V ⋙ S ⋙ ρ ≅ (S ⋙ ρ) ⋙ tensorLeft ((systemRestrict hm X W 0 ⋙ ρ).obj V) :=
    Functor.isoWhiskerRight (w V) ρ ≪≫ Functor.isoWhiskerLeft S
      (Functor.Monoidal.commTensorLeft ρ ((systemRestrict hm X W 0).obj V)).symm
  let w' (V) : A V ⋙ S' ≅ S' ⋙ tensorLeft ((systemRestrict hm X W 0 ⋙ ρ).obj V) :=
    Functor.isoWhiskerLeft (A V) γ ≪≫ w₁ V ≪≫ Functor.isoWhiskerRight γ.symm (tensorLeft _)
  refine ⟨w', (hw.comp_monoidal ρ (w₁ := w₁) fun _ _ => rfl).of_iso γ fun _ _ => rfl,
    fun V a => ?_⟩
  rw [hv, eqToHom_refl, id_tensorHom]
  exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (γ.inv_hom_id_app _)).trans
    (Category.comp_id _))).symm

end SatakeTheory.MainEquivalence
