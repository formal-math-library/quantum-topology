/-
Models in a given extension, and the class of crossed extensions that gluing data determine.
-/
import Canon.Lemmas.TensorCat.GCentre.FusionAnchor
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyFrame
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.TwistedCrossed

/-!
# The class of crossed extensions of gluing data

* `TensorCat.GradedExtension.CentralStructure.crossedClass`: the class of crossed extensions of a
  central structure, with `crossedClass_centralStructure`.
* `TensorCat.ModuleGluingData.ModelIn D κ`: frames of the modules of `D` in an extension with
  central structure `κ`, with comparisons of its products that give its associativity.
* `TensorCat.ModuleGluingData.ModelIn.exists_carriesCentral`: an equivalence between two
  extensions with models of the same data.
* `TensorCat.ModuleGluingData.crossedClass_eq_of_modelIn`: two extensions with models of the same
  data have the same class.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

namespace GradedExtension

variable {E E' : GradedExtension C G}

namespace CentralStructure

/-- Central structures that pass the objects of `C` alike are equal. -/
theorem ext_of_move {κ κ' : E.CentralStructure}
    (h : ∀ b X, (κ.move b X).hom = (κ'.move b X).hom) : κ = κ' := by
  have hb : ∀ (X U : E.total.carrier) (hU : E.grading.component 1 U),
      (κ.σ X).β U hU = (κ'.σ X).β U hU := fun X U hU => by
    have := E.ι_isEquivalence
    let b := E.ι.objPreimage ⟨U, hU⟩
    let i : E.incl.obj b ≅ U :=
      (E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso ⟨U, hU⟩)
    have hi : ((κ.σ X).β _ (E.incl_obj_mem b)).hom = ((κ'.σ X).β _ (E.incl_obj_mem b)).hom := by
      have h' : ((κ.σ X).β _ (E.incl_obj_mem b)).symm = ((κ'.σ X).β _ (E.incl_obj_mem b)).symm :=
        Iso.ext (h b X)
      exact congrArg (fun e : E.incl.obj b ⊗ X ≅ X ⊗ E.incl.obj b => e.inv) h'
    apply Iso.ext
    rw [← cancel_epi (X ◁ i.hom)]
    erw [(κ.σ X).naturality (E.incl_obj_mem b) hU i.hom,
      (κ'.σ X).naturality (E.incl_obj_mem b) hU i.hom, hi]
  obtain ⟨σ, _, _, _⟩ := κ
  obtain ⟨σ', _, _, _⟩ := κ'
  obtain rfl : σ = σ' := funext fun X => by
    have hX := hb X
    simp only at hX
    generalize σ X = r, σ' X = r' at hX
    obtain ⟨β, _, _⟩ := r
    obtain ⟨β', _, _⟩ := r'
    obtain rfl : β = β' := funext fun U => funext fun hU => hX U hU
    rfl
  rfl

variable [IsAlgClosed k]

/-- The class of crossed extensions of a central structure. -/
def crossedClass (κ : E.CentralStructure) :
    Quot (BraidedGCrossedExtension.IsEquivalent (k := k) (G := G) (C := C.carrier)) :=
  haveI := E.isFusion
  haveI := IsFusion.isIdempotentComplete (C := E.total.carrier) k
  Quot.mk _ (κ.crossedExtension (Grading.nonempty_anchor_of_isFaithful k E.grading E.isFaithful).some)

/-- Central structures related by an equivalence have the same class. -/
theorem crossedClass_eq (e : TwistedEquiv (fun _ _ _ => (1 : kˣ)) E E')
    {κ : E.CentralStructure} {κ' : E'.CentralStructure}
    (hc : e.CarriesCentral κ κ') : κ.crossedClass = κ'.crossedClass :=
  haveI := E.isFusion
  haveI := E'.isFusion
  haveI := IsFusion.isIdempotentComplete (C := E.total.carrier) k
  haveI := IsFusion.isIdempotentComplete (C := E'.total.carrier) k
  Quot.sound ((BraidedGCrossedExtension.isEquivalent_iff_exists_twistedEquiv
    (Grading.nonempty_anchor_of_isFaithful k E'.grading E'.isFaithful).some).2
      ⟨_, @carriesCentral_crossedExtension k _ C _ G _ _ E E' κ κ' _ _ _ _ e hc⟩)

end CentralStructure

end GradedExtension

/-- The class of the central structure of a crossed extension is that of the extension. -/
theorem BraidedGCrossedExtension.crossedClass_centralStructure [IsAlgClosed k] (X : BraidedGCrossedExtension k G C.carrier) :
    X.centralStructure.crossedClass = Quot.mk _ X := by
  have := IsFusion.isIdempotentComplete (C := X.total.carrier) k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := X.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := X.total.carrier)
  refine Quot.sound ?_
  let κ := X.centralStructure
  let a := (Grading.nonempty_anchor_of_isFaithful k X.gradedExtension.grading
    X.gradedExtension.isFaithful).some
  let t : BraidedGCrossed.Tensorator (fun _ _ _ => (1 : kˣ))
      (κ.crossedExtension a).total.crossed X.total.crossed :=
    { functor := 𝟭 X.gradedExtension.total.carrier
      additive := Functor.instAdditiveId
      linear := Functor.instLinearId
      isEquivalence := inferInstanceAs (𝟭 X.total.carrier).IsEquivalence
      map_component := fun _ _ h => h
      tensorIso := fun _ _ => Iso.refl _
      tensorIso_naturality := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      tensorIso_assoc := fun {_ _ _ A B D} _ _ _ => by
        change 𝟙 (A ⊗ B) ▷ D ≫ 𝟙 _ ≫ ((((1 : kˣ) : k)) • (α_ A B D).hom : _ ⟶ _) =
          (α_ A B D).hom ≫ A ◁ 𝟙 (B ⊗ D) ≫ 𝟙 _
        simp }
  refine BraidedGCrossedExtension.isEquivalent_of_tensorator t (fun _ _ _ => rfl)
    (fun U hU Y => ?_) a (Functor.rightUnitor _) (fun b b' => ?_)
  · change ((κ.crossed a).trivialBraiding U hU Y).hom ≫ 𝟙 _ =
      𝟙 _ ≫ (X.total.crossed.trivialBraiding U hU Y).hom
    erw [Category.comp_id, Category.id_comp, κ.crossed_trivialBraiding a]
    rfl
  · change 𝟙 _ ≫ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
    erw [Category.id_comp, Category.comp_id, MonoidalCategory.id_tensorHom_id]
    exact (Category.id_comp _).symm

namespace ModuleGluingData

open GradedExtension

variable [IsSemisimple C.carrier] {E : GradedExtension C G}

/-- A model of gluing data in an extension with given central structure. -/
structure ModelIn (D : ModuleGluingData C G) (κ : E.CentralStructure) where
  /-- The inclusion of the module category of `g`. -/
  comp (g : G) : (D.module g).revBimod ⟶ E.toBimod
  /-- It is full. -/
  comp_full (g : G) : (intoTotal (comp g)).Full
  /-- It is faithful. -/
  comp_faithful (g : G) : (intoTotal (comp g)).Faithful
  /-- Its essential image is the component. -/
  comp_essImage (g : G) (x : E.total.carrier) :
    E.grading.component g x ↔ (intoTotal (comp g)).essImage x
  /-- It is a frame. -/
  isFrame (g : G) : κ.IsFrame (comp g)
  /-- The products are the tensor products. -/
  comparison {g h f : G} (e : g * h = f) :
    Comparison (D.product e) (comp g) (comp h) (comp f)
  /-- The associativity isomorphisms are the associator. -/
  assocMap_eq {g h l gh hl m : G} (p : g * h = gh) (q : h * l = hl) (p' : gh * l = m)
      (q' : g * hl = m) (a : (D.module g).revBimod.carrier) (b : (D.module h).revBimod.carrier)
      (c : (D.module l).revBimod.carrier) :
    haveI := comp_full m
    haveI := comp_faithful m
    (Comparison.assocMap (comparison p) (comparison p') (comparison q)
      (comparison q') a b c).hom = ((D.assoc p q p' q').iso a b c).hom

variable {D : ModuleGluingData C G} {κ : E.CentralStructure}

/-- The model of a model in an extension. -/
abbrev ModelIn.toModel (m : D.ModelIn κ) : D.Model where
  extension := E
  comp := m.comp
  comp_full := m.comp_full
  comp_faithful := m.comp_faithful
  comp_essImage := m.comp_essImage
  comparison e := m.comparison e
  assocMap_eq := m.assocMap_eq

/-- The central structure of the model is the given one. -/
theorem ModelIn.central_toModel (m : D.ModelIn κ) : m.toModel.central = κ := by
  refine CentralStructure.ext_of_move fun b X => ?_
  obtain ⟨hp⟩ : Nonempty (tensorLeft (E.incl.obj b)).Additive := ⟨inferInstance⟩
  refine m.toModel.isCover.hom_ext (tensorLeft (E.incl.obj b)) fun g u f => ?_
  change E.incl.obj b ◁ f ≫ _ = E.incl.obj b ◁ f ≫ _
  rw [m.toModel.central.move_naturality_right, κ.move_naturality_right]
  congr 1
  exact (cancel_epi (leftLineator (m.comp g) b u)).1
    ((m.toModel.isFrame_comp g u b).symm.trans (m.isFrame g u b))

/-- A model is one in its extension with its central structure. -/
def Model.toModelIn (P : D.Model) : D.ModelIn P.central :=
  { P with isFrame := P.isFrame_comp, comparison := fun e => P.comparison e }

variable [IsAlgClosed k] [Finite G]

omit [IsAlgClosed k] in
/-- Extensions with models of the same data are related by an equivalence that carries one
central structure to the other. -/
theorem ModelIn.exists_carriesCentral {E' : GradedExtension C G} {κ' : E'.CentralStructure}
    (m : D.ModelIn κ) (m' : D.ModelIn κ') :
    ∃ e : TwistedEquiv (fun _ _ _ => (1 : kˣ)) E E', e.CarriesCentral κ κ' := by
  rw [← m.central_toModel, ← m'.central_toModel]
  obtain ⟨e, -, hc, -⟩ := Model.exists_twistedEquiv m.toModel m'.toModel
    (Φ := fun g => 𝟙 _) (ω := fun _ _ _ => 1)
    (fun g => inferInstanceAs (𝟭 (D.module g).revBimod.carrier).IsEquivalence)
    (fun g => fun _ _ => rfl)
    (fun _ _ _ => Iso.refl _) (fun p => (D.product p).isInducedIso_refl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun p q p' q' u v x => by
      rw [Units.val_one, one_smul]
      change 𝟙 _ ≫ ((D.product p').functor.functor.map (𝟙 _)).app _ ≫ _ =
        _ ≫ 𝟙 _ ≫ ((D.product q').functor.functor.obj _).map (𝟙 _)
      simp
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact ⟨e, hc⟩

/-- Extensions with models of the same data have the same class. -/
theorem crossedClass_eq_of_modelIn {E' : GradedExtension C G} {κ' : E'.CentralStructure}
    (m : D.ModelIn κ) (m' : D.ModelIn κ') : κ.crossedClass = κ'.crossedClass := by
  obtain ⟨e, hc⟩ := m.exists_carriesCentral m'
  exact CentralStructure.crossedClass_eq e hc

end ModuleGluingData

end TensorCat

end
