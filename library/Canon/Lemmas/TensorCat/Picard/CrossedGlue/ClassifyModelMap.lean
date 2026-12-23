/-
Models of gluing data carried along an equivalence of extensions with central structures.
-/
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartMap
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.ClassifyModel

/-!
# Models and equivalences

An equivalence of extensions with trivial twist that carries the central structures to each other
is monoidal and fixes `C`, hence a functor of bimodule categories.  It carries frames to frames
and comparisons to comparisons with the same associativity isomorphisms.

* `TensorCat.GradedExtension.CentralStructure.IsFrame.comp_inclBimod`: frames go to frames.
* `TensorCat.ModuleGluingData.ModelIn.nonempty_map`: a model in one extension gives one in the
  other.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxMonoidal

universe w t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G]

namespace GradedExtension.CentralStructure

variable {E E' : GradedExtension C G} {κ : E.CentralStructure} {κ' : E'.CentralStructure}

/-- A monoidal functor fixing `C` that carries the passing of the objects of `C` to the same
carries frames to frames. -/
theorem IsFrame.comp_inclBimod {M : SemisimpleModuleCat k C} {q : M.revBimod ⟶ E.toBimod}
    (hq : κ.IsFrame q) (F : E.total.carrier ⥤ E'.total.carrier) [F.Monoidal]
    (hF : IsRightExactLinear k F) (α : E.incl ⋙ F ≅ E'.incl) [NatTrans.IsMonoidal α.hom]
    (h : ∀ b x, F.map (κ.move b x).hom ≫ δ F x (E.incl.obj b) ≫ F.obj x ◁ α.hom.app b =
      δ F (E.incl.obj b) x ≫ α.hom.app b ▷ F.obj x ≫ (κ'.move b (F.obj x)).hom) :
    κ'.IsFrame (q ≫ inclBimod F hF α) := fun m b => by
  change F.map (rightLineator q m b) ≫ δ F _ (E.incl.obj b) ≫ _ ◁ α.hom.app b =
    (F.map (leftLineator q b m) ≫ δ F (E.incl.obj b) _ ≫ α.hom.app b ▷ _) ≫
      (κ'.move b (F.obj ((intoTotal q).obj m))).hom
  rw [hq m b]
  refine (congrArg (· ≫ δ F _ _ ≫ _ ◁ α.hom.app b) (F.map_comp _ _)).trans ?_
  erw [Category.assoc, Category.assoc, h]
  simp only [Category.assoc]
  rfl

end GradedExtension.CentralStructure

namespace ModuleGluingData.ModelIn

open GradedExtension

variable [IsSemisimple C.carrier] [IsAlgClosed k]

/-- **An equivalence carrying the central structures to each other carries models to models.** -/
theorem nonempty_map {E E' : GradedExtension C G} {κ : E.CentralStructure}
    {κ' : E'.CentralStructure} (e : TwistedEquiv (fun _ _ _ => (1 : kˣ)) E E')
    (hc : e.CarriesCentral κ κ') {D : ModuleGluingData C G} (m : D.ModelIn κ) :
    Nonempty (D.ModelIn κ') := by
  have := E.isFusion
  have := E'.isFusion
  have := IsFusion.isIdempotentComplete (C := E.total.carrier) k
  have := IsFusion.isIdempotentComplete (C := E'.total.carrier) k
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E'.total.carrier)
  let a := (Grading.nonempty_anchor_of_isFaithful k E.grading E.isFaithful).some
  let a' := (Grading.nonempty_anchor_of_isFaithful k E'.grading E'.isFaithful).some
  let X := κ.crossedExtension a
  let Y := κ'.crossedExtension a'
  let t := TwistedEquiv.crossedTensorator (X := X) (Y := Y) e
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := Y.total.carrier)
  let θ : (X.emb ⋙ (X.total.crossed.grading.component 1).ι) ⋙ t.functor ≅
      Y.emb ⋙ (Y.total.crossed.grading.component 1).ι := e.inclIso
  let hm := t.monoidal (fun _ _ _ => rfl) (t.unitIso θ) (t.unitIso_tensor e.inclIso_tensor)
  have hα := t.isMonoidal_of_inclusion (θ := θ) (fun _ _ _ => rfl) e.inclIso_tensor
  let _ : e.functor.Monoidal := hm
  have : NatTrans.IsMonoidal e.inclIso.hom := hα
  have := e.isEquivalence
  let T : E.toBimod ⟶ E'.toBimod := inclBimod e.functor e.isRightExactLinear e.inclIso
  have hfull : ∀ g, (intoTotal (m.comp g ≫ T)).Full := fun g => by
    have := m.comp_full g
    change (intoTotal (m.comp g) ⋙ e.functor).Full
    infer_instance
  have hfaith : ∀ g, (intoTotal (m.comp g ≫ T)).Faithful := fun g => by
    have := m.comp_faithful g
    change (intoTotal (m.comp g) ⋙ e.functor).Faithful
    infer_instance
  have hmove : ∀ b x, e.functor.map (κ.move b x).hom ≫ δ e.functor x (E.incl.obj b) ≫
      e.functor.obj x ◁ e.inclIso.hom.app b = δ e.functor (E.incl.obj b) x ≫
        e.inclIso.hom.app b ▷ e.functor.obj x ≫ (κ'.move b (e.functor.obj x)).hom := fun b x => by
    have h : (e.tensorIso x (E.incl.obj b)).inv ≫ ((κ'.σ (e.functor.obj x)).β _
          (e.map_component 1 _ (E.incl_obj_mem b))).hom =
        e.functor.map (κ.move b x).inv ≫ (e.tensorIso (E.incl.obj b) x).inv :=
      hc x _ (E.incl_obj_mem b)
    have hn := (κ'.σ (e.functor.obj x)).naturality (e.map_component 1 _ (E.incl_obj_mem b))
      (E'.incl_obj_mem b) (e.inclIso.hom.app b)
    rw [← cancel_mono (κ'.move b (e.functor.obj x)).inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    change e.functor.map (κ.move b x).hom ≫ (e.tensorIso x (E.incl.obj b)).inv ≫ _ =
      (e.tensorIso (E.incl.obj b) x).inv ≫ _
    erw [hn, reassoc_of% h, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  exact ⟨{
    comp := fun g => m.comp g ≫ T
    comp_full := hfull
    comp_faithful := hfaith
    comp_essImage := fun g x => by
      constructor
      · intro hx
        have hy : E'.grading.component g (e.functor.obj (e.functor.objPreimage x)) :=
          GradedFamily.of_iso _ E'.grading.biproduct_mem (e.functor.objObjPreimageIso x).symm hx
        obtain ⟨u, ⟨i⟩⟩ := (m.comp_essImage g _).1
          (component_of_map_mem e.functor e.isRightExactLinear e.map_component hy)
        exact ⟨u, ⟨e.functor.mapIso i ≪≫ e.functor.objObjPreimageIso x⟩⟩
      · rintro ⟨u, ⟨i⟩⟩
        exact GradedFamily.of_iso _ E'.grading.biproduct_mem i
          (e.map_component g _ ((m.comp_essImage g _).2 (Functor.obj_mem_essImage _ u)))
    isFrame := fun g => (m.isFrame g).comp_inclBimod _ _ _ hmove
    comparison := fun p => (m.comparison p).push e.functor e.isRightExactLinear e.inclIso
    assocMap_eq := fun {g h l gh hl f} p q p' q' u v x => by
      have := m.comp_full f
      have := m.comp_faithful f
      have := hfull f
      have := hfaith f
      refine Eq.trans ?_ (m.assocMap_eq p q p' q' u v x)
      exact congrArg (fun A => (BimodClass.AssocIso.iso A u v x).hom)
        (Comparison.assocIso_push e.functor e.isRightExactLinear e.inclIso (m.comparison p)
          (m.comparison p') (m.comparison q) (m.comparison q')) }⟩

end ModuleGluingData.ModelIn

end TensorCat

end
