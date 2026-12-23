/-
Small bimodule models of module categories over an enveloping category.
-/
import Canon.Lemmas.TensorCat.KongZheng.EnvelopingModule
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.CentreProduct
import Canon.Lemmas.TensorCat.KongZheng.PairBimodule
import Canon.Lemmas.TensorCat.KongZheng.TransportAction
import Canon.Lemmas.TensorCat.KongZheng.UniverseLift
import Canon.Lemmas.CategoryTheory.MonoidalMopMap
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.TensorCat.SmallModuleModel
import Canon.TensorCat.BimoduleEquivalent
import Canon.TensorCat.ModuleEquivalent

/-!
# Module categories over an enveloping category as small bimodule categories

Let `C` and `D` be small finite tensor categories and let `A` be presented as the product of
their copies, the second one reversed.

* `TensorCat.FinBimodCat.isEquivalent_of_isModuleEquivalent`: bimodule categories whose copies
  are equivalent module categories over `A` are equivalent.
* `TensorCat.exists_bimodule_model`: every finite semisimple module category over `A` is
  equivalent to the copy of a bimodule category.
-/

universe w v u

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k}

attribute [local instance] FinBimodCat.pairAction

namespace FinBimodCat

variable {M N : FinBimodCat k C D}

attribute [local instance] uliftCategory in
/-- A functor of the copies that commutes with the pairs acts on the small categories. -/
@[reducible]
def downLeftLinear (F : M.ulift.carrier ⥤ N.ulift.carrier)
    [F.LeftLinear (C.ulift.carrier × D.ulift.mop.carrier)] :
    letI := BimoduleCategory.prodAction C.carrier D.carrier M.carrier
    letI := BimoduleCategory.prodAction C.carrier D.carrier N.carrier
    (ULift.upFunctor.{v, v, v + 1} ⋙ F ⋙ ULift.downFunctor.{v, v, v + 1}).LeftLinear
      (C.carrier × D.carrierᴹᵒᵖ) :=
  letI := BimoduleCategory.prodAction C.carrier D.carrier M.carrier
  letI := BimoduleCategory.prodAction C.carrier D.carrier N.carrier
  let up := C.uliftUp.prod D.uliftUp.mopLift
  leftLinearOfLineator _
    (fun x m =>
      { hom := δₗ F (C := C.ulift.carrier × D.ulift.mop.carrier) (up.obj x) ⟨m⟩
        inv := μₗ F (C := C.ulift.carrier × D.ulift.mop.carrier) (up.obj x) ⟨m⟩
        hom_inv_id :=
          Functor.LeftLinear.δₗ_comp_μₗ F (C := C.ulift.carrier × D.ulift.mop.carrier) _ _
        inv_hom_id :=
          Functor.LeftLinear.μₗ_comp_δₗ F (C := C.ulift.carrier × D.ulift.mop.carrier) _ _ })
    (fun f m => δₗ_naturality_left F (C := C.ulift.carrier × D.ulift.mop.carrier) (up.map f) ⟨m⟩)
    (fun x _ _ g => δₗ_naturality_right F (C := C.ulift.carrier × D.ulift.mop.carrier) (up.obj x) g)
    (fun x x' m => δₗ_associativity F (C := C.ulift.carrier × D.ulift.mop.carrier) (up.obj x)
      (up.obj x') ⟨m⟩)
    (fun m => δₗ_unitality_hom F (C := C.ulift.carrier × D.ulift.mop.carrier) ⟨m⟩)

open BimoduleCategory in
/-- An equivalence linear over `C × Dᴹᵒᵖ` gives an equivalence of bimodule categories. -/
theorem isEquivalent_of_prodLinear (G : M.carrier ⥤ N.carrier) [G.Additive] [G.Linear k]
    [G.IsEquivalence]
    (h : letI := prodAction C.carrier D.carrier M.carrier
      letI := prodAction C.carrier D.carrier N.carrier
      G.LeftLinear (C.carrier × D.carrierᴹᵒᵖ)) : M.IsEquivalent N := by
  let _ := prodAction C.carrier D.carrier M.carrier
  let _ := prodAction C.carrier D.carrier N.carrier
  let _ := h
  let F : BimoduleFunctor k C.carrier D.carrier M.carrier N.carrier :=
    { toFunctor := G
      leftLinear := leftLinearOfLineator G (leftLineator (D := D.carrier) G)
        (fun f m => leftLineator_natural_left G f m)
        (fun c _ _ g => leftLineator_natural G c g)
        (leftLineator_associativity G) (leftLineator_unitality G)
      rightLinear := rightLinearOfLineator G (rightLineator (C := C.carrier) G)
        (fun m _ _ g => rightLineator_natural_right G m g)
        (fun g d => rightLineator_natural G g d)
        (rightLineator_associativity G) (rightLineator_unitality G)
      isRightExactLinear := ⟨inferInstance, inferInstance, ⟨fun _ _ _ => inferInstance⟩⟩
      middle := fun c m d => lineator_middle G c m d }
  exact ⟨F, ‹G.IsEquivalence›⟩

variable {A : FinTensorCat.{w, v, v + 1} k} (P : FinTensorCat.Product C.ulift D.ulift.mop A)

attribute [local instance] uliftCategory in
/-- Bimodule categories whose copies are equivalent module categories over the enveloping
category, with actions restricting to the two actions, are equivalent. -/
theorem isEquivalent_of_isModuleEquivalent [MonoidalLeftAction A.carrier M.ulift.carrier]
    [MonoidalLeftAction A.carrier N.ulift.carrier]
    (lM : LeftLinearOver P.functor (𝟭 M.ulift.carrier))
    (lN : LeftLinearOver P.functor (𝟭 N.ulift.carrier))
    (h : IsModuleEquivalent k A.carrier M.ulift.carrier N.ulift.carrier) :
    M.IsEquivalent N := by
  obtain ⟨F, hF, hFa, hFl, hFe⟩ := h
  let _ := lM.restrictLeftLinear lN F
  let G : M.carrier ⥤ N.carrier :=
    ULift.upFunctor.{v, v, v + 1} ⋙ F ⋙ ULift.downFunctor.{v, v, v + 1}
  have : G.Additive := ⟨fun {X Y f g} => F.map_add (X := ⟨X⟩) (Y := ⟨Y⟩) (f := f) (g := g)⟩
  have : G.Linear k :=
    ⟨fun {X Y} f r => F.map_smul (X := ⟨X⟩) (Y := ⟨Y⟩) r f⟩
  have h₁ : (ULift.upFunctor.{v, v, v + 1} (C := M.carrier)).IsEquivalence :=
    (ULift.equivalence.{v, v, v + 1} (C := M.carrier)).isEquivalence_functor
  have h₂ : (ULift.downFunctor.{v, v, v + 1} (C := N.carrier)).IsEquivalence :=
    (ULift.equivalence.{v, v, v + 1} (C := N.carrier)).isEquivalence_inverse
  have : G.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁
      (@Functor.isEquivalence_trans _ _ _ _ _ _ F (ULift.downFunctor.{v, v, v + 1} (C := N.carrier))
        hFe h₂)
  exact isEquivalent_of_prodLinear G (downLeftLinear F)

end FinBimodCat

section Model

variable (k) in
/-- A functor out of a semisimple category whose composite with a faithful linear functor is
linear is right exact linear. -/
theorem isRightExactLinear_of_comp_faithful {Y : Type v} [Category.{v} Y] [Preadditive Y]
    [Linear k Y] [IsLocallyFinite k Y] [IsSemisimple Y] {M₀ : Type v} [Category.{v} M₀]
    [Preadditive M₀] [Linear k M₀] [IsLocallyFinite k M₀] {Z : Type u} [Category.{v} Z]
    [Preadditive Z] [Linear k Z] (H : Y ⥤ M₀) (F : M₀ ⥤ Z) [F.Faithful] [F.Additive]
    [F.Linear k] (H' : Y ⥤ Z) [H'.Additive] [H'.Linear k] (e : H ⋙ F ≅ H') :
    IsRightExactLinear k H := by
  have : (H ⋙ F).Additive := Functor.additive_of_iso e.symm
  have : (H ⋙ F).Linear k := Functor.linear_of_iso k e.symm
  have hA : H.Additive := ⟨fun {X Z f g} => F.map_injective (by
    rw [F.map_add]
    exact (H ⋙ F).map_add)⟩
  have hL : H.Linear k := ⟨fun {X Z} f r => F.map_injective (by
    rw [F.map_smul]
    exact (H ⋙ F).map_smul r f)⟩
  exact ⟨hA, hL, preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k H⟩

variable {A : FinTensorCat.{w, v, v + 1} k} (P : FinTensorCat.Product C.ulift D.ulift.mop A)

/-- The comultiplication of the presentation on the small categories is that of the
presentation. -/
theorem δ_smallFunctor (x y : C.carrier × D.carrierᴹᵒᵖ) :
    Functor.OplaxMonoidal.δ P.smallFunctor x y =
      Functor.OplaxMonoidal.δ P.functor ((C.uliftUp.prod (FinTensorCat.Product.mopUp D)).obj x)
        ((C.uliftUp.prod (FinTensorCat.Product.mopUp D)).obj y) := by
  change P.functor.map _ ≫ _ = _
  change P.functor.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- The counit of the presentation on the small categories is that of the presentation. -/
theorem η_smallFunctor :
    Functor.OplaxMonoidal.η P.smallFunctor = Functor.OplaxMonoidal.η P.functor := by
  change P.functor.map _ ≫ _ = _
  change P.functor.map (𝟙 _) ≫ _ = _
  rw [CategoryTheory.Functor.map_id]
  exact Category.id_comp _

attribute [local instance] uliftCategory in
/-- Every finite semisimple module category over the enveloping category of two semisimple
small finite tensor categories is equivalent to the copy of a small bimodule category, with an
action that restricts to the two actions. -/
theorem exists_bimodule_model [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    (N : Type u) [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A.carrier N]
    [ActionLinear k A.carrier N] (hfin : IsFiniteAbelian k N) (hss : IsSemisimple N) :
    ∃ (M : FinBimodCat k C D) (_ : MonoidalLeftAction A.carrier M.ulift.carrier),
      IsSemisimple M.carrier ∧ ActionLinear k A.carrier M.ulift.carrier ∧
        Nonempty (LeftLinearOver P.functor (𝟭 M.ulift.carrier)) ∧
          IsModuleEquivalent k A.carrier M.ulift.carrier N := by
  let K : C.carrier × D.carrierᴹᵒᵖ ⥤ A.carrier := P.smallFunctor
  let : K.Monoidal := P.smallFunctorMonoidal
  have hss' : IsSemisimple (RestrictAlong K N) := hss
  have hfin' : IsFiniteAbelian k (RestrictAlong K N) := hfin
  obtain ⟨M₀, _, _, _, hact, F, hF, hFa, hFl, hFe⟩ :=
    exists_small_moduleCategory k (C₀ := C.carrier × D.carrierᴹᵒᵖ)
      (RestrictAlong K N) hss' hfin'
  let lF : LeftLinearOver K (show M₀ ⥤ N from F) :=
    { iso := fun x m => (Functor.LeftLinear.μₗIso F x m).symm
      naturality_left := fun f m => δₗ_naturality_left F f m
      naturality_right := fun x _ _ g => δₗ_naturality_right F x g
      associativity := fun x x' m => δₗ_associativity F x x' m
      unitality := fun m => δₗ_unitality_hom F (C := C.carrier × D.carrierᴹᵒᵖ) m }
  let F' : M₀ ⥤ N := F
  have : F'.Additive := hFa
  have : F'.Linear k := hFl
  have : F'.IsEquivalence := hFe
  let e := F'.asEquivalence
  have hfin₀ : IsFiniteAbelian k M₀ :=
    haveI : e.functor.Additive := hFa
    haveI : e.functor.Linear k := hFl
    haveI : e.symm.functor.Additive := e.inverse_additive
    haveI : e.symm.functor.Linear k := e.inverseLinear k
    IsFiniteAbelian.of_equivalence k e.symm
  have hss₀ : IsSemisimple M₀ := (isSemisimple_congr e).2 hss
  let _ := BimoduleCategory.ofPairLeftAction C.carrier D.carrier M₀
  let _ := BimoduleCategory.ofPairRightAction C.carrier D.carrier M₀
  let _ := BimoduleCategory.ofPairAction C.carrier D.carrier M₀
  have hP := P.isDeligneTensorProduct.isRightExactBilinear
  have hadd (a : A.carrier) : (MonoidalLeftAction.actionLeft N a).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
  have hlin (a : A.carrier) : (MonoidalLeftAction.actionLeft N a).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.actionHomRight_smul r a f⟩
  have hadd' (n : N) : (MonoidalLeftAction.actionRight A.carrier n).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
  have hlin' (n : N) : (MonoidalLeftAction.actionRight A.carrier n).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft r f n⟩
  let : Preadditive D.ulift.carrierᴹᵒᵖ := mopPreadditiveStructure D.ulift.carrier
  let : Linear k D.ulift.carrierᴹᵒᵖ := mopLinearStructure D.ulift.carrier k
  have hl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C.carrier M₀) := by
    refine ⟨fun c => ?_, fun m => ?_⟩
    · let H' : M₀ ⥤ N := F' ⋙ MonoidalLeftAction.actionLeft N (K.obj (c, 𝟙_ D.carrierᴹᵒᵖ))
      have : H'.Additive := inferInstance
      have : H'.Linear k := inferInstance
      exact isRightExactLinear_of_comp_faithful k _ F' H'
        (NatIso.ofComponents (fun m => lF.iso (c, 𝟙_ D.carrierᴹᵒᵖ) m)
          (fun g => lF.naturality_right _ g))
    · have h₁ := hP.2 (MonoidalOpposite.mop (D.uliftUp.obj (𝟙_ D.carrier)))
      have := h₁.1
      have := h₁.2.1
      let H' : C.carrier ⥤ N :=
        C.uliftUp ⋙ (Functor.curry.obj P.functor).flip.obj
          (MonoidalOpposite.mop (D.uliftUp.obj (𝟙_ D.carrier))) ⋙
            MonoidalLeftAction.actionRight A.carrier (F'.obj m)
      have : H'.Additive := inferInstance
      have : H'.Linear k := inferInstance
      exact isRightExactLinear_of_comp_faithful k _ F' H'
        (NatIso.ofComponents (fun c => lF.iso (c, 𝟙_ D.carrierᴹᵒᵖ) m)
          (fun f => lF.naturality_left _ m))
  have hr : IsRightExactBilinear k (MonoidalRightAction.curriedAction D.carrier M₀) := by
    refine ⟨fun d => ?_, fun m => ?_⟩
    · let H' : M₀ ⥤ N := F' ⋙ MonoidalLeftAction.actionLeft N (K.obj (𝟙_ C.carrier, mop d))
      have : H'.Additive := inferInstance
      have : H'.Linear k := inferInstance
      exact isRightExactLinear_of_comp_faithful k _ F' H'
        (NatIso.ofComponents (fun m => lF.iso (𝟙_ C.carrier, mop d) m)
          (fun g => lF.naturality_right _ g))
    · have h₁ := hP.1 (C.uliftUp.obj (𝟙_ C.carrier))
      let Q : D.ulift.carrierᴹᵒᵖ ⥤ A.carrier :=
        (Functor.curry.obj P.functor).obj (C.uliftUp.obj (𝟙_ C.carrier))
      have : Q.Additive := h₁.1
      have : Q.Linear k := h₁.2.1
      have : (mopFunctor D.ulift.carrier).Additive := mopFunctor_additive _
      have : (mopFunctor D.ulift.carrier).Linear k := mopFunctor_linear _ k
      let H' : D.carrier ⥤ N :=
        D.uliftUp ⋙ mopFunctor D.ulift.carrier ⋙ Q ⋙
          MonoidalLeftAction.actionRight A.carrier (F'.obj m)
      have : H'.Additive := inferInstance
      have : H'.Linear k := inferInstance
      exact isRightExactLinear_of_comp_faithful k _ F' H'
        (NatIso.ofComponents (fun d => lF.iso (𝟙_ C.carrier, mop d) m)
          (fun f => lF.naturality_left _ m))
  let M : FinBimodCat k C D :=
    { carrier := M₀, isFiniteAbelian := hfin₀, leftAction_bilinear := hl,
      rightAction_bilinear := hr }
  let G : M.ulift.carrier ⥤ N := ULift.downFunctor.{v, v, v + 1} (C := M₀) ⋙ F'
  let l₀ := BimoduleCategory.ofPairLinearOver C.carrier D.carrier M₀
  let prod₀ := BimoduleCategory.prodAction C.carrier D.carrier M₀
  let l₁ : @LeftLinearOver (C.carrier × D.carrierᴹᵒᵖ) _ _ A.carrier _ _ M₀ _ N _ prod₀
      inferInstance (𝟭 _ ⋙ K) _ (𝟭 M₀ ⋙ F') :=
    @LeftLinearOver.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (𝟭 _) _ K _ (𝟭 M₀) F' prod₀ hact _ l₀ lF
  have hδ : ∀ x y, Functor.OplaxMonoidal.δ K x y = _ := δ_smallFunctor P
  have hη : Functor.OplaxMonoidal.η K = _ := η_smallFunctor P
  let lG : LeftLinearOver P.functor G :=
    { iso := fun x m => l₁.iso (x.1.down, mop x.2.unmop.down) m.down
      naturality_left := fun {x x'} f m =>
        l₁.naturality_left ((f.1, f.2.unmop.mop) :
          ((x.1.down, mop x.2.unmop.down) : C.carrier × D.carrierᴹᵒᵖ) ⟶
            (x'.1.down, mop x'.2.unmop.down)) m.down
      naturality_right := fun x _ _ g => l₁.naturality_right (x.1.down, mop x.2.unmop.down) g
      associativity := fun x x' m => by
        have h := l₁.associativity (x.1.down, mop x.2.unmop.down)
          (x'.1.down, mop x'.2.unmop.down) m.down
        rw [Functor.OplaxMonoidal.comp_δ, hδ] at h
        simp only [prodMonoidal_tensorObj, Functor.comp_obj, Functor.id_obj,
          Functor.OplaxMonoidal.id_δ, prod_id, Bifunctor.map_id, Functor.comp_map,
          Functor.id_map] at h
        erw [Category.id_comp] at h
        exact h
      unitality := fun m => by
        have h := l₁.unitality m.down
        rw [Functor.OplaxMonoidal.comp_η, hη] at h
        simp only [prodMonoidal_tensorUnit, Functor.comp_obj, Functor.id_obj,
          Functor.OplaxMonoidal.id_η, prod_id, Bifunctor.map_id, Functor.comp_map,
          Functor.id_map] at h
        erw [Category.id_comp] at h
        exact h }
  have : G.Additive := ⟨fun {X Y f g} => F'.map_add (X := X.down) (Y := Y.down) (f := f) (g := g)⟩
  have : G.Linear k := ⟨fun {X Y} f r => F'.map_smul (X := X.down) (Y := Y.down) r f⟩
  have hG : G.IsEquivalence :=
    @Functor.isEquivalence_trans _ _ _ _ _ _ _ F'
      (ULift.equivalence.{v, v, v + 1} (C := M₀)).isEquivalence_inverse hFe
  refine ⟨M, transportAction G, hss₀, actionLinear_transportAction G,
    ⟨transportLinearOver G lG⟩, ?_⟩
  let _ := transportAction G (A := A.carrier)
  exact ⟨G, transportLeftLinear G, inferInstance, inferInstance, hG⟩

end Model

end TensorCat
