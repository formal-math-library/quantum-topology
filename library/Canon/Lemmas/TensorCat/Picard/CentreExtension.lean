/-
A transport extends to a realisation on the centre.
-/
import Canon.Lemmas.DrinfeldCenter.Transport
import Canon.Lemmas.TensorCat.DoubleCentralizer.Equivalence
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Comparison
import Canon.Lemmas.TensorCat.KongZheng.Invariance.ProductIso
import Canon.Lemmas.TensorCat.Picard.CentreAutoequivalence
import Canon.Lemmas.TensorCat.Picard.CentreTransportIso

/-!
# A transport extends to a realisation on the centre

A monoidal comparison of the two actions of `C` on a module category `M`, the first of which is
an equivalence, determines a realisation on the whole centre.

* `TensorCat.SemisimpleModuleCat.centreFun`, `TensorCat.SemisimpleModuleCat.pushFun`: the two
  braided functors from the centre of `C` to the centre of the dual category, by the action and
  along the first action;
* `TensorCat.SemisimpleModuleCat.exists_realization`: the extension.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal

open DrinfeldCenter (ofBraided ofReverseBraided forget squareFunctor twistedSquareFunctor)

open KongZheng (centreAct Realization)

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  (M : SemisimpleModuleCat k C)

/-- The action of the centre, into the centre of the dual category. -/
def centreFun :
    DrinfeldCenter C.carrier ⥤ DrinfeldCenter (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  DoubleCentralizer.centerFunctor k C.carrier M.carrier

instance : M.centreFun.Braided :=
  inferInstanceAs (DoubleCentralizer.centerFunctor k C.carrier M.carrier).Braided

variable [M.centrePlus.IsEquivalence]

instance : M.centrePlus.asEquivalence.functor.Monoidal :=
  inferInstanceAs M.centrePlus.Monoidal

/-- The map of centres induced by the first action. -/
def pushFun :
    DrinfeldCenter C.carrier ⥤ DrinfeldCenter (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  CenterTransport.centerFunctor M.centrePlus.asEquivalence

instance : M.pushFun.Braided :=
  inferInstanceAs (CenterTransport.centerFunctor M.centrePlus.asEquivalence).Braided

variable {M}

/-- The half-braiding pushed along the first action, at an image. -/
theorem halfBraiding_pushFun (Y : DrinfeldCenter C.carrier) (d : C.carrier) :
    (DrinfeldCenter.halfBraiding (M.pushFun.obj Y) (M.centrePlus.obj d)).hom =
      μ M.centrePlus ((forget C.carrier).obj Y) d ≫
        M.centrePlus.map (DrinfeldCenter.halfBraiding Y d).hom ≫
          δ M.centrePlus d ((forget C.carrier).obj Y) :=
  CenterTransport.pushIso_functor_obj M.centrePlus.asEquivalence (show Center C.carrier from Y).2 d

omit [M.centrePlus.IsEquivalence] in
/-- The cotensorator of the first action. -/
theorem natTrans_δ_centrePlus_app (x y : C.carrier) (m : M.carrier) :
    (ModuleEnd.natTrans (δ M.centrePlus x y).unmop).app m =
      (β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom := by
  have h : (ModuleEnd.natTrans (μ M.centrePlus x y).unmop).app m ≫
      (ModuleEnd.natTrans (δ M.centrePlus x y).unmop).app m = 𝟙 (y ⊙ₗ x ⊙ₗ m) :=
    congrArg (fun g => (ModuleEnd.natTrans (Quiver.Hom.unmop g)).app m)
      (Functor.Monoidal.μ_δ M.centrePlus x y)
  rw [natTrans_μ_centrePlus_app] at h
  have hi : IsIso ((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m) := by
    have : IsIso ((β_ x y).inv ⊵ₗ m) :=
      inferInstanceAs (IsIso ((MonoidalLeftAction.actionRight C.carrier m).map _))
    infer_instance
  refine (cancel_epi ((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m)).1 (h.trans ?_)
  have key : ((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m) ≫ (β_ x y).hom ⊵ₗ m ≫ (αₗ y x m).hom =
      𝟙 (y ⊙ₗ x ⊙ₗ m) := by
    simp
  exact key.symm

/-- The image of the second embedding is the same by both functors. -/
theorem exists_pushFun_ofReverseBraided_iso :
    ∃ i : ofReverseBraided C.carrier ⋙ M.centreFun ≅ ofReverseBraided C.carrier ⋙ M.pushFun,
      NatTrans.IsMonoidal i.hom := by
  have hc : ∀ (x : C.carrier) (U : (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ),
      𝟙 (M.centrePlus.obj x) ▷ U ≫
          (DrinfeldCenter.halfBraiding (M.pushFun.obj ((ofReverseBraided C.carrier).obj x)) U).hom =
        (DrinfeldCenter.halfBraiding (M.centreFun.obj ((ofReverseBraided C.carrier).obj x)) U).hom ≫
          U ◁ 𝟙 (M.centrePlus.obj x) := fun x => by
    refine CenterTransport.comm_of_functor_obj M.centrePlus.asEquivalence
      (show Center _ from M.centreFun.obj ((ofReverseBraided C.carrier).obj x)).2
      (show Center _ from M.pushFun.obj ((ofReverseBraided C.carrier).obj x)).2 (𝟙 _) fun y => ?_
    refine Eq.trans ?_ (((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans
      (Category.comp_id _)).symm)
    refine ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _)).trans ?_
    refine (halfBraiding_pushFun ((ofReverseBraided C.carrier).obj x) y).trans ?_
    refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_)
    change (ModuleEnd.natTrans (μ M.centrePlus x y).unmop).app m ≫ (β_ y x).inv ⊵ₗ m ≫
        (ModuleEnd.natTrans (δ M.centrePlus y x).unmop).app m =
      (αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m ≫ (αₗ x y m).hom
    rw [natTrans_μ_centrePlus_app, natTrans_δ_centrePlus_app]
    have key : ((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m) ≫ (β_ y x).inv ⊵ₗ m ≫
        (β_ y x).hom ⊵ₗ m ≫ (αₗ x y m).hom =
          (αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m ≫ (αₗ x y m).hom := by
      simp
    exact key
  let c : ∀ x, (ofReverseBraided C.carrier ⋙ M.centreFun).obj x ⟶
      (ofReverseBraided C.carrier ⋙ M.pushFun).obj x := fun x =>
    DrinfeldCenter.homMk (𝟙 (M.centrePlus.obj x)) (hc x)
  have : ∀ x, IsIso (c x) := fun x =>
    have : IsIso ((DrinfeldCenter.forget _).map (c x)) := inferInstanceAs (IsIso (𝟙 (M.centrePlus.obj x)))
    isIso_of_reflects_iso (c x) (DrinfeldCenter.forget _)
  refine ⟨NatIso.ofComponents (fun x => asIso (c x)) fun {x y} f => DrinfeldCenter.hom_ext
    ((Category.comp_id _).trans (Category.id_comp _).symm), ⟨?_, fun x y => ?_⟩⟩
  · refine DrinfeldCenter.hom_ext ?_
    change ε M.centrePlus ≫ 𝟙 _ = ε M.centrePlus ≫ M.centrePlus.map (𝟙 (𝟙_ C.carrier))
    rw [M.centrePlus.map_id]
  · refine DrinfeldCenter.hom_ext ?_
    change μ M.centrePlus x y ≫ 𝟙 _ =
      (𝟙 (M.centrePlus.obj x) ⊗ₘ 𝟙 (M.centrePlus.obj y)) ≫ μ M.centrePlus x y ≫
        M.centrePlus.map (𝟙 (x ⊗ y))
    rw [M.centrePlus.map_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]

variable {L : C.carrier ⥤ C.carrier} [L.Monoidal]

/-- The image of the first embedding by the two functors, after `L` on one side. -/
theorem exists_pushFun_ofBraided_iso (κ : M.centrePlus ≅ L ⋙ M.centreMinus)
    [NatTrans.IsMonoidal κ.hom] :
    ∃ i : (L ⋙ ofBraided C.carrier) ⋙ M.centreFun ≅ ofBraided C.carrier ⋙ M.pushFun,
      NatTrans.IsMonoidal i.hom := by
  have hc : ∀ (x : C.carrier) (U : (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ),
      κ.hom.app x ▷ U ≫
          (DrinfeldCenter.halfBraiding (M.centreFun.obj ((ofBraided C.carrier).obj (L.obj x))) U).hom =
        (DrinfeldCenter.halfBraiding (M.pushFun.obj ((ofBraided C.carrier).obj x)) U).hom ≫
          U ◁ κ.hom.app x := fun x => by
    refine CenterTransport.comm_of_functor_obj M.centrePlus.asEquivalence
      (show Center _ from M.pushFun.obj ((ofBraided C.carrier).obj x)).2
      (show Center _ from M.centreFun.obj ((ofBraided C.carrier).obj (L.obj x))).2
      (κ.hom.app x) fun y => ?_
    refine Eq.trans ?_ (congrArg (· ≫ _)
      (halfBraiding_pushFun ((ofBraided C.carrier).obj x) y).symm)
    refine Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun m => ?_)
    let t : ∀ n : M.carrier, x ⊙ₗ n ⟶ L.obj x ⊙ₗ n :=
      fun n => (ModuleEnd.natTrans (κ.hom.app x).unmop).app n
    have h : ((αₗ x y m).inv ≫ (β_ y x).inv ⊵ₗ m ≫ (αₗ y x m).hom) ≫ y ⊴ₗ t m =
        t (y ⊙ₗ m) ≫ (αₗ (L.obj x) y m).inv ≫ (β_ (L.obj x) y).hom ⊵ₗ m ≫
          (αₗ y (L.obj x) m).hom :=
      (κ.hom.app x).unmop.2 y m
    change y ⊴ₗ t m ≫ (αₗ y (L.obj x) m).inv ≫ (β_ (L.obj x) y).inv ⊵ₗ m ≫
        (αₗ (L.obj x) y m).hom =
      ((ModuleEnd.natTrans (μ M.centrePlus x y).unmop).app m ≫ (β_ x y).hom ⊵ₗ m ≫
        (ModuleEnd.natTrans (δ M.centrePlus y x).unmop).app m) ≫ t (y ⊙ₗ m)
    rw [natTrans_μ_centrePlus_app, natTrans_δ_centrePlus_app]
    have key : y ⊴ₗ t m ≫ (αₗ y (L.obj x) m).inv ≫ (β_ (L.obj x) y).inv ⊵ₗ m ≫
        (αₗ (L.obj x) y m).hom =
      (((αₗ y x m).inv ≫ (β_ x y).inv ⊵ₗ m) ≫ (β_ x y).hom ⊵ₗ m ≫ (β_ y x).hom ⊵ₗ m ≫
        (αₗ x y m).hom) ≫ t (y ⊙ₗ m) := by
      have h' := congrArg (fun g => ((αₗ y x m).inv ≫ (β_ y x).hom ⊵ₗ m ≫ (αₗ x y m).hom) ≫ g ≫
        (αₗ y (L.obj x) m).inv ≫ (β_ (L.obj x) y).inv ⊵ₗ m ≫ (αₗ (L.obj x) y m).hom) h
      simpa using h'
    exact key
  let c : ∀ x, (ofBraided C.carrier ⋙ M.pushFun).obj x ⟶
      ((L ⋙ ofBraided C.carrier) ⋙ M.centreFun).obj x := fun x =>
    DrinfeldCenter.homMk (κ.hom.app x) (hc x)
  have : ∀ x, IsIso (c x) := fun x =>
    have : IsIso ((DrinfeldCenter.forget _).map (c x)) := inferInstanceAs (IsIso (κ.hom.app x))
    isIso_of_reflects_iso (c x) (DrinfeldCenter.forget _)
  let i : ofBraided C.carrier ⋙ M.pushFun ≅ (L ⋙ ofBraided C.carrier) ⋙ M.centreFun :=
    NatIso.ofComponents (fun x => asIso (c x)) fun {x y} f => DrinfeldCenter.hom_ext
      (κ.hom.naturality f)
  have : NatTrans.IsMonoidal i.hom := by
    refine ⟨DrinfeldCenter.hom_ext ?_, fun x y => DrinfeldCenter.hom_ext ?_⟩
    · change (ε M.centrePlus ≫ M.centrePlus.map (𝟙 (𝟙_ C.carrier))) ≫ κ.hom.app (𝟙_ C.carrier) = _
      rw [M.centrePlus.map_id, Category.comp_id]
      exact (NatTrans.IsMonoidal.unit (τ := κ.hom)).trans ((Category.assoc _ _ _).trans
        (congrArg (ε (centreAct k C.carrier M.carrier) ≫ ·)
          ((centreAct k C.carrier M.carrier).map_comp _ _).symm))
    · change (μ M.centrePlus x y ≫ M.centrePlus.map (𝟙 (x ⊗ y))) ≫ κ.hom.app (x ⊗ y) = _
      rw [M.centrePlus.map_id, Category.comp_id]
      exact (NatTrans.IsMonoidal.tensor (τ := κ.hom) x y).trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans
          (congrArg (μ (centreAct k C.carrier M.carrier) _ _ ≫ ·)
            ((centreAct k C.carrier M.carrier).map_comp _ _).symm)))
  exact ⟨i.symm, (inferInstance : NatTrans.IsMonoidal i.inv)⟩

omit [BraidedCategory C.carrier] [M.centrePlus.IsEquivalence] in
variable (M) in
/-- The tensor product of the dual category with the reversed tensor product is additive. -/
theorem monoidalPreadditive_moduleEnd :
    MonoidalPreadditive (ModuleEnd k C.carrier M.carrier)ᴹᵒᵖ :=
  DoubleCentralizer.monoidalPreadditive_moduleEnd_mop k C.carrier M.carrier

omit [BraidedCategory C.carrier] [M.centrePlus.IsEquivalence] in
variable (M) in
/-- The action of the centre is additive. -/
theorem additive_centreAct : (centreAct k C.carrier M.carrier).Additive :=
  ⟨fun {_ _ f g} => Quiver.Hom.unmop_inj (ModuleEnd.hom_ext fun n =>
    ActionLinear.add_actionHomLeft (k := k) ((forget C.carrier).map f)
      ((forget C.carrier).map g) n)⟩

variable (k) in
/-- **A comparison of the two actions extends to a realisation on the centre.** -/
theorem exists_realization {Ψ : DrinfeldCenter C.carrier ⥤ DrinfeldCenter C.carrier} [Ψ.Braided]
    [Ψ.Additive] (hφ : IsDeligneProduct k (squareFunctor C.carrier)) [L.Additive]
    (e : squareFunctor C.carrier ⋙ Ψ ≅ twistedSquareFunctor C.carrier L)
    [NatTrans.IsMonoidal e.hom] (κ : M.centrePlus ≅ L ⋙ M.centreMinus) [NatTrans.IsMonoidal κ.hom] :
    Nonempty (Realization k Ψ M.centrePlus) := by
  have := M.monoidalPreadditive_moduleEnd
  have := M.additive_centreAct
  have hof := DrinfeldCenter.additive_ofReverseBraided (C := C.carrier)
  have hplus : M.centrePlus.Additive :=
    inferInstanceAs (ofReverseBraided C.carrier ⋙ centreAct k C.carrier M.carrier).Additive
  have hcen : M.centreFun.Additive := ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext
    ((centreAct k C.carrier M.carrier).map_add (f := f) (g := g))⟩
  have hpush : M.pushFun.Additive := ⟨fun {_ _ f g} => DrinfeldCenter.hom_ext
    (M.centrePlus.map_add (f := (forget C.carrier).map f) (g := (forget C.carrier).map g))⟩
  obtain ⟨i₁, _⟩ := exists_pushFun_ofBraided_iso (L := L) κ
  obtain ⟨i₂, _⟩ := exists_pushFun_ofReverseBraided_iso (M := M)
  let p := prodCompTensorIso M.centreFun i₁ i₂
  have : NatTrans.IsMonoidal p.hom := isMonoidal_prodCompTensorIso M.centreFun i₁ i₂
  let j₁ := Iso.refl (ofBraided C.carrier ⋙ M.pushFun)
  let j₂ := Iso.refl (ofReverseBraided C.carrier ⋙ M.pushFun)
  have : NatTrans.IsMonoidal j₁.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (ofBraided C.carrier ⋙ M.pushFun)))
  have : NatTrans.IsMonoidal j₂.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (ofReverseBraided C.carrier ⋙ M.pushFun)))
  let q := prodCompTensorIso M.pushFun j₁ j₂
  have : NatTrans.IsMonoidal q.hom := isMonoidal_prodCompTensorIso M.pushFun j₁ j₂
  let τ : squareFunctor C.carrier ⋙ (Ψ ⋙ M.centreFun) ≅ squareFunctor C.carrier ⋙ M.pushFun :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e M.centreFun ≪≫ p ≪≫ q.symm
  have : NatTrans.IsMonoidal τ.hom := (inferInstance : NatTrans.IsMonoidal
    ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight e.hom M.centreFun ≫ p.hom ≫ q.inv))
  obtain ⟨ψ, hψ, -⟩ := hφ.exists_monoidal_iso (G := Ψ ⋙ M.centreFun) (G' := M.pushFun) τ
  let θ : Ψ ⋙ centreAct k C.carrier M.carrier ≅ forget C.carrier ⋙ M.centrePlus :=
    NatIso.ofComponents (fun Y => (DrinfeldCenter.forget _).mapIso (ψ.app Y)) fun {Y Y'} f =>
      congrArg (DrinfeldCenter.forget _).map (ψ.hom.naturality f)
  refine ⟨⟨θ, ⟨?_, fun Y Y' => ?_⟩, fun Y d => ?_⟩⟩
  · have h := congrArg (DrinfeldCenter.forget _).map (NatTrans.IsMonoidal.unit (τ := ψ.hom))
    rw [Functor.map_comp] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · change ε M.centrePlus = ε M.centrePlus ≫ M.centrePlus.map (𝟙 (𝟙_ C.carrier))
      rw [M.centrePlus.map_id, Category.comp_id]
  · have h := congrArg (DrinfeldCenter.forget _).map (NatTrans.IsMonoidal.tensor (τ := ψ.hom) Y Y')
    rw [Functor.map_comp, Functor.map_comp] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rfl
    · change _ ≫ μ M.centrePlus ((forget C.carrier).obj Y) ((forget C.carrier).obj Y') =
        _ ≫ μ M.centrePlus _ _ ≫ M.centrePlus.map (𝟙 _)
      rw [M.centrePlus.map_id, Category.comp_id]
      rfl
  · have h := DrinfeldCenter.halfBraiding_comm (ψ.hom.app Y) (M.centrePlus.obj d)
    rw [halfBraiding_pushFun] at h
    change (DrinfeldCenter.forget _).map (ψ.hom.app Y) ▷ M.centrePlus.obj d ≫ _ ≫ _ =
      (DrinfeldCenter.halfBraiding (M.centreFun.obj (Ψ.obj Y)) (M.centrePlus.obj d)).hom ≫
        M.centrePlus.obj d ◁ (DrinfeldCenter.forget _).map (ψ.hom.app Y) ≫ μ M.centrePlus d ((forget C.carrier).obj Y)
    refine Eq.trans ?_ ((congrArg (· ≫ μ M.centrePlus d ((forget C.carrier).obj Y)) h).trans
      (Category.assoc _ _ _))
    refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    refine (congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm
    exact (((congrArg (_ ≫ ·) (Functor.Monoidal.δ_μ M.centrePlus d
      ((forget C.carrier).obj Y))).trans (Category.comp_id _)).symm).trans
      (Category.assoc _ _ _).symm

end SemisimpleModuleCat

end TensorCat
