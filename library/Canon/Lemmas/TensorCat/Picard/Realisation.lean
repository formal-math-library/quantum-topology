/-
Realisations of braided autoequivalences by module categories.
-/
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.TensorCat.Equivalence.Linear
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Surjective
import Canon.Lemmas.TensorCat.Picard.CentreAutoequivalence
import Canon.Lemmas.TensorCat.Picard.CentreTransportIso
import Canon.Lemmas.TensorCat.ShrinkHomsModule

/-!
# Realisations of braided autoequivalences by module categories

* `TensorCat.SemisimpleModuleCat.exists_model`: a finite semisimple module category in any
  universes is equivalent to a `TensorCat.SemisimpleModuleCat`.
* `TensorCat.SemisimpleModuleCat.exists_realisation`: over a non-degenerate braided fusion
  category every braided autoequivalence is transported by some module category both of whose
  alpha-inductions are equivalences.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction MonoidalOpposite

open DrinfeldCenter (ofBraided ofReverseBraided forget)

open KongZheng (centreAct Realization)

universe w u v' u'

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, u} k}

section Model

variable [IsSemisimple C.carrier]

attribute [local instance] shrinkHomsSMul shrinkHomsLinear shrinkHomsAction shrinkHomsLeftLinear

/-- A finite semisimple module category, in any universes, has a model with objects and morphisms
in the universes of `C`. -/
theorem exists_model (N : Type u') [Category.{v'} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C.carrier N] [ActionLinear k C.carrier N] (hfin : IsFiniteAbelian k N)
    (hss : IsSemisimple N) :
    ∃ (M : SemisimpleModuleCat k C) (F : M.carrier ⥤ N) (_ : F.LeftLinear C.carrier),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence := by
  obtain ⟨M₀, _, _, _, _, F, _, _, _, _⟩ :=
    exists_small_moduleCategory k (C₀ := C.carrier) N hss hfin
  let e := F.asEquivalence
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear k := ‹F.Linear k›
  have : e.symm.functor.Additive := e.inverse_additive
  have : e.symm.functor.Linear k := e.inverseLinear k
  have hfin₀ : IsFiniteAbelian k M₀ := IsFiniteAbelian.of_equivalence k e.symm
  have hloc : LocallySmall.{w} M₀ := ⟨fun X Y => by
    have : Module.Finite k (X ⟶ Y) := hfin₀.toIsLocallyFinite.finite_hom X Y
    exact Module.Finite.small.{w} k (X ⟶ Y)⟩
  let I := ShrinkHoms.inverse.{w} M₀
  have : I.Linear k := shrinkHoms_inverse_linear.{w, w} k M₀
  let e' := (ShrinkHoms.equivalence.{w} M₀)
  have : e'.symm.functor.Additive := inferInstanceAs I.Additive
  have : e'.symm.functor.Linear k := inferInstanceAs (I.Linear k)
  have : e'.functor.Additive := e'.symm.inverse_additive
  have : e'.functor.Linear k := e'.symm.inverseLinear k
  have hfin' : IsFiniteAbelian k (ShrinkHoms.{u} M₀) := IsFiniteAbelian.of_equivalence k e'
  have hss₀ : IsSemisimple M₀ := IsSemisimple.of_isEquivalence e.inverse
  have hss' : IsSemisimple (ShrinkHoms.{u} M₀) := IsSemisimple.of_isEquivalence e'.functor
  let G : ShrinkHoms.{u} M₀ ⥤ N := I ⋙ F
  let hG : G.LeftLinear C.carrier := inferInstanceAs ((I ⋙ F).LeftLinear C.carrier)
  have : ActionLinear k C.carrier (ShrinkHoms.{u} M₀) := ActionLinear.of_faithful (k := k) G
  have : IsLocallyFinite k (ShrinkHoms.{u} M₀) := hfin'.toIsLocallyFinite
  have : IsBilinearCurried k (curriedAction C.carrier (ShrinkHoms.{u} M₀)) :=
    { add_left := fun f g y => ActionLinear.add_actionHomLeft (k := k) f g y
      smul_left := fun r f y => ActionLinear.smul_actionHomLeft r f y
      add_right := fun x _ _ f g => ActionLinear.actionHomRight_add (k := k) x f g
      smul_right := fun x _ _ r f => ActionLinear.actionHomRight_smul r x f }
  exact ⟨{ carrier := ShrinkHoms.{u} M₀
           isFiniteAbelian := hfin'
           isSemisimple := hss'
           leftAction_bilinear := isRightExactBilinear_of_isSemisimple hfin'.abelian _ }, G, hG, inferInstance, inferInstance, inferInstance⟩

end Model

variable [BraidedCategory C.carrier] [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier]

omit [IsAlgClosed k] [CharZero k] [IsFusion k C.carrier] in
/-- Forgetting after either embedding is the identity: the two composites with a monoidal
functor agree monoidally. -/
theorem exists_forget_iso {E : Type*} [Category E] [MonoidalCategory E] (F : C.carrier ⥤ E)
    [F.Monoidal] :
    ∃ i : ofReverseBraided C.carrier ⋙ forget C.carrier ⋙ F ≅
        ofBraided C.carrier ⋙ forget C.carrier ⋙ F, NatTrans.IsMonoidal i.hom :=
  ⟨NatIso.ofComponents (fun x => Iso.refl (F.obj x))
      fun _ => (Category.comp_id _).trans (Category.id_comp _).symm,
    ⟨Category.comp_id _, fun _ _ => (Category.comp_id _).trans
      ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)).symm⟩⟩

/-- **Every braided autoequivalence is transported by a module category.** -/
theorem exists_realisation (hC : HasTrivialMugerCenter C.carrier) (L : C.carrier ⥤ C.carrier)
    [L.Braided] [L.Additive] [L.Linear k] [L.IsEquivalence] :
    ∃ M : SemisimpleModuleCat k C, M.alphaPlus.IsEquivalence ∧ M.alphaMinus.IsEquivalence ∧
      Nonempty (M.TransportIso L) := by
  let _ : RigidCategory C.carrier := IsMultitensor.rigidCategory k C.carrier
  have : HasFiniteBiproducts C.carrier := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have : IsIdempotentComplete C.carrier :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have hZ : IsFusion k (DrinfeldCenter C.carrier) :=
    DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hA : ∀ f : 𝟙_ (DrinfeldCenter C.carrier) ⟶ 𝟙_ (DrinfeldCenter C.carrier),
      ∃ t : k, f = t • 𝟙 _ :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k _ (IsFusion.simple_unit k _)
  have h1 : ¬ IsZero (𝟙_ C.carrier) := fun h => by
    have := IsFusion.simple_unit k C.carrier
    exact id_nonzero (𝟙_ C.carrier) (h.eq_of_src _ _)
  let ℓ := monodromyTwist C.carrier ⋙ L
  obtain ⟨Ψ, _, e, eL, eR, -, _, _, _, -, _, _⟩ :=
    DrinfeldCenter.exists_twist_autoequivalence k hC ℓ
  obtain ⟨R⟩ := ModFunctor.nonempty_retractGenerator (k := k) (P := Ψ) hA
  have : IsSemisimple (ModFunctor k Ψ) := R.isSemisimple
  have : IsFiniteAbelian k (ModFunctor k Ψ) := R.isFiniteAbelian
  have hpre : ∀ d : C.carrier, PreservesFiniteColimits
      (ModFunctor.precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ) :=
    fun d => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hact : ∀ a : C.carrier, PreservesFiniteColimits
      (MonoidalLeftAction.actionLeft (ModFunctor k Ψ) a) := fun a =>
    have : (MonoidalLeftAction.actionLeft (ModFunctor k Ψ) a).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  obtain ⟨z, _, _, F₀, _, hfin, hss, -, -, -, _, ⟨θ₀⟩⟩ :=
    KongZheng.exists_block_realization k (Ψ := Ψ) hA hA h1
  obtain ⟨M, G, _, _, _, _⟩ :=
    exists_model (C := C) (ModuleEnd.fixedBy z).FullSubcategory hfin hss
  let E := ModuleEquivalence.ofFunctor (k := k) (C := C.carrier) G
  let F := F₀ ⋙ E.conjMop
  let θ : Realization k Ψ F := θ₀.conj E
  have := θ.isMonoidal
  let a : M.centrePlus ≅ ofReverseBraided C.carrier ⋙ forget C.carrier ⋙ F :=
    Functor.isoWhiskerRight eR.symm (centreAct k C.carrier M.carrier) ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ θ.iso
  have : NatTrans.IsMonoidal a.hom := (inferInstance : NatTrans.IsMonoidal
    (Functor.whiskerRight eR.inv (centreAct k C.carrier M.carrier) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ θ.iso.hom))
  let b : ofBraided C.carrier ⋙ forget C.carrier ⋙ F ≅ ℓ ⋙ M.centreMinus :=
    Functor.isoWhiskerLeft _ θ.iso.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eL (centreAct k C.carrier M.carrier) ≪≫ Functor.associator _ _ _
  have : NatTrans.IsMonoidal b.hom := (inferInstance : NatTrans.IsMonoidal
    (Functor.whiskerLeft _ θ.iso.inv ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight eL.hom (centreAct k C.carrier M.carrier) ≫
        (Functor.associator _ _ _).hom))
  obtain ⟨i, _⟩ := exists_forget_iso (C := C) F
  let κ := a ≪≫ i ≪≫ b
  have : NatTrans.IsMonoidal κ.hom := (inferInstance : NatTrans.IsMonoidal
    (a.hom ≫ i.hom ≫ b.hom))
  have hF : F.IsEquivalence := inferInstanceAs (F₀ ⋙ E.conjMop).IsEquivalence
  have hu : (unmopFunctor (ModuleEnd k C.carrier M.carrier)).IsEquivalence :=
    (mopEquiv _).isEquivalence_inverse
  have hplus : M.centrePlus.IsEquivalence :=
    Functor.isEquivalence_of_iso (show F ≅ M.centrePlus from a.symm)
  have hminus : M.centreMinus.IsEquivalence := by
    have : (ℓ ⋙ M.centreMinus).IsEquivalence := Functor.isEquivalence_of_iso κ
    exact Functor.isEquivalence_of_comp_left ℓ M.centreMinus
  exact ⟨M, Functor.isEquivalence_of_iso M.alphaPlusIsoCentrePlus.symm,
    Functor.isEquivalence_of_iso M.alphaMinusIsoCentreMinus.symm,
    nonempty_transportIso_of_actIso M L κ⟩

end SemisimpleModuleCat

end TensorCat
