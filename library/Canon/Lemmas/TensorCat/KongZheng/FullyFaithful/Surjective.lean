/-
Closed multifusion bimodules over two centres come from bimodule categories.
-/
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.DeligneProduct.SemisimpleTensor
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Block
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.GeneratorExists
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.Injective
import Canon.Lemmas.TensorCat.KongZheng.FullyFaithful.RealizationTransport

/-!
# Closed multifusion bimodules over two centres

* `TensorCat.KongZheng.exists_block_realization`: an equivalence of centres between connected
  multifusion categories `X` and `A` is realised by an equivalence of `X` with the opposite of
  the dual of `A` on a nonzero finite semisimple module category.
* `TensorCat.FinTensorCat.Product.exists_compatible_equivalence`: for `A = C ⊠ Dᵐᵒᵖ`, this
  module category can be taken to be the copy of a small bimodule category.
* `TensorCat.FinBimodCat.exists_isEquivalent_endBimodule`: every closed multifusion bimodule
  over the centres of indecomposable multifusion categories is the bimodule of endofunctors of a
  nonzero semisimple bimodule category.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalLeftAction

noncomputable section

universe w v v₁ u₁ u

namespace TensorCat

namespace KongZheng

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
  {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [MonoidalPreadditive A] [MonoidalLinear k A] [IsMultifusion k A]
  {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
  [MonoidalPreadditive X] [MonoidalLinear k X] [IsMultifusion k X]
  {Ψ : DrinfeldCenter X ⥤ DrinfeldCenter A} [Ψ.Braided] [Ψ.IsEquivalence] [Ψ.Additive]
  [Ψ.Linear k]

/-- **An equivalence of centres is realised on a module category.** -/
theorem exists_block_realization
    (hA : ∀ f : 𝟙_ (DrinfeldCenter A) ⟶ 𝟙_ (DrinfeldCenter A), ∃ t : k, f = t • 𝟙 _)
    (hX : ∀ f : 𝟙_ (DrinfeldCenter X) ⟶ 𝟙_ (DrinfeldCenter X), ∃ t : k, f = t • 𝟙 _)
    (h1 : ¬ IsZero (𝟙_ X))
    [∀ d : X, PreservesFiniteColimits (ModFunctor.precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ)]
    [∀ a : A, PreservesFiniteColimits
      (MonoidalLeftAction.actionLeft (ModFunctor k Ψ) a)] :
    ∃ (z : 𝟙_ (ModuleEnd k A (ModFunctor k Ψ)) ⟶ 𝟙_ _)
      (_ : IsLocallyFinite k (ModuleEnd.fixedBy z).FullSubcategory)
      (_ : ∀ a : A, PreservesFiniteColimits
        (MonoidalLeftAction.actionLeft (ModuleEnd.fixedBy z).FullSubcategory a))
      (F : X ⥤ (ModuleEnd k A (ModuleEnd.fixedBy z).FullSubcategory)ᴹᵒᵖ) (_ : F.Monoidal),
      IsFiniteAbelian k (ModuleEnd.fixedBy z).FullSubcategory ∧
      IsSemisimple (ModuleEnd.fixedBy z).FullSubcategory ∧
      (∃ n : (ModuleEnd.fixedBy z).FullSubcategory, ¬ IsZero n) ∧
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧ Nonempty (Realization k Ψ F) := by
  have : HasFiniteBiproducts A := IsLocallyFinite.hasFiniteBiproducts k A
  have : IsIdempotentComplete A := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  obtain ⟨R⟩ := ModFunctor.nonempty_retractGenerator (k := k) (P := Ψ) hX
  obtain ⟨G, hG⟩ := ModFunctor.exists_not_isZero (k := k) (P := Ψ) h1
  have : Module.Finite k (End (𝟙_ (ModuleEnd k A (ModFunctor k Ψ)))) :=
    R.finite_hom_moduleEnd (h := R.finite_hom IsLocallyFinite.finite_hom)
      (X := 𝟙_ (ModuleEnd k A (ModFunctor k Ψ))) (Y := 𝟙_ _)
  obtain ⟨z, hz⟩ := exists_isInvariantBlock (k := k) hG
  obtain ⟨-, hfin, hss, hn⟩ := hz.exists_retractGenerator R
  have := hfin
  have := hss
  have hact : ∀ a : A, PreservesFiniteColimits
      (MonoidalLeftAction.actionLeft (ModuleEnd.fixedBy z).FullSubcategory a) := fun a =>
    have : (MonoidalLeftAction.actionLeft (ModuleEnd.fixedBy z).FullSubcategory a).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hF : ∀ d G, ModuleEnd.fixedBy z G →
      ModuleEnd.fixedBy z (((ModFunctor.dualFunctor k Ψ).obj d).unmop.toFunctor.obj G) :=
    hz.fixedBy_precomp
  exact ⟨z, inferInstance, hact, ModuleEnd.restrictFixed z (ModFunctor.dualFunctor k Ψ) hF,
    inferInstance, hfin, hss, hn, inferInstance, inferInstance,
    isEquivalence_restrictFixed hF hA hX R hz, ⟨blockRealization hF⟩⟩

end KongZheng

attribute [local instance] FinBimodCat.pairAction

namespace FinTensorCat.Product

open DrinfeldCenter (halfBraiding)

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}
  [IsSemisimple C.carrier] [IsSemisimple D.carrier]
  {A : FinTensorCat.{w, v, v + 1} k} (P : Product C.ulift D.ulift.mop A)
  {X : Type v} [Category.{v} X] [Preadditive X] [Linear k X] [MonoidalCategory X]
  [MonoidalPreadditive X] [MonoidalLinear k X] [IsMultifusion k X]
  {φ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter X} [φ.Monoidal]

include P in
/-- **A category with this centre is equivalent to the bimodule endofunctors of a bimodule
category**, compatibly with the centres. -/
theorem exists_compatible_equivalence (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier)
    (hb : letI := reverseBraiding (DrinfeldCenter D.carrier); IsProdBraided φ)
    (hφ : IsDeligneProduct k φ) :
    ∃ M : FinBimodCat k C D, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      ∃ (Θ : X ⥤ M.oppositeEndCat) (_ : Θ.Monoidal),
        Θ.Additive ∧ Θ.Linear k ∧ Θ.IsEquivalence ∧
        ∃ (τ : φ ⋙ DrinfeldCenter.forget X ⋙ Θ ≅
            M.oppositeEndCentreFunctor ⋙ DrinfeldCenter.forget M.oppositeEndCat)
          (_ : NatTrans.IsMonoidal τ.hom), ∀ x (d : X), τ.hom.app x ▷ Θ.obj d ≫
            (halfBraiding (M.oppositeEndCentreFunctor.obj x) (Θ.obj d)).hom =
          μ Θ ((DrinfeldCenter.forget X).obj (φ.obj x)) d ≫
            Θ.map (halfBraiding (φ.obj x) d).hom ≫
              δ Θ d ((DrinfeldCenter.forget X).obj (φ.obj x)) ≫ Θ.obj d ◁ τ.hom.app x := by
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := D.ulift.isSemisimple_mop
  have : IsSemisimple A.carrier := P.isSemisimple
  have := A.isMultifusion_of_isSemisimple
  have hA := P.exists_eq_smul_id_centre hC hD
  obtain ⟨Ψ, _, e, hΨe, hΨa, hΨl, he, hX⟩ := P.exists_centre_equivalence hC hD hb hφ
  have h1 : ¬ IsZero (𝟙_ X) := fun h => by
    have := P.isFusion_centre hC hD
    have : Simple (𝟙_ (DrinfeldCenter A.carrier)) := IsFusion.simple_unit k _
    refine id_nonzero (𝟙_ (DrinfeldCenter A.carrier)) ?_
    have h0 : IsZero (𝟙_ (DrinfeldCenter X)) :=
      (IsZero.iff_id_eq_zero _).2 (DrinfeldCenter.hom_ext (h.eq_of_src _ _))
    exact (((Functor.map_isZero Ψ h0).of_iso (Functor.Monoidal.εIso Ψ))).eq_of_src _ _
  let _ : RigidCategory X := IsMultitensor.rigidCategory k X
  have : IsIdempotentComplete A.carrier :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k
  have : HasFiniteBiproducts A.carrier := IsLocallyFinite.hasFiniteBiproducts k A.carrier
  obtain ⟨R⟩ := ModFunctor.nonempty_retractGenerator (k := k) (P := Ψ) hX
  have : IsSemisimple (ModFunctor k Ψ) := R.isSemisimple
  have : IsFiniteAbelian k (ModFunctor k Ψ) := R.isFiniteAbelian
  have hpre : ∀ d : X, PreservesFiniteColimits
      (ModFunctor.precomp d : ModFunctor k Ψ ⥤ ModFunctor k Ψ) :=
    fun d => preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  have hactΨ : ∀ a : A.carrier, PreservesFiniteColimits
      (MonoidalLeftAction.actionLeft (ModFunctor k Ψ) a) := fun a =>
    have : (MonoidalLeftAction.actionLeft (ModFunctor k Ψ) a).Additive :=
      ⟨fun {_ _} {f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  obtain ⟨z, _, _, F₀, _, hfin, hss, ⟨n, hn⟩, hF₀a, hF₀l, hF₀e, ⟨θ₀⟩⟩ :=
    KongZheng.exists_block_realization k (Ψ := Ψ) hA hX h1
  obtain ⟨M, _, hM, hML, ⟨l⟩, G, hG, hGa, hGl, hGe⟩ :=
    exists_bimodule_model P (ModuleEnd.fixedBy z).FullSubcategory hfin hss
  have hm : ∃ m : M.carrier, ¬ IsZero m := by
    refine ⟨(G.objPreimage n).down, fun h => hn ?_⟩
    have h' : IsZero (G.objPreimage n) := (IsZero.iff_id_eq_zero (G.objPreimage n)).2
      (h.eq_of_src (𝟙 (G.objPreimage n).down) 0)
    exact (Functor.map_isZero G h').of_iso (G.objObjPreimageIso n).symm
  have : IsSemisimple M.ulift.carrier := M.isSemisimple_ulift
  have : ∀ a : A.carrier,
      PreservesFiniteColimits (MonoidalLeftAction.actionLeft M.ulift.carrier a) := fun a =>
    have : (MonoidalLeftAction.actionLeft M.ulift.carrier a).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) a f g⟩
    preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _
  let E := ModuleEquivalence.ofFunctor (k := k) (C := A.carrier) G
  let F := F₀ ⋙ E.conjMop
  let θ := θ₀.conj E
  have := P.isEquivalence_liftedEnd l
  let eU := (oppositeUliftEnd M).asEquivalence
  let hUm : eU.functor.Monoidal := (inferInstance : (oppositeUliftEnd M).Monoidal)
  let _ := eU.inverseMonoidal
  have := isMonoidal_inverseMonoidal eU
  have : eU.functor.Additive := (inferInstance : M.uliftEnd.Additive)
  have : eU.functor.Linear k := (inferInstance : M.uliftEnd.Linear k)
  have : eU.inverse.Additive := eU.inverse_additive
  have : eU.inverse.Linear k := eU.inverseLinear k
  let H : X ⥤ EndMonoidal M.ulift := F ⋙ P.liftedEnd l
  let hHm : H.Monoidal := inferInstanceAs (F ⋙ P.liftedEnd l).Monoidal
  let Θ : X ⥤ M.oppositeEndCat := H ⋙ eU.inverse
  let hΘm : Θ.Monoidal := inferInstanceAs (H ⋙ eU.inverse).Monoidal
  let ι : H ≅ Θ ⋙ oppositeUliftEnd M :=
    (Functor.rightUnitor H).symm ≪≫ Functor.isoWhiskerLeft H eU.counitIso.symm ≪≫
      (Functor.associator H eU.inverse eU.functor).symm
  have : NatTrans.IsMonoidal ι.hom := (inferInstance :
    NatTrans.IsMonoidal ((Functor.rightUnitor H).inv ≫ Functor.whiskerLeft H eU.counitIso.inv ≫
      (Functor.associator H eU.inverse eU.functor).inv))
  have hHa : H.Additive := inferInstanceAs (F ⋙ P.liftedEnd l).Additive
  have hHl : H.Linear k := inferInstanceAs ((F ⋙ P.liftedEnd l).Linear k)
  have hHe : H.IsEquivalence := inferInstanceAs (F ⋙ P.liftedEnd l).IsEquivalence
  obtain ⟨τ, hτm, hτ⟩ := P.exists_compatible_iso l e F Θ ι θ
  exact ⟨M, hM, hm, Θ, hΘm, inferInstanceAs (H ⋙ eU.inverse).Additive,
    inferInstanceAs ((H ⋙ eU.inverse).Linear k), inferInstanceAs (H ⋙ eU.inverse).IsEquivalence,
    τ, hτm, hτ⟩

end FinTensorCat.Product

namespace FinBimodCat

attribute [local instance] Preadditive.monoidalOpposite Linear.monoidalOpposite

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C D : FinTensorCat.{w, v, v} k}

open DrinfeldCenter (linearMonoidalCat)

/-- **Every closed multifusion bimodule over the two centres is the bimodule of endofunctors of
a bimodule category.** -/
theorem exists_isEquivalent_endBimodule [IsSemisimple C.carrier] [IsSemisimple D.carrier]
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hD : MonoidalCategory.IsIndecomposable D.carrier)
    (Q : CentralBimodule.{w, v, v} k (linearMonoidalCat k C.carrier)
      (linearMonoidalCat k D.carrier))
    (hQ : IsMultifusion k Q.carrier) (hc : Q.IsClosed) :
    ∃ M : FinBimodCat k C D, IsSemisimple M.carrier ∧ (∃ m : M.carrier, ¬ IsZero m) ∧
      Q.IsEquivalent M.endBimodule := by
  let φ₀ : DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter Q.carrier :=
    Q.functor
  let _ : φ₀.Monoidal := Q.monoidal
  have hφ₀ : letI := reverseBraiding (DrinfeldCenter C.carrier); IsProdBraided φ₀ :=
    Q.isProdBraided
  have hb := DrinfeldCenter.isProdBraided_flipCentre hφ₀
  have : MonoidalPreadditive Q.carrier.carrierᴹᵒᵖ := MonoidalPreadditive.monoidalOpposite
  have : MonoidalLinear k Q.carrier.carrierᴹᵒᵖ := MonoidalLinear.monoidalOpposite k
  have := DrinfeldCenter.additive_toMonoidalOpposite (Q := Q.carrier.carrier)
  have := DrinfeldCenter.linear_toMonoidalOpposite (k := k) (Q := Q.carrier.carrier)
  have : (DrinfeldCenter.toMonoidalOpposite Q.carrier.carrier).IsEquivalence :=
    (DrinfeldCenter.mopEquivalence Q.carrier.carrier).isEquivalence_functor
  have : (unmopFunctor Q.carrier.carrier).Additive := ⟨rfl⟩
  have : (unmopFunctor Q.carrier.carrier).Linear k := ⟨fun _ _ => rfl⟩
  have : IsMultifusion k Q.carrier.carrierᴹᵒᵖ := IsMultifusion.mop k
  have := C.isMultifusion_of_isSemisimple
  have := D.isMultifusion_of_isSemisimple
  have := isFusion_center_of_isIndecomposable k hC
  have := isFusion_center_of_isIndecomposable k hD
  have hd : IsDeligneProduct k φ₀ := IsDeligneTensorProduct.isDeligneProduct
    (show IsDeligneTensorProduct k (Functor.curry.obj φ₀) from hc)
  have hφ : IsDeligneProduct k (DrinfeldCenter.flipCentre φ₀) :=
    IsDeligneProduct.comp_isEquivalence hd
      (DrinfeldCenter.toMonoidalOpposite Q.carrier.carrier)
  have : IsSemisimple C.ulift.carrier := IsSemisimple.of_isEquivalence C.uliftUp
  have : IsSemisimple D.ulift.carrier := IsSemisimple.of_isEquivalence D.uliftUp
  have := D.ulift.isSemisimple_mop
  obtain ⟨A, ⟨P⟩⟩ := FinTensorCat.exists_product_of_isSemisimple C.ulift D.ulift.mop
  obtain ⟨M, hM, hm, Θ, _, _, _, _, τ, _, hτ⟩ := P.exists_compatible_equivalence hC hD hb hφ
  obtain ⟨G, hGm, hGt, hGe, e, hem, hec⟩ :=
    exists_equivalence_endCat_of_flipCentre (M := M) φ₀ hφ₀ Θ τ hτ
  exact ⟨M, hM, hm, G, hGm, hGt, hGe, e, hem, hec⟩

end FinBimodCat

end TensorCat
