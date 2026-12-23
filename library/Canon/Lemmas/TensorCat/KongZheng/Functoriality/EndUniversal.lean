/-
Universality of the product of endofunctor bimodules of a composite.
-/
import Canon.Lemmas.TensorCat.Column.Indecomposable
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.KongZheng.EndBimoduleClosed
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndCentralIso
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.EndHomMap
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.Generation
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.ImageRetracts
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.MiddleActions
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.RelativeScalar
import Canon.Lemmas.TensorCat.KongZheng.Functoriality.UniversalCriterion

/-!
# Universality of the product of endofunctor bimodules

For a composite presenting `P` as `M ⊠_B N`, with semisimple bimodule categories over
indecomposable multifusion categories:

* `TensorCat.FinBimodCat.Composite.isRightExactBilinear_endProdFunctor_of_isMultifusion`: the
  product of endofunctors is right exact and bilinear.
* `TensorCat.FinBimodCat.Composite.isRelativeDeligneProduct_endBalancedFunctor`: the balanced
  functor of pairs of endofunctors is universal.
-/

noncomputable section

namespace TensorCat.FinBimodCat.Composite

open CategoryTheory CategoryTheory.Limits MonoidalCategory BalancedFunctor

open DrinfeldCenter (linearMonoidalCat)

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

attribute [local instance] sectLUnitMonoidal sectRUnitMonoidal endofunctorMonoidalCategory
  CentralBimodule.leftAction CentralBimodule.rightAction

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
  {A B C : FinTensorCat.{w, v, v} k} {M : FinBimodCat k A B}
  {N : FinBimodCat k B C} {P : FinBimodCat k A C} (c : Composite M N P)
  [IsMultifusion k A.carrier] [IsMultifusion k B.carrier] [IsMultifusion k C.carrier]
  [IsSemisimple M.carrier] [IsSemisimple N.carrier] [IsSemisimple P.carrier]

/-- The product of endofunctors of semisimple bimodule categories over multifusion categories is
right exact and bilinear. -/
theorem isRightExactBilinear_endProdFunctor_of_isMultifusion :
    IsRightExactBilinear k c.endProdFunctor := by
  have hA : IsSemisimple A.carrier := IsMultifusion.toIsSemisimple (k := k)
  have hB : IsSemisimple B.carrier := IsMultifusion.toIsSemisimple (k := k)
  have hC : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := k)
  have := M.isMultifusion_endCat
  have := N.isMultifusion_endCat
  have := P.isMultifusion_endCat
  have hM : IsSemisimple M.endCat := IsMultifusion.toIsSemisimple (k := k)
  have hN : IsSemisimple N.endCat := IsMultifusion.toIsSemisimple (k := k)
  exact c.isRightExactBilinear_endProdFunctor

/-- **Universality.** The endofunctors of `M` and of `N` present those of `P` as their relative
product over the centre of the middle category. -/
theorem isRelativeDeligneProduct_endBalancedFunctor
    (hA : MonoidalCategory.IsIndecomposable A.carrier)
    (hB : MonoidalCategory.IsIndecomposable B.carrier)
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    (hM : ∃ m : M.carrier, ¬ IsZero m) (hN : ∃ n : N.carrier, ¬ IsZero n)
    (hP : ∃ p : P.carrier, ¬ IsZero p) :
    IsRelativeDeligneProduct k
      (c.endBalancedFunctor c.isRightExactBilinear_endProdFunctor_of_isMultifusion) := by
  have hA' : IsSemisimple A.carrier := IsMultifusion.toIsSemisimple (k := k)
  have hB' : IsSemisimple B.carrier := IsMultifusion.toIsSemisimple (k := k)
  have hC' : IsSemisimple C.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsFusion k (DrinfeldCenter B.carrier) := isFusion_center_of_isIndecomposable k hB
  have : IsFusion k (linearMonoidalCat k B.carrier) := ‹IsFusion k (DrinfeldCenter B.carrier)›
  have : IsSemisimple (linearMonoidalCat k B.carrier) := IsMultifusion.toIsSemisimple (k := k)
  have hMe : IsMultifusion k M.endBimodule.carrier := M.isMultifusion_endCat
  have hNe : IsMultifusion k N.endBimodule.carrier := N.isMultifusion_endCat
  have hPe : IsMultifusion k P.endBimodule.carrier := P.isMultifusion_endCat
  have : IsSemisimple M.endBimodule.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple N.endBimodule.carrier := IsMultifusion.toIsSemisimple (k := k)
  have : IsSemisimple P.endBimodule.carrier := IsMultifusion.toIsSemisimple (k := k)
  refine isRelativeDeligneProduct_of_bijective_homMap
    ⟨IsMultitensor.rigidCategory k (linearMonoidalCat k B.carrier)⟩
    M.endBimodule.isRightExactBilinear_rightAction N.endBimodule.isRightExactBilinear_leftAction
    (c.endBalancedFunctor c.isRightExactBilinear_endProdFunctor_of_isMultifusion)
    (fun m m' _ _ u => c.bijective_homMap_endBalancedFunctor _ m m' _ _ u) ?_
  let _ : RigidCategory M.endBimodule.carrier :=
    IsMultitensor.rigidCategory k M.endBimodule.carrier
  let _ : RigidCategory N.endBimodule.carrier :=
    IsMultitensor.rigidCategory k N.endBimodule.carrier
  let _ : RigidCategory P.endBimodule.carrier :=
    IsMultitensor.rigidCategory k P.endBimodule.carrier
  let U := Functor.uncurry.obj
    (c.endBalancedFunctor c.isRightExactBilinear_endProdFunctor_of_isMultifusion).functor
  let _ : U.Monoidal := c.endProdMonoidal
  intro p
  refine forall_mem_of_forget_of_scalar k (S := IsImageRetract U)
    (fun i r h hY => IsImageRetract.of_retract i r h hY)
    (fun hX hY => IsImageRetract.tensor hX hY) (fun Z => ?_)
    (by intro _ n V hV; exact IsImageRetract.biproduct V hV) IsImageRetract.tensorUnit
    (fun X hX => hX.exists_exactPairing) (fun e he => ?_) p
  · have hP' : IsDeligneProduct k P.endBimodule.functor :=
      P.isDeligneProduct_endCentreFunctor hA hC hP
    obtain ⟨n, a, z, b, ⟨hb⟩, ⟨i⟩⟩ := hP'.exists_biproduct Z
    have := DrinfeldCenter.forget_additive (C := P.endBimodule.carrier.carrier)
    refine IsImageRetract.of_iso ((DrinfeldCenter.forget _).mapIso i).symm ?_
    refine IsImageRetract.of_sum _ (fun j => (DrinfeldCenter.forget _).map (b.π j))
      (fun j => (DrinfeldCenter.forget _).map (b.ι j)) ?_ fun j =>
        IsImageRetract.of_iso (c.endCentralIso.app (a j, z j)).symm (IsImageRetract.obj _ _)
    simp only [← Functor.map_comp, ← Functor.map_sum, IsBilimit.total hb]
    exact CategoryTheory.Functor.map_id _ _
  · have hfin : ∀ X Y : N.endBimodule.carrier, Module.Finite k (X ⟶ Y) :=
      IsLocallyFinite.finite_hom (k := k)
    have hscal {D : FinTensorCat.{w, v, v} k} [IsMultifusion k D.carrier]
        (hD : MonoidalCategory.IsIndecomposable D.carrier)
        (f : 𝟙_ (linearMonoidalCat k D.carrier) ⟶ 𝟙_ (linearMonoidalCat k D.carrier)) :
        ∃ r : k, f = r • 𝟙 _ := by
      have h : IsFusion k (linearMonoidalCat k D.carrier) :=
        isFusion_center_of_isIndecomposable k hD
      obtain ⟨r, hr⟩ := exists_smul_id_eq h.unit_end f
      exact ⟨r, hr.symm⟩
    have hih (y : N.endBimodule.carrier) :
        Nonempty (InternalHom (linearMonoidalCat k B.carrier) y y) := by
      have hb := N.endBimodule.isRightExactBilinear_leftAction
      obtain ⟨aN, -⟩ := IsLocallyFinite.abelian (k := k) (C := N.endBimodule.carrier)
      have : HasFiniteColimits N.endBimodule.carrier := @Abelian.hasFiniteColimits _ _ aN
      exact nonempty_internalHom_of_isFiniteAbelian hfin hb y y
    have h₁ : IsFusion k (linearMonoidalCat k A.carrier) :=
      isFusion_center_of_isIndecomposable k hA
    exact CentralBimodule.exists_eq_smul_id_of_commute
      (c.endBalancedFunctor c.isRightExactBilinear_endProdFunctor_of_isMultifusion)
      (fun x₁ x₂ b y₁ y₂ => by
        erw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map
          (c.endBalancing_tensor_left x₁.unmop x₂.unmop b y₁.unmop y₂.unmop _
            (braid_right_app x₁ x₂ b) _ (fun _ => rfl)))
      (fun x₁ x₂ b y₁ y₂ => by
        erw [uncurry_endProdFunctor_map, uncurry_endProdFunctor_map]
        exact congrArg (mopFunctor (EndMonoidal P)).map
          (c.endBalancing_tensor_right x₁.unmop x₂.unmop b y₁.unmop y₂.unmop _
            (fun _ => rfl) _ (braid_left_app y₁ y₂ b)))
      (fun m m' _ _ u => c.bijective_homMap_endBalancedFunctor _ m m' _ _ u)
      (M.isDeligneProduct_endCentreFunctor hA hB hM) (N.isDeligneProduct_endCentreFunctor hB hC hN)
      (hscal hA) (id_ne_zero_of_bijective_algebraMap h₁.unit_end) (hscal hB) (hscal hC)
      hih e
      fun x y => he _ (IsImageRetract.obj x y)

end TensorCat.FinBimodCat.Composite
