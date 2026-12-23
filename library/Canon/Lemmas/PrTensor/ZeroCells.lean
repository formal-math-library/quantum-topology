/-
The zero bimodule category, zero bimodule functors and zero bimodule transformations in the
presentable setting.
-/
import Canon.Lemmas.PrTensor.CommAlgebra
import Canon.Lemmas.PrTensor.LinearFunctorExamples
import Canon.Lemmas.PrTensor.Tensor
import Canon.Lemmas.TensorCat.TrivialAction
import Canon.PrTensor.Bimodule

/-!
# Zero cells of the bicategory of bimodule categories

Between any two tensor categories in the presentable setting there is a bimodule category,
between any two bimodule categories a cocontinuous bimodule functor, and between any two such
functors a bimodule transformation: the zero ones.

* `PrTensor.BimodCatB.zero C D`: the category of modules over the zero ring, on which every
  object of `C` and of `D` acts as the identity functor.
* `PrTensor.BimodCatB.nonempty_hom M N`: the constant functor at a zero object of `N`.
* `PrTensor.BimodCatB.nonempty_hom₂ f g`: the zero transformation.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

/-- Between two modules over the zero ring there is exactly one morphism. -/
theorem subsingleton_hom_moduleCat_punit (X Y : ModuleCat.{u} PUnit.{u + 1}) :
    Subsingleton (X ⟶ Y) :=
  ⟨fun f g => by
    ext x
    have : Subsingleton Y := Module.subsingleton PUnit.{u + 1} Y
    exact Subsingleton.elim _ _⟩

/-- Every module over the zero ring is a zero object. -/
theorem isZero_moduleCat_punit (X : ModuleCat.{u} PUnit.{u + 1}) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 ((subsingleton_hom_moduleCat_punit X X).elim _ _)

variable {k : Type u} [Field k]

/-- Every functor from a linear category into the category of modules over the zero ring is
cocontinuous and linear. -/
theorem isCocontinuousLinear_moduleCat_punit {M : Type (u + 1)} [Category.{u} M]
    [Preadditive M] [Linear k M] (F : M ⥤ ModuleCat.{u} PUnit.{u + 1}) :
    IsCocontinuousLinear k F :=
  ⟨PrTensorLemmas.additive_of_isZero_obj F fun _ => isZero_moduleCat_punit _,
    PrTensorLemmas.linear_of_isZero_obj k F fun _ => isZero_moduleCat_punit _,
    PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj F fun _ => isZero_moduleCat_punit _⟩

/-- The zero bimodule category between two tensor categories `C` and `D` in the presentable
setting: the category of modules over the zero ring, on which every object of `C` and of `D`
acts as the identity functor. -/
noncomputable def BimodCatB.zero (C D : TensCat k) : BimodCatB C D :=
  let _ : MonoidalLeftAction C.carrier (ModuleCat.{u} PUnit.{u + 1}) :=
    TensorCat.trivialLeftAction C.carrier _
  let _ : MonoidalRightAction D.carrier (ModuleCat.{u} PUnit.{u + 1}) :=
    TensorCat.trivialRightAction D.carrier _
  { carrier := ModuleCat.{u} PUnit.{u + 1}
    bimodule :=
      { middleAssocIso := fun _ z _ => Iso.refl z
        middleAssocIso_hom_naturality := fun _ _ _ =>
          (subsingleton_hom_moduleCat_punit _ _).elim _ _
        pentagon_left := fun _ _ _ _ => (subsingleton_hom_moduleCat_punit _ _).elim _ _
        pentagon_right := fun _ _ _ _ => (subsingleton_hom_moduleCat_punit _ _).elim _ _
        triangle_left := fun _ _ => (subsingleton_hom_moduleCat_punit _ _).elim _ _
        triangle_right := fun _ _ => (subsingleton_hom_moduleCat_punit _ _).elim _ _ }
    isLocallyPresentable := PrTensorLemmas.isLocallyPresentable_moduleCat_algebra k PUnit.{u + 1}
    leftAction_bilinear :=
      ⟨fun _ => isCocontinuousLinear_moduleCat_punit _,
        fun _ => isCocontinuousLinear_moduleCat_punit _⟩
    rightAction_bilinear :=
      ⟨fun _ => isCocontinuousLinear_moduleCat_punit _,
        fun _ => isCocontinuousLinear_moduleCat_punit _⟩ }

variable {C D : TensCat k}

/-- A bimodule category in the presentable setting has a zero object: it has an initial
object, and in a preadditive category an initial object is a zero object. -/
theorem BimodCatB.exists_isZero (N : BimodCatB C D) : ∃ z : N.carrier, IsZero z := by
  obtain ⟨κ, hκ, h⟩ := IsLocallyPresentable.exists_cardinal N.carrier (hC := N.category)
    (self := N.isLocallyPresentable)
  have : HasColimitsOfSize.{u, u} N.carrier := inferInstance
  have : HasInitial N.carrier := inferInstance
  have : HasZeroObject N.carrier := hasZeroObject_of_hasInitial_object
  exact HasZeroObject.zero

/-- Between any two bimodule categories in the presentable setting there is a cocontinuous
bimodule functor: the constant functor at a zero object, with zero lineators. -/
theorem BimodCatB.nonempty_hom (M N : BimodCatB C D) : Nonempty (M ⟶ N) := by
  obtain ⟨z, hz⟩ := N.exists_isZero
  have hl : ∀ c : C.carrier, IsZero (c ⊙ₗ z) := fun c => by
    have h := (N.leftAction_bilinear.1 c).1
    exact ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_isZero hz
  have hr : ∀ d : D.carrier, IsZero (z ⊙ᵣ d) := fun d => by
    have h := (N.rightAction_bilinear.1 d).1
    exact ((MonoidalRightAction.curriedAction D.carrier N.carrier).obj d).map_isZero hz
  let _ : ((Functor.const M.carrier).obj z).LeftLinear C.carrier :=
    { μₗ := fun c m => 0
      μₗ_naturality_left := by intros; exact hz.eq_of_tgt _ _
      μₗ_naturality_right := by intros; exact hz.eq_of_tgt _ _
      μₗ_associativity := by intros; exact hz.eq_of_tgt _ _
      μₗ_unitality := by intros; exact hz.eq_of_tgt _ _
      δₗ := fun c m => 0
      δₗ_naturality_left := by intros; exact hz.eq_of_src _ _
      δₗ_naturality_right := by intros; exact hz.eq_of_src _ _
      δₗ_associativity := by intros; exact hz.eq_of_src _ _
      δₗ_unitality_inv := by intros; exact hz.eq_of_src _ _
      μₗ_comp_δₗ := by intros; exact (hl _).eq_of_src _ _
      δₗ_comp_μₗ := by intros; exact hz.eq_of_src _ _ }
  let _ : ((Functor.const M.carrier).obj z).RightLinear D.carrier :=
    { μᵣ := fun m d => 0
      μᵣ_naturality_right := by intros; exact hz.eq_of_tgt _ _
      μᵣ_naturality_left := by intros; exact hz.eq_of_tgt _ _
      μᵣ_associativity := by intros; exact hz.eq_of_tgt _ _
      μᵣ_unitality := by intros; exact hz.eq_of_tgt _ _
      δᵣ := fun m d => 0
      δᵣ_naturality_right := by intros; exact hz.eq_of_src _ _
      δᵣ_naturality_left := by intros; exact hz.eq_of_src _ _
      δᵣ_associativity := by intros; exact hz.eq_of_src _ _
      δᵣ_unitality_inv := by intros; exact hz.eq_of_src _ _
      μᵣ_comp_δᵣ := by intros; exact (hr _).eq_of_src _ _
      δᵣ_comp_μᵣ := by intros; exact hz.eq_of_src _ _ }
  have hcl : IsCocontinuousLinear k ((Functor.const M.carrier).obj z) :=
    ⟨PrTensorLemmas.additive_of_isZero_obj _ fun _ => hz,
      PrTensorLemmas.linear_of_isZero_obj k _ fun _ => hz,
      PrTensorLemmas.preservesColimitsOfSize_of_isZero_obj _ fun _ => hz⟩
  exact ⟨⟨{ toFunctor := (Functor.const M.carrier).obj z
            isRightExactLinear := hcl.isRightExactLinear k
            middle := by intros; exact hz.eq_of_src _ _ }, hcl.2.2⟩⟩

/-- Between any two cocontinuous bimodule functors there is a bimodule transformation: the
zero transformation. -/
theorem BimodCatB.nonempty_hom₂ {M N : BimodCatB C D} (f g : M ⟶ N) : Nonempty (f ⟶ g) := by
  have hl := fun c : C.carrier => (N.leftAction_bilinear.1 c).1
  have hr := fun d : D.carrier => (N.rightAction_bilinear.1 d).1
  refine ⟨⟨0, ?_, ?_⟩⟩
  · intro c m
    have h : c ⊴ₗ (0 : f.toBimoduleFunctor.toFunctor.obj m ⟶ g.toBimoduleFunctor.toFunctor.obj m)
        = 0 := ((MonoidalLeftAction.curriedAction C.carrier N.carrier).obj c).map_zero _ _
    simp [h]
  · intro m d
    have h : (0 : f.toBimoduleFunctor.toFunctor.obj m ⟶ g.toBimoduleFunctor.toFunctor.obj m) ⊵ᵣ d
        = 0 := ((MonoidalRightAction.curriedAction D.carrier N.carrier).obj d).map_zero _ _
    simp [h]

end PrTensor
