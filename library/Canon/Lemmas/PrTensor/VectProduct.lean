/-
The category of vector spaces as a Deligne–Kelly product of itself with itself, through the
tensor product.
-/
import Canon.Lemmas.PrTensor.EilenbergWatts
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Cells

/-!
# The product of the category of vector spaces with itself

* `PrTensorLemmas.isDeligneKellyProduct_of_unit`: a cocontinuous bilinear functor
  `T : Vect × X → X` with `T(k, -)` isomorphic to the identity exhibits `X` as the
  Deligne–Kelly product of the category of vector spaces with `X`.
* `PrTensorLemmas.isDeligneKellyProduct_curry_tensor_moduleCat`: the tensor product of vector
  spaces, as a functor on pairs, is such a functor.
* `PrTensorLemmas.vectProduct k`: the resulting presentation of the tensor category of vector
  spaces as a product of itself with itself.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

universe u

variable (k : Type u) [Field k]

/-- A cocontinuous bilinear functor `T` from vector spaces and a locally presentable category
`X` to `X` whose restriction `T(k, -)` is isomorphic to the identity exhibits `X` as the
Deligne–Kelly product of the category of vector spaces and `X`. -/
theorem isDeligneKellyProduct_of_unit {X : Type (u + 1)} [Category.{u} X] [Preadditive X]
    [Linear k X] [IsLocallyPresentable.{u} X] (T : ModuleCat.{u} k ⥤ X ⥤ X)
    (hT : IsCocontinuousBilinear k T) (e : T.obj (ModuleCat.of k k) ≅ 𝟭 X) :
    IsDeligneKellyProduct k T where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := hT
  isEquivalence L _ _ _ _ := by
    have hT₁ := fun x => (hT.2 x).1
    have hT₂ := fun x => (hT.2 x).2.1
    have hT₃ := fun x => (hT.2 x).2.2
    exact
      { faithful := ⟨fun {G G'} α β h => by
          refine InducedCategory.hom_ext (natTrans_ext_of_app_obj_unit T e fun x => ?_)
          exact congrArg (fun τ => (NatTrans.app (NatTrans.app τ.hom (ModuleCat.of k k)) x)) h⟩
        full := ⟨fun {G G'} θ => by
          have hG := G.property.2.2
          obtain ⟨α, hα⟩ := exists_natTrans_app_obj T e G.obj G'.obj θ.hom
          refine ⟨ObjectProperty.homMk α, InducedCategory.hom_ext ?_⟩
          ext V x
          exact hα V x⟩
        essSurj := ⟨fun F => by
          have h₁ := (F.property.1 (ModuleCat.of k k)).1
          have h₂ := (F.property.1 (ModuleCat.of k k)).2.1
          have h₃ := (F.property.1 (ModuleCat.of k k)).2.2
          have h₄ := fun x => (F.property.2 x).1
          have h₅ := fun x => (F.property.2 x).2.1
          have h₆ := fun x => (F.property.2 x).2.2
          obtain ⟨i⟩ := nonempty_comp_iso_of_unit T e F.obj
          exact ⟨⟨F.obj.obj (ModuleCat.of k k), F.property.1 _⟩, ⟨ObjectProperty.isoMk _ i⟩⟩⟩ }

/-- The tensor product of vector spaces, as a functor on pairs, exhibits the category of
vector spaces as the Deligne–Kelly product of two copies of itself. -/
theorem isDeligneKellyProduct_curry_tensor_moduleCat :
    IsDeligneKellyProduct k (Functor.curry.obj (tensor (ModuleCat.{u} k))) := by
  have := (isPrTensor_moduleCat k).locallyPresentable
  have hC := (isPrTensor_moduleCat k).isCocontinuousBilinear_curriedTensor
  refine isDeligneKellyProduct_of_unit k _ ⟨fun V => ?_, fun W => ?_⟩
    (NatIso.ofComponents (fun W => λ_ W) (fun f => by
      dsimp
      rw [id_tensorHom]
      exact leftUnitor_naturality f))
  · obtain ⟨h₁, h₂, h₃⟩ := hC.1 V
    let e : (curriedTensor (ModuleCat.{u} k)).obj V ≅
        (Functor.curry.obj (tensor (ModuleCat.{u} k))).obj V :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩
  · obtain ⟨h₁, h₂, h₃⟩ := hC.2 W
    let e : (curriedTensor (ModuleCat.{u} k)).flip.obj W ≅
        (Functor.curry.obj (tensor (ModuleCat.{u} k))).flip.obj W :=
      NatIso.ofComponents (fun _ => Iso.refl _) (fun f => by simp)
    exact ⟨Functor.additive_of_iso e, Functor.linear_of_iso k e, preservesColimits_of_natIso e⟩

/-- The tensor product functor presents the tensor category of vector spaces as a product of
itself with itself. -/
noncomputable def vectProduct :
    TensCat.Product (BrTensCat.vect k).toTensCat (BrTensCat.vect k).toTensCat
      (BrTensCat.vect k).toTensCat where
  functor := tensor (ModuleCat.{u} k)
  monoidal := (inferInstance : (tensor (ModuleCat.{u} k)).Monoidal)
  isDeligneKellyProduct := isDeligneKellyProduct_curry_tensor_moduleCat k

end PrTensorLemmas
