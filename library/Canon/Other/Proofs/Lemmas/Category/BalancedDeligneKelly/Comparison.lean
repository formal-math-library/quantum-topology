import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.FreeFactor
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.OfIso
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.BalancedUnique
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories

/-!
# Recognising balanced Deligne–Kelly products by a comparison

A balanced functor into a locally presentable category is a balanced Deligne–Kelly product if a
fully faithful cocontinuous linear functor carries it to one.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon.BalancedFunctor.IsBalancedDeligneKellyProduct

universe w v u u₁ u₂ u₃

variable {k : Type w} [CommRing k] {A : Type u₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₂} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₃} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P P₀ : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [Category.{v} P₀] [Preadditive P₀] [Linear k P₀]
  {B₀ : BalancedFunctor k A M N P₀} {B : BalancedFunctor k A M N P}

/-- An equivalence carries a balanced Deligne–Kelly product to one. -/
theorem postcompObj (h₀ : B₀.IsBalancedDeligneKellyProduct) [IsLocallyPresentable.{v} P]
    (G : CocontinuousLinearFunctor k P₀ P) [G.obj.IsEquivalence] :
    (B₀.postcompObj (rightExactOfCocontinuous G)).IsBalancedDeligneKellyProduct where
  isLocallyPresentable := inferInstance
  isCocontinuousBilinear := h₀.isCocontinuousBilinear.comp k G.property
  isEquivalence L _ _ _ _ := by
    have := h₀.isEquivalence L
    have := G.property.isEquivalence_precomp L
    refine Functor.isEquivalence_of_iso (F := G.property.precomp L ⋙
      cocontinuousPostcomp h₀.isCocontinuousBilinear L) (NatIso.ofComponents (fun H ↦
        ObjectProperty.isoMk _ (postcompObjCompIso B₀ (rightExactOfCocontinuous G)
          (rightExactOfCocontinuous H) ((G.property.comp H.property).isRightExactLinear k)))
        fun {H H'} f ↦ ?_)
    ext m n
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- A fully faithful cocontinuous linear functor carrying a balanced functor to a balanced
Deligne–Kelly product is an equivalence, as is the extension of that balanced functor along the
product, as soon as the product has its universal property for the source. -/
theorem exists_inverse_comparison (h₀ : B₀.IsBalancedDeligneKellyProduct)
    (hP : (cocontinuousPostcomp h₀.isCocontinuousBilinear P).IsEquivalence)
    (hB : IsCocontinuousBilinear k B.toFunctor) (K : CocontinuousLinearFunctor k P P₀)
    [K.obj.Full] [K.obj.Faithful] (e : B.postcompObj (rightExactOfCocontinuous K) ≅ B₀) :
    K.obj.IsEquivalence ∧ ∃ G : CocontinuousLinearFunctor k P₀ P, G.obj.IsEquivalence ∧
      Nonempty (B₀.postcompObj (rightExactOfCocontinuous G) ≅ B) := by
  have := hP
  have := h₀.isLocallyPresentable
  have := h₀.isEquivalence_small P₀
  let Φ := cocontinuousPostcomp h₀.isCocontinuousBilinear P
  let G := Φ.objPreimage ⟨B, hB⟩
  let i : B₀.postcompObj (rightExactOfCocontinuous G) ≅ B :=
    (ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso ⟨B, hB⟩)
  let GK : CocontinuousLinearFunctor k P₀ P₀ := ⟨_, G.property.comp K.property⟩
  let j : B₀.postcompObj (rightExactOfCocontinuous GK) ≅
      B₀.postcompObj (rightExactOfCocontinuous (idCocontinuous P₀)) :=
    postcompObjCompIso B₀ (rightExactOfCocontinuous G) (rightExactOfCocontinuous K)
      (rightExactOfCocontinuous GK).property ≪≫
    postcompMapIso i (rightExactOfCocontinuous K) ≪≫ e ≪≫
    (postcompObjIdIso B₀ (rightExactOfCocontinuous (idCocontinuous P₀)).property).symm
  let j' : (cocontinuousPostcomp (B := B₀) h₀.isCocontinuousBilinear P₀).obj GK ≅
      (cocontinuousPostcomp h₀.isCocontinuousBilinear P₀).obj (idCocontinuous P₀) :=
    ObjectProperty.isoMk _ j
  let u : G.obj ⋙ K.obj ≅ 𝟭 P₀ := (ObjectProperty.ι _).mapIso
    ((cocontinuousPostcomp h₀.isCocontinuousBilinear P₀).preimageIso j')
  have : K.obj.EssSurj := ⟨fun y ↦ ⟨G.obj.obj y, ⟨u.app y⟩⟩⟩
  have : K.obj.IsEquivalence := { }
  have : (G.obj ⋙ K.obj).IsEquivalence := Functor.isEquivalence_of_iso u.symm
  exact ⟨‹_›, G, Functor.isEquivalence_of_comp_right G.obj K.obj, ⟨i⟩⟩

/-- A balanced functor is a balanced Deligne–Kelly product if a fully faithful cocontinuous linear
functor carries it to one. -/
theorem of_comparison (h₀ : B₀.IsBalancedDeligneKellyProduct) [IsLocallyPresentable.{v} P]
    (hB : IsCocontinuousBilinear k B.toFunctor) (K : CocontinuousLinearFunctor k P P₀)
    [K.obj.Full] [K.obj.Faithful] (e : B.postcompObj (rightExactOfCocontinuous K) ≅ B₀) :
    B.IsBalancedDeligneKellyProduct := by
  obtain ⟨-, G, _, ⟨i⟩⟩ := exists_inverse_comparison h₀ (h₀.isEquivalence_small P) hB K e
  exact (h₀.postcompObj G).of_iso i hB

end Canon.BalancedFunctor.IsBalancedDeligneKellyProduct
