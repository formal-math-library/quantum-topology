/-
Unit laws and uniqueness of the relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.TensorCat.BimoduleBalancedUnit
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.PrTensor.Bimodule
import Canon.TensorCat.BimoduleBalancedAction
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The relative Deligne–Kelly tensor product: unit laws and uniqueness

* `PrTensor.isRelativeDeligneKellyProduct_ofLeftAction`,
  `PrTensor.isRelativeDeligneKellyProduct_ofRightAction`: the action functors `C × N → N` and
  `M × C → M` of locally presentable module categories are universal cocontinuous balanced
  functors, the unit laws `C ⊠_C N ≃ N` and `M ⊠_C C ≃ M`.
* `PrTensor.IsRelativeDeligneKellyProduct.exists_factorization`, `natTrans_ext`,
  `factorization_unique`: the universal property in elementary terms.
* `PrTensor.IsRelativeDeligneKellyProduct.exists_equivalence`: two relative Deligne–Kelly
  tensor products of the same module categories are equivalent, compatibly with the
  universal balanced functors.
* `PrTensor.BimodCatB.Composite.ofLeftAction`, `PrTensor.BimodCatB.Composite.ofRightAction`:
  the regular bimodule category is a unit for the composition of bimodule categories.
* `PrTensor.BimodCatB.Composite.tensorUnitHom`,
  `PrTensor.BimodCatB.Composite.isEquivalence_tensorUnit`: in any composite of `M` with the
  regular bimodule category, `m ↦ m ⊠ 𝟙` is a 1-morphism from `M` to the composite, and an
  equivalence of the underlying categories.
* `PrTensor.BimodCatB.scalar M z`: the scalar `z` as a 3-endomorphism of the identity
  2-morphism of a bimodule category; on the regular bimodule category of vector spaces these
  are all the 3-endomorphisms, one for each scalar.
* `PrTensor.BimodCatB.tensorRightHom A w`: tensoring on the right with an object of a braided
  tensor category, as a 2-endomorphism of its regular bimodule category, and
  `PrTensor.BimodCatB.tensorRightHomMap f`: a morphism `f : w ⟶ w'` as a 3-morphism between
  two of them; `PrTensor.tensorRight_app_eq_whiskerLeft_of_associator`: there are no others.
-/

namespace PrTensor

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section unitLaws

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C] [Preadditive C] [Linear k C]

/-- The left unit law `C ⊠_C N ≃ N`: the action functor `C × N → N` of a locally presentable
left module category whose action is cocontinuous and linear in each variable, balanced by
the associator of the action, exhibits `N` as a relative Deligne–Kelly tensor product of `C`
and `N` over `C`. -/
theorem isRelativeDeligneKellyProduct_ofLeftAction {N : Type (u + 1)} [Category.{u} N]
    [Preadditive N] [Linear k N] [MonoidalLeftAction C N] (hN : IsLocallyPresentable.{u} N)
    (h : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction C N)) :
    IsRelativeDeligneKellyProduct k
      (BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear) where
  isLocallyPresentable := hN
  isCocontinuousBilinear := h
  isEquivalence L _ _ _ _ := by
    have := BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence
      (k := k) (C := C) (N := N) (L := L) h.isRightExactBilinear
    let Φ := postcompBalanced k L (BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear) h
    have e : Φ ⋙ (cocontinuousBalanced k C C N L).ι ≅
        ObjectProperty.ιOfLE
            (show cocontinuousLinear k N L ≤ TensorCat.rightExactLinear k N L from
              fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙
          (BalancedFunctor.ofLeftAction k C N h.isRightExactBilinear).postcompFunctor L :=
      Iso.refl _
    have hfaith : Φ.Faithful := Functor.Faithful.of_comp_iso e
    have hfull : Φ.Full := Functor.Full.of_comp_faithful_iso e
    refine { faithful := hfaith, full := hfull, essSurj := ⟨fun F => ?_⟩ }
    exact ⟨⟨F.obj.functor.obj (𝟙_ C), F.property.1 (𝟙_ C)⟩,
      ⟨ObjectProperty.isoMk _
        (BalancedFunctor.ofLeftActionPostcompIso h.isRightExactBilinear F.obj)⟩⟩

/-- The right unit law `M ⊠_C C ≃ M`: the action functor `M × C → M` of a locally
presentable right module category whose action is cocontinuous and linear in each variable,
balanced by the inverse associator of the action, exhibits `M` as a relative Deligne–Kelly
tensor product of `M` and `C` over `C`. -/
theorem isRelativeDeligneKellyProduct_ofRightAction {M : Type (u + 1)} [Category.{u} M]
    [Preadditive M] [Linear k M] [MonoidalRightAction C M] (hM : IsLocallyPresentable.{u} M)
    (h : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C M)) :
    IsRelativeDeligneKellyProduct k
      (BalancedFunctor.ofRightAction k C M h.isRightExactBilinear) where
  isLocallyPresentable := hM
  isCocontinuousBilinear := ⟨h.2, h.1⟩
  isEquivalence L _ _ _ _ := by
    have := BalancedFunctor.ofRightAction_postcompFunctor_isEquivalence
      (k := k) (C := C) (M := M) (L := L) h.isRightExactBilinear
    let Φ := postcompBalanced k L (BalancedFunctor.ofRightAction k C M h.isRightExactBilinear)
      ⟨h.2, h.1⟩
    have e : Φ ⋙ (cocontinuousBalanced k C M C L).ι ≅
        ObjectProperty.ιOfLE
            (show cocontinuousLinear k M L ≤ TensorCat.rightExactLinear k M L from
              fun _ hG => IsCocontinuousLinear.isRightExactLinear k hG) ⋙
          (BalancedFunctor.ofRightAction k C M h.isRightExactBilinear).postcompFunctor L :=
      Iso.refl _
    have hfaith : Φ.Faithful := Functor.Faithful.of_comp_iso e
    have hfull : Φ.Full := Functor.Full.of_comp_faithful_iso e
    refine { faithful := hfaith, full := hfull, essSurj := ⟨fun F => ?_⟩ }
    exact ⟨⟨F.obj.functor.flip.obj (𝟙_ C), F.property.2 (𝟙_ C)⟩,
      ⟨ObjectProperty.isoMk _
        (BalancedFunctor.ofRightActionPostcompIso h.isRightExactBilinear F.obj)⟩⟩

end unitLaws

section universal

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']

/-- A balanced functor followed by two right exact linear functors in turn is the balanced
functor followed by their composite. -/
def postcompCompIso (B : BalancedFunctor k C M N Q) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] (G : Q ⥤ Q') (hG : IsRightExactLinear k G) (G' : Q' ⥤ L)
    (hG' : IsRightExactLinear k G') :
    B.postcomp (G ⋙ G') (hG.comp hG') ≅ (B.postcomp G hG).postcomp G' hG' :=
  BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
    change G'.map (G.map (B.balancing m c n).hom) ≫ 𝟙 _ =
      𝟙 _ ≫ G'.map (G.map (B.balancing m c n).hom)
    rw [Category.comp_id, Category.id_comp]

/-- A balanced functor followed by the identity functor is the balanced functor. -/
def postcompIdIso (B : BalancedFunctor k C M N Q) :
    B.postcomp (𝟭 Q) isRightExactLinear_id ≅ B :=
  BalancedFunctor.isoMk (Iso.refl _) fun m c n => by
    change (B.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (B.balancing m c n).hom
    rw [Category.comp_id, Category.id_comp]

namespace IsRelativeDeligneKellyProduct

/-- The factorization property: every cocontinuous balanced functor from `M × N` to a
locally presentable category is isomorphic, as a balanced functor, to the universal one
followed by a cocontinuous linear functor. -/
theorem exists_factorization {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L]
    (F : BalancedFunctor k C M N L) (hF : IsCocontinuousBilinear k F.functor) :
    ∃ (G : Q ⥤ L) (hG : IsCocontinuousLinear k G),
      Nonempty (B.postcomp G hG.isRightExactLinear ≅ F) := by
  have := h.isEquivalence L
  let Φ := postcompBalanced k L B h.isCocontinuousBilinear
  let Y : (cocontinuousBalanced k C M N L).FullSubcategory := ⟨F, hF⟩
  exact ⟨(Φ.objPreimage Y).obj, (Φ.objPreimage Y).property,
    ⟨(cocontinuousBalanced k C M N L).ι.mapIso (Φ.objObjPreimageIso Y)⟩⟩

/-- The objects `B (m, n)` detect natural transformations: two transformations between
cocontinuous linear functors on a relative Deligne–Kelly tensor product that agree on these
objects are equal. -/
theorem natTrans_ext {B : BalancedFunctor k C M N Q} (h : IsRelativeDeligneKellyProduct k B)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G') (θ θ' : G ⟶ G')
    (hθ : ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = θ'.app ((B.functor.obj m).obj n)) : θ = θ' := by
  have := h.isEquivalence L
  let Φ := postcompBalanced k L B h.isCocontinuousBilinear
  let a : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ
  let a' : (⟨G, hG⟩ : (cocontinuousLinear k Q L).FullSubcategory) ⟶ ⟨G', hG'⟩ :=
    ObjectProperty.homMk θ'
  have e : Φ.map a = Φ.map a' := by
    apply ObjectProperty.hom_ext
    apply BalancedFunctor.Hom.ext
    ext m n
    exact hθ m n
  exact congrArg (fun t => t.hom) (Φ.map_injective e)

/-- The factorization is unique up to isomorphism: two cocontinuous linear functors with
isomorphic composites with the universal balanced functor are isomorphic. -/
theorem factorization_unique {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (e : B.postcomp G hG.isRightExactLinear ≅ B.postcomp G' hG'.isRightExactLinear) :
    Nonempty (G ≅ G') := by
  have := h.isEquivalence L
  let Φ := postcompBalanced k L B h.isCocontinuousBilinear
  exact ⟨(cocontinuousLinear k Q L).ι.mapIso
    (Φ.preimageIso (X := ⟨G, hG⟩) (Y := ⟨G', hG'⟩) (ObjectProperty.isoMk _ e))⟩

/-- Every balanced transformation between two composites of a universal balanced functor
with cocontinuous linear functors is induced by exactly one natural transformation of these
functors. -/
theorem existsUnique_natTrans {B : BalancedFunctor k C M N Q}
    (h : IsRelativeDeligneKellyProduct k B) {L : Type (u + 1)} [Category.{u} L]
    [Preadditive L] [Linear k L] [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (β : B.postcomp G hG.isRightExactLinear ⟶ B.postcomp G' hG'.isRightExactLinear) :
    ∃! θ : G ⟶ G', ∀ (m : M) (n : N),
      θ.app ((B.functor.obj m).obj n) = (β.natTrans.app m).app n := by
  have := h.isEquivalence L
  let Φ := postcompBalanced k L B h.isCocontinuousBilinear
  obtain ⟨a, ha⟩ := Φ.map_surjective
    (show Φ.obj ⟨G, hG⟩ ⟶ Φ.obj ⟨G', hG'⟩ from ObjectProperty.homMk β)
  have ha' : ∀ (m : M) (n : N),
      a.hom.app ((B.functor.obj m).obj n) = (β.natTrans.app m).app n := fun m n =>
    congrArg (fun t => (t.hom.natTrans.app m).app n) ha
  refine ⟨a.hom, ha', fun θ hθ => ?_⟩
  exact natTrans_ext h hG hG' θ a.hom fun m n => by rw [hθ, ha']

/-- The relative Deligne–Kelly tensor product is unique up to equivalence: two universal
cocontinuous balanced functors out of `M × N` differ by a cocontinuous linear equivalence of
their targets. -/
theorem exists_equivalence {B : BalancedFunctor k C M N Q} {B' : BalancedFunctor k C M N Q'}
    (h : IsRelativeDeligneKellyProduct k B) (h' : IsRelativeDeligneKellyProduct k B') :
    ∃ (e : Q ≌ Q') (he : IsCocontinuousLinear k e.functor),
      Nonempty (B.postcomp e.functor he.isRightExactLinear ≅ B') := by
  have := h.isLocallyPresentable
  have := h'.isLocallyPresentable
  obtain ⟨G, hG, ⟨φ⟩⟩ := h.exists_factorization B' h'.isCocontinuousBilinear
  obtain ⟨G', hG', ⟨φ'⟩⟩ := h'.exists_factorization B h.isCocontinuousBilinear
  have e₁ : B.postcomp (G ⋙ G') (hG.comp k hG').isRightExactLinear ≅
      B.postcomp (𝟭 Q) (isCocontinuousLinear_id k).isRightExactLinear :=
    postcompCompIso B G hG.isRightExactLinear G' hG'.isRightExactLinear ≪≫
      BalancedFunctor.postcompIso φ G' hG'.isRightExactLinear ≪≫ φ' ≪≫ (postcompIdIso B).symm
  have e₂ : B'.postcomp (G' ⋙ G) (hG'.comp k hG).isRightExactLinear ≅
      B'.postcomp (𝟭 Q') (isCocontinuousLinear_id k).isRightExactLinear :=
    postcompCompIso B' G' hG'.isRightExactLinear G hG.isRightExactLinear ≪≫
      BalancedFunctor.postcompIso φ' G hG.isRightExactLinear ≪≫ φ ≪≫ (postcompIdIso B').symm
  obtain ⟨η⟩ := h.factorization_unique (hG.comp k hG') (isCocontinuousLinear_id k) e₁
  obtain ⟨ε⟩ := h'.factorization_unique (hG'.comp k hG) (isCocontinuousLinear_id k) e₂
  exact ⟨CategoryTheory.Equivalence.mk G G' η.symm ε, hG, ⟨φ⟩⟩

end IsRelativeDeligneKellyProduct

end universal

section composite

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The right unit law for the composition of bimodule categories: the right action
`M × D → M` presents `M` as the composite of `M` and the regular bimodule category of
`D`. It is reducible, so that the linear structures of the action functor are found for its
functors of one variable. -/
@[reducible]
def BimodCatB.Composite.ofRightAction (M : BimodCatB C D) :
    BimodCatB.Composite M (BimodCatB.regular D) M where
  functor := BalancedFunctor.ofRightAction k D.carrier M.carrier
    M.rightAction_bilinear.isRightExactBilinear
  bimoduleStructure := BalancedFunctor.ofRightAction.bimoduleStructure k C.carrier D.carrier
    M.carrier M.rightAction_bilinear.isRightExactBilinear
  isRelativeDeligneKellyProduct :=
    isRelativeDeligneKellyProduct_ofRightAction M.isLocallyPresentable M.rightAction_bilinear

/-- The left unit law for the composition of bimodule categories: the left action
`C × M → M` presents `M` as the composite of the regular bimodule category of `C` and
`M`. It is reducible, so that the linear structures of the action functor are found for its
functors of one variable. -/
@[reducible]
def BimodCatB.Composite.ofLeftAction (M : BimodCatB C D) :
    BimodCatB.Composite (BimodCatB.regular C) M M where
  functor := BalancedFunctor.ofLeftAction k C.carrier M.carrier
    M.leftAction_bilinear.isRightExactBilinear
  bimoduleStructure := BalancedFunctor.ofLeftAction.bimoduleStructure k C.carrier D.carrier
    M.carrier M.leftAction_bilinear.isRightExactBilinear
  isRelativeDeligneKellyProduct :=
    isRelativeDeligneKellyProduct_ofLeftAction M.isLocallyPresentable M.leftAction_bilinear

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

/-- In a composite with the regular bimodule category of `D`, for every object `n` of `D`
the functor `m ↦ m ⊠ n` commutes with the left actions. This is
`BimodCatB.Composite.leftLinear`, stated for the objects of `D`. -/
instance BimodCatB.Composite.leftLinearRegular {M Q : BimodCatB C D}
    (c : BimodCatB.Composite M (BimodCatB.regular D) Q) (n : D.carrier) :
    Functor.LeftLinear (c.functor.functor.flip.obj n) C.carrier :=
  c.leftLinear n

/-- In a composite with the regular bimodule category of `D`, for every `m` the functor
`n ↦ m ⊠ n` on `D` commutes with the right actions of `D`. This is
`BimodCatB.Composite.rightLinear`, stated for functors on `D`. -/
instance BimodCatB.Composite.rightLinearRegular {M Q : BimodCatB C D}
    (c : BimodCatB.Composite M (BimodCatB.regular D) Q) (m : M.carrier) :
    Functor.RightLinear (c.functor.functor.obj m) D.carrier :=
  c.rightLinear m

/-- For a composite `c` of a bimodule category `M` with the regular bimodule category of `D`,
the functor `m ↦ m ⊠ 𝟙` as a 1-morphism from `M` to the composite `Q`: its left lineators
are those of the composite, and its right lineators are the balancing followed by the
unitors of `D` and the right lineators of the composite
(`TensorCat.BalancedFunctor.tensorUnitBimoduleFunctor`). -/
noncomputable def BimodCatB.Composite.tensorUnitHom {M Q : BimodCatB C D}
    (c : BimodCatB.Composite M (BimodCatB.regular D) Q) : M ⟶ Q :=
  ⟨@BalancedFunctor.tensorUnitBimoduleFunctor k _ C.carrier _ _ D.carrier _ _ _ _ M.carrier _ _ _
      _ _ _ Q.carrier _ _ _ _ _ _ c.functor c.bimoduleStructure.1.1 c.bimoduleStructure.1.2
      c.bimoduleStructure.2,
    (c.isRelativeDeligneKellyProduct.isCocontinuousBilinear.2 (𝟙_ D.carrier)).2.2⟩

/-- The underlying functor of `BimodCatB.Composite.tensorUnitHom` is `m ↦ m ⊠ 𝟙`, its left
lineators are those of the composite, and its right lineators are the balancing followed by
the unitors of `D` and the right lineators of the composite. -/
theorem BimodCatB.Composite.tensorUnitHom_lineators {M Q : BimodCatB C D}
    (c : BimodCatB.Composite M (BimodCatB.regular D) Q) :
    c.tensorUnitHom.toBimoduleFunctor.toFunctor = c.functor.functor.flip.obj (𝟙_ D.carrier) ∧
      (∀ (a : C.carrier) (m : M.carrier),
        δₗ c.tensorUnitHom.toBimoduleFunctor.toFunctor a m =
          δₗ (c.functor.functor.flip.obj (𝟙_ D.carrier)) a m) ∧
      ∀ (m : M.carrier) (d : D.carrier),
        δᵣ c.tensorUnitHom.toBimoduleFunctor.toFunctor m d =
          (c.functor.balancing m d (𝟙_ D.carrier)).hom ≫
            (c.functor.functor.obj m).map ((ρ_ d).hom ≫ (λ_ d).inv) ≫
              δᵣ (c.functor.functor.obj m) (𝟙_ D.carrier) d :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- In a composite of `M` with the regular bimodule category of `D`, the functor
`m ↦ m ⊠ 𝟙` is an equivalence from `M` to the composite. -/
theorem BimodCatB.Composite.isEquivalence_tensorUnit {M Q : BimodCatB C D}
    (c : BimodCatB.Composite M (BimodCatB.regular D) Q) :
    (c.functor.functor.flip.obj (𝟙_ D.carrier)).IsEquivalence := by
  obtain ⟨e, he, ⟨φ⟩⟩ :=
    (BimodCatB.Composite.ofRightAction M).isRelativeDeligneKellyProduct.exists_equivalence
      c.isRelativeDeligneKellyProduct
  let ψ : ∀ m : M.carrier, e.functor.obj (m ⊙ᵣ 𝟙_ D.carrier) ≅
      (c.functor.functor.obj m).obj (𝟙_ D.carrier) :=
    fun m => ((BalancedFunctor.functorIso φ).app m).app (𝟙_ D.carrier)
  have hψ : ∀ {m m' : M.carrier} (f : m ⟶ m'),
      e.functor.map (f ⊵ᵣ 𝟙_ D.carrier) ≫ (ψ m').hom =
        (ψ m).hom ≫ (c.functor.functor.map f).app (𝟙_ D.carrier) :=
    fun f => congrArg (fun t => t.app (𝟙_ D.carrier))
      ((BalancedFunctor.functorIso φ).hom.naturality f)
  have i : e.functor ≅ c.functor.functor.flip.obj (𝟙_ D.carrier) :=
    NatIso.ofComponents (fun m => e.functor.mapIso (ρᵣ m).symm ≪≫ ψ m)
      (fun {m m'} f => by
        have h₂ : e.functor.map f ≫ e.functor.map (ρᵣ m').inv =
            e.functor.map (ρᵣ m).inv ≫ e.functor.map (f ⊵ᵣ 𝟙_ D.carrier) := by
          rw [← Functor.map_comp, ← Functor.map_comp,
            MonoidalRightAction.actionUnitIso_inv_naturality]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc,
          Functor.flip_obj_map]
        rw [reassoc_of% h₂, hψ])
  exact Functor.isEquivalence_of_iso i

end composite

section scalars

variable {k : Type u} [Field k] {C D : TensCat k}

/-- The scalar `z`, as a 3-endomorphism of the identity 2-morphism of a bimodule category
`M`: the bimodule transformation of the identity functor with components `z • 𝟙 m`. -/
def BimodCatB.scalar (M : BimodCatB C D) (z : k) : (𝟙 M : M ⟶ M) ⟶ 𝟙 M :=
  ⟨z • 𝟙 (𝟭 M.carrier), by
    have hl := fun c : C.carrier => (M.leftAction_bilinear.1 c).2.1
    have hr := fun d : D.carrier => (M.rightAction_bilinear.1 d).2.1
    constructor
    · intro c m
      have h := (hl c).map_smul (𝟙 m) z
      change 𝟙 (c ⊙ₗ m) ≫ (c ⊴ₗ (z • 𝟙 m)) = (z • 𝟙 (c ⊙ₗ m)) ≫ 𝟙 (c ⊙ₗ m)
      rw [Category.id_comp, Category.comp_id]
      refine h.trans ?_
      congr 1
      exact MonoidalLeftAction.actionHomRight_id c m
    · intro m d
      have h := (hr d).map_smul (𝟙 m) z
      change 𝟙 (m ⊙ᵣ d) ≫ ((z • 𝟙 m) ⊵ᵣ d) = (z • 𝟙 (m ⊙ᵣ d)) ≫ 𝟙 (m ⊙ᵣ d)
      rw [Category.id_comp, Category.comp_id]
      refine h.trans ?_
      congr 1
      exact MonoidalRightAction.id_actionHomLeft d m⟩

/-- The components of a scalar 3-endomorphism. -/
theorem BimodCatB.scalar_app (M : BimodCatB C D) (z : k) (m : M.carrier) :
    (BimodCatB.scalar M z).1.app m = z • 𝟙 m :=
  rfl

/-- The scalar `1` is the identity 3-morphism. -/
theorem BimodCatB.scalar_one (M : BimodCatB C D) : BimodCatB.scalar M 1 = 𝟙 (𝟙 M) := by
  apply BimoduleFunctor.hom_ext
  ext m
  exact one_smul k (𝟙 m)

/-- Scalar 3-endomorphisms compose as the scalars multiply. -/
theorem BimodCatB.scalar_mul (M : BimodCatB C D) (z z' : k) :
    BimodCatB.scalar M (z * z') = BimodCatB.scalar M z ≫ BimodCatB.scalar M z' := by
  apply BimoduleFunctor.hom_ext
  ext m
  change (z * z') • 𝟙 m = (z • 𝟙 m) ≫ (z' • 𝟙 m)
  rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

/-- On the regular bimodule category of vector spaces distinct scalars give distinct
3-endomorphisms of the identity 2-morphism: they differ at the one-dimensional space. -/
theorem BimodCatB.scalar_injective_vect :
    Function.Injective (BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat)) := by
  intro z z' h
  have h1 : z • 𝟙 (𝟙_ (ModuleCat.{u} k)) = z' • 𝟙 (𝟙_ (ModuleCat.{u} k)) :=
    congrArg (fun η => η.1.app (𝟙_ (ModuleCat.{u} k))) h
  have h2 := congrArg (fun f => ModuleCat.Hom.hom f (1 : k)) h1
  simpa using h2

/-- Every natural transformation from the identity functor of the category of all vector
spaces to itself is multiplication by a scalar: its component at the one-dimensional space
is multiplication by some `z`, and naturality along the maps `k → V`, `1 ↦ v`, carries this
to every space `V`. -/
theorem exists_smul_eq_of_natTrans_id_moduleCat
    (η : 𝟭 (ModuleCat.{u} k) ⟶ 𝟭 (ModuleCat.{u} k)) :
    ∃ z : k, ∀ V : ModuleCat.{u} k, η.app V = z • 𝟙 V := by
  refine ⟨(ModuleCat.Hom.hom (η.app (ModuleCat.of k k)) : k →ₗ[k] k) (1 : k), fun V => ?_⟩
  ext v
  have h := η.naturality (ModuleCat.ofHom (LinearMap.toSpanSingleton k V v))
  have h' := congrArg (fun f => (ModuleCat.Hom.hom f : k →ₗ[k] V) (1 : k)) h
  simp only [Functor.id_obj, Functor.id_map, ModuleCat.hom_comp, LinearMap.coe_comp,
    Function.comp_apply, ModuleCat.hom_ofHom, LinearMap.toSpanSingleton_apply, one_smul] at h'
  refine h'.trans ?_
  simp

/-- Every 3-endomorphism of the identity 2-morphism of the regular bimodule category of
vector spaces is a scalar. -/
theorem BimodCatB.exists_scalar_eq_vect
    (η : (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat) :
        BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶ _) ⟶
      𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :
    ∃ z : k, η = BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat) z := by
  obtain ⟨z, hz⟩ := exists_smul_eq_of_natTrans_id_moduleCat (k := k) η.1
  refine ⟨z, BimoduleFunctor.hom_ext ?_⟩
  ext V
  exact hz V

/-- Every 3-endomorphism of the identity 2-morphism of the regular bimodule category of
vector spaces is the scalar 3-endomorphism of exactly one scalar. -/
theorem BimodCatB.existsUnique_scalar_eq_vect
    (η : (𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat) :
        BimodCatB.regular (BrTensCat.vect k).toTensCat ⟶ _) ⟶
      𝟙 (BimodCatB.regular (BrTensCat.vect k).toTensCat)) :
    ∃! z : k, η = BimodCatB.scalar (BimodCatB.regular (BrTensCat.vect k).toTensCat) z := by
  obtain ⟨z, hz⟩ := BimodCatB.exists_scalar_eq_vect η
  exact ⟨z, hz, fun z' hz' => BimodCatB.scalar_injective_vect (hz'.symm.trans hz)⟩

end scalars

section tensorRight

variable {k : Type u} [Field k] (A : BrTensCat k) (w : A.carrier)

/-- The left lineators of tensoring on the right with `w`: the associators
`(c ⊗ m) ⊗ w ≅ c ⊗ (m ⊗ w)`. -/
@[reducible]
def BrTensCat.tensorRightLeftLinear : (tensorRight w).LeftLinear A.carrier :=
  leftLinearOfLineator (tensorRight w) (fun c m => α_ c m w)
    (fun f m => by
      change ((f ▷ m) ▷ w) ≫ (α_ _ m w).hom = (α_ _ m w).hom ≫ f ▷ (m ⊗ w)
      monoidal)
    (fun c _ _ f => by
      change ((c ◁ f) ▷ w) ≫ (α_ c _ w).hom = (α_ c _ w).hom ≫ c ◁ (f ▷ w)
      monoidal)
    (fun c c' m => by
      change (α_ (c ⊗ c') m w).hom ≫ (α_ c c' (m ⊗ w)).hom =
        ((α_ c c' m).hom ▷ w) ≫ (α_ c (c' ⊗ m) w).hom ≫ c ◁ (α_ c' m w).hom
      monoidal)
    (fun m => by
      change (α_ (𝟙_ A.carrier) m w).hom ≫ (λ_ (m ⊗ w)).hom = (λ_ m).hom ▷ w
      monoidal)

/-- The right lineators of tensoring on the right with `w`: the isomorphisms
`(m ⊗ d) ⊗ w ≅ (m ⊗ w) ⊗ d` that braid the acting object `d` past `w`. -/
@[reducible]
def BrTensCat.tensorRightRightLinear : (tensorRight w).RightLinear A.carrier :=
  rightLinearOfLineator (tensorRight w)
    (fun m d => α_ m d w ≪≫ whiskerLeftIso m (β_ d w) ≪≫ (α_ m w d).symm)
    (fun m _ _ f => by
      change ((m ◁ f) ▷ w) ≫ (α_ m _ w).hom ≫ m ◁ (β_ _ w).hom ≫ (α_ m w _).inv =
        ((α_ m _ w).hom ≫ m ◁ (β_ _ w).hom ≫ (α_ m w _).inv) ≫ (m ⊗ w) ◁ f
      rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp_assoc,
        associator_inv_naturality_right]
      simp only [Category.assoc])
    (fun f d => by
      change ((f ▷ d) ▷ w) ≫ (α_ _ d w).hom ≫ _ ◁ (β_ d w).hom ≫ (α_ _ w d).inv =
        ((α_ _ d w).hom ≫ _ ◁ (β_ d w).hom ≫ (α_ _ w d).inv) ≫ ((f ▷ w) ▷ d)
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left]
      simp only [Category.assoc])
    (fun m d d' => by
      change ((α_ m (d ⊗ d') w).hom ≫ m ◁ (β_ (d ⊗ d') w).hom ≫ (α_ m w (d ⊗ d')).inv) ≫
          (α_ (m ⊗ w) d d').inv =
        ((α_ m d d').inv ▷ w) ≫
          ((α_ (m ⊗ d) d' w).hom ≫ (m ⊗ d) ◁ (β_ d' w).hom ≫ (α_ (m ⊗ d) w d').inv) ≫
            ((α_ m d w).hom ≫ m ◁ (β_ d w).hom ≫ (α_ m w d).inv) ▷ d'
      rw [BraidedCategory.braiding_tensor_left_hom]
      monoidal)
    (fun m => by
      change ((α_ m (𝟙_ A.carrier) w).hom ≫ m ◁ (β_ (𝟙_ A.carrier) w).hom ≫
          (α_ m w (𝟙_ A.carrier)).inv) ≫ (ρ_ (m ⊗ w)).hom = (ρ_ m).hom ▷ w
      rw [braiding_tensorUnit_left]
      monoidal)

/-- Tensoring on the right with an object `w` of a braided tensor category in the
presentable setting, as a bimodule functor from the regular bimodule category to itself: the
left lineator is the associator and the right lineator braids the acting object past `w`. -/
noncomputable def BrTensCat.tensorRightBimoduleFunctor :
    BimoduleFunctor k A.carrier A.carrier A.carrier A.carrier :=
  letI := BrTensCat.tensorRightLeftLinear A w
  letI := BrTensCat.tensorRightRightLinear A w
  { toFunctor := tensorRight w
    isRightExactLinear :=
      (A.isPrTensor.isCocontinuousBilinear_curriedTensor.2 w).isRightExactLinear
    middle := fun c m d => by
      change ((α_ c m d).hom ▷ w) ≫ (α_ c (m ⊗ d) w).hom ≫
          c ◁ ((α_ m d w).hom ≫ m ◁ (β_ d w).hom ≫ (α_ m w d).inv) =
        ((α_ (c ⊗ m) d w).hom ≫ (c ⊗ m) ◁ (β_ d w).hom ≫ (α_ (c ⊗ m) w d).inv) ≫
          ((α_ c m w).hom ▷ d) ≫ (α_ c (m ⊗ w) d).hom
      monoidal }

/-- Tensoring on the right with an object `w` of a braided tensor category, as a 2-morphism
from the regular bimodule category to itself. -/
noncomputable def BimodCatB.tensorRightHom :
    BimodCatB.regular A.toTensCat ⟶ BimodCatB.regular A.toTensCat :=
  ⟨BrTensCat.tensorRightBimoduleFunctor A w,
    (A.isPrTensor.isCocontinuousBilinear_curriedTensor.2 w).2.2⟩

variable {A} in
/-- A morphism `f : w ⟶ w'` of a braided tensor category, as a 3-morphism from tensoring on
the right with `w` to tensoring on the right with `w'`: its components are `m ◁ f`. -/
noncomputable def BimodCatB.tensorRightHomMap {w w' : A.carrier} (f : w ⟶ w') :
    BimodCatB.tensorRightHom A w ⟶ BimodCatB.tensorRightHom A w' :=
  ⟨(tensoringRight A.carrier).map f,
    fun (c m : A.carrier) => by
      change (α_ c m w).hom ≫ c ◁ (m ◁ f) = ((c ⊗ m) ◁ f) ≫ (α_ c m w').hom
      monoidal,
    fun (m d : A.carrier) => by
      change ((α_ m d w).hom ≫ m ◁ (β_ d w).hom ≫ (α_ m w d).inv) ≫ ((m ◁ f) ▷ d) =
        ((m ⊗ d) ◁ f) ≫ (α_ m d w').hom ≫ m ◁ (β_ d w').hom ≫ (α_ m w' d).inv
      rw [Category.assoc, Category.assoc, ← associator_inv_naturality_middle,
        ← MonoidalCategory.whiskerLeft_comp_assoc, ← BraidedCategory.braiding_naturality_right,
        MonoidalCategory.whiskerLeft_comp_assoc, ← associator_naturality_right_assoc]⟩

end tensorRight

/-- A natural transformation from `- ⊗ w` to `- ⊗ w'` that commutes with the associators is
tensoring with a morphism from `w` to `w'`: its component at the unit object, up to the
unitors. -/
theorem tensorRight_app_eq_whiskerLeft_of_associator {C : Type*} [Category C]
    [MonoidalCategory C] {w w' : C} (θ : tensorRight w ⟶ tensorRight w')
    (h : ∀ c m : C, (α_ c m w).hom ≫ c ◁ θ.app m = θ.app (c ⊗ m) ≫ (α_ c m w').hom) (m : C) :
    θ.app m = m ◁ ((λ_ w).inv ≫ θ.app (𝟙_ C) ≫ (λ_ w').hom) := by
  have h₁ := h m (𝟙_ C)
  have h₂ : ((ρ_ m).hom ▷ w) ≫ θ.app m = θ.app (m ⊗ 𝟙_ C) ≫ ((ρ_ m).hom ▷ w') :=
    θ.naturality (ρ_ m).hom
  have h₃ : θ.app (m ⊗ 𝟙_ C) =
      (α_ m (𝟙_ C) w).hom ≫ m ◁ θ.app (𝟙_ C) ≫ (α_ m (𝟙_ C) w').inv := by
    rw [← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₄ : θ.app m = ((ρ_ m).inv ▷ w) ≫ θ.app (m ⊗ 𝟙_ C) ≫ ((ρ_ m).hom ▷ w') := by
    rw [← h₂, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.inv_hom_id,
      MonoidalCategory.id_whiskerRight, Category.id_comp]
  rw [h₄, h₃]
  monoidal

end PrTensor
