import Canon.Other.Proofs.Category.DeligneKellyProduct
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.TestCategories

/-!
# Uniqueness of balanced Deligne–Kelly products

Two balanced Deligne–Kelly products of the same module categories are equivalent by a
cocontinuous linear functor that carries one balanced functor to the other.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v w₁ u₁ u₂ u u'

variable {k : Type w} [CommRing k]
  {A : Type w₁} [Category.{v} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type u₂} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

namespace BalancedFunctor

section

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear k Q]

/-- A balanced transformation followed by a right exact linear functor. -/
@[simps]
def postcompMap {B B' : BalancedFunctor k A M N P} (η : B ⟶ B')
    (G : RightExactLinearFunctor k P Q) : B.postcompObj G ⟶ B'.postcompObj G where
  toNatTrans := Functor.whiskerRight η.toNatTrans _
  comm m c n := by
    simp [postcompObj, ← Functor.map_comp, η.comm]

/-- Isomorphic balanced functors stay isomorphic after a right exact linear functor. -/
def postcompMapIso {B B' : BalancedFunctor k A M N P} (η : B ≅ B')
    (G : RightExactLinearFunctor k P Q) : B.postcompObj G ≅ B'.postcompObj G where
  hom := postcompMap η.hom G
  inv := postcompMap η.inv G
  hom_inv_id := hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
    (G.obj.map_comp _ _).symm.trans ((congrArg (fun t : B ⟶ B ↦
      G.obj.map ((t.toNatTrans.app m).app n)) η.hom_inv_id).trans (G.obj.map_id _)))))
  inv_hom_id := hom_ext (NatTrans.ext (funext fun m ↦ NatTrans.ext (funext fun n ↦
    (G.obj.map_comp _ _).symm.trans ((congrArg (fun t : B' ⟶ B' ↦
      G.obj.map ((t.toNatTrans.app m).app n)) η.inv_hom_id).trans (G.obj.map_id _)))))

variable {R : Type*} [Category.{v} R] [Preadditive R] [Linear k R]

/-- Following a balanced functor with a composite is following it with one functor, then the
other. -/
@[simps!]
def postcompObjCompIso (B : BalancedFunctor k A M N P) (F : RightExactLinearFunctor k P Q)
    (G : RightExactLinearFunctor k Q R) (h : IsRightExactLinear k (F.obj ⋙ G.obj)) :
    B.postcompObj (⟨_, h⟩ : RightExactLinearFunctor k P R) ≅
      (B.postcompObj F).postcompObj G where
  hom :=
    { toNatTrans := { app := fun m ↦ { app := fun n ↦ 𝟙 _
                                       naturality := fun _ _ _ ↦ by simp [postcompObj] }
                      naturality := fun _ _ _ ↦ by ext; simp [postcompObj] }
      comm := fun _ _ _ ↦ by simp [postcompObj] }
  inv :=
    { toNatTrans := { app := fun m ↦ { app := fun n ↦ 𝟙 _
                                       naturality := fun _ _ _ ↦ by simp [postcompObj] }
                      naturality := fun _ _ _ ↦ by ext; simp [postcompObj] }
      comm := fun _ _ _ ↦ by simp [postcompObj] }
  hom_inv_id := hom_ext (NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Category.id_comp _)))
  inv_hom_id := hom_ext (NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Category.id_comp _)))

/-- Following a balanced functor with the identity changes nothing. -/
@[simps!]
def postcompObjIdIso (B : BalancedFunctor k A M N P) (h : IsRightExactLinear k (𝟭 P)) :
    B.postcompObj (⟨_, h⟩ : RightExactLinearFunctor k P P) ≅ B where
  hom :=
    { toNatTrans := { app := fun m ↦ { app := fun n ↦ 𝟙 _
                                       naturality := fun _ _ _ ↦ by simp [postcompObj] }
                      naturality := fun _ _ _ ↦ by ext; simp [postcompObj] }
      comm := fun _ _ _ ↦ by simp [postcompObj] }
  inv :=
    { toNatTrans := { app := fun m ↦ { app := fun n ↦ 𝟙 _
                                       naturality := fun _ _ _ ↦ by simp [postcompObj] }
                      naturality := fun _ _ _ ↦ by ext; simp [postcompObj] }
      comm := fun _ _ _ ↦ by simp [postcompObj] }
  hom_inv_id := hom_ext (NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Category.id_comp _)))
  inv_hom_id := hom_ext (NatTrans.ext (funext fun _ ↦ NatTrans.ext (funext fun _ ↦
    Category.id_comp _)))

end

/-- The identity, as a cocontinuous linear functor. -/
abbrev idCocontinuous (P : Type u) [Category.{v} P] [Preadditive P] [Linear k P] :
    CocontinuousLinearFunctor k P P :=
  ⟨𝟭 P, inferInstance, inferInstance, inferInstance⟩

/-- A cocontinuous linear functor as a right exact linear one. -/
abbrev rightExactOfCocontinuous {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    {Q : Type u'} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    (G : CocontinuousLinearFunctor k P Q) : RightExactLinearFunctor k P Q :=
  ⟨G.obj, G.property.isRightExactLinear k⟩

variable {P Q : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [Category.{v} Q] [Preadditive Q] [Linear k Q]

/-- Two balanced Deligne–Kelly products of the same module categories are equivalent, compatibly
with their balanced functors. -/
theorem IsBalancedDeligneKellyProduct.exists_equivalence {B : BalancedFunctor k A M N P}
    {B' : BalancedFunctor k A M N Q} (h : B.IsBalancedDeligneKellyProduct)
    (h' : B'.IsBalancedDeligneKellyProduct) :
    ∃ (e : P ≌ Q) (he : IsCocontinuousLinear k e.functor),
      Nonempty (B.postcompObj (rightExactOfCocontinuous ⟨e.functor, he⟩) ≅ B') := by
  -- a pair of comparisons composes to the identity, since it does so on pure tensors
  have key : ∀ {R S : Type u} [Category.{v} R] [Preadditive R] [Linear k R] [Category.{v} S]
      [Preadditive S] [Linear k S] {C : BalancedFunctor k A M N R} {D : BalancedFunctor k A M N S}
      (_ : C.IsBalancedDeligneKellyProduct) (a : CocontinuousLinearFunctor k R S)
      (b : CocontinuousLinearFunctor k S R),
      (C.postcompObj (rightExactOfCocontinuous a) ≅ D) →
      (D.postcompObj (rightExactOfCocontinuous b) ≅ C) → Nonempty (a.obj ⋙ b.obj ≅ 𝟭 R) :=
    fun {R S} _ _ _ _ _ _ {C D} hC a b ja jb ↦ by
    have := hC.isLocallyPresentable
    have := hC.isEquivalence_small R
    obtain ⟨_, _, _⟩ := a.property
    obtain ⟨_, _, _⟩ := b.property
    let c : CocontinuousLinearFunctor k R R :=
      ⟨a.obj ⋙ b.obj, inferInstance, inferInstance, inferInstance⟩
    let j : C.postcompObj (rightExactOfCocontinuous c) ≅
        C.postcompObj (rightExactOfCocontinuous (idCocontinuous R)) :=
      (postcompObjCompIso C (rightExactOfCocontinuous a) (rightExactOfCocontinuous b)
        (rightExactOfCocontinuous c).property) ≪≫
      postcompMapIso ja (rightExactOfCocontinuous b) ≪≫ jb ≪≫
      (postcompObjIdIso C (rightExactOfCocontinuous (idCocontinuous R)).property).symm
    let e : (cocontinuousPostcomp (B := C) hC.isCocontinuousBilinear R).obj c ≅
        (cocontinuousPostcomp hC.isCocontinuousBilinear R).obj (idCocontinuous R) :=
      ObjectProperty.isoMk _ j
    exact ⟨(ObjectProperty.ι _).mapIso
      ((cocontinuousPostcomp hC.isCocontinuousBilinear R).preimageIso e)⟩
  have := h.isLocallyPresentable
  have := h'.isLocallyPresentable
  have := h.isEquivalence_small Q
  have := h'.isEquivalence_small P
  let Φ := cocontinuousPostcomp h.isCocontinuousBilinear Q
  let Φ' := cocontinuousPostcomp h'.isCocontinuousBilinear P
  let g := Φ.objPreimage ⟨B', h'.isCocontinuousBilinear⟩
  let g' := Φ'.objPreimage ⟨B, h.isCocontinuousBilinear⟩
  let i : B.postcompObj (rightExactOfCocontinuous g) ≅ B' :=
    (ObjectProperty.ι _).mapIso (Φ.objObjPreimageIso ⟨B', h'.isCocontinuousBilinear⟩)
  let i' : B'.postcompObj (rightExactOfCocontinuous g') ≅ B :=
    (ObjectProperty.ι _).mapIso (Φ'.objObjPreimageIso ⟨B, h.isCocontinuousBilinear⟩)
  obtain ⟨u⟩ := key h g g' i i'
  obtain ⟨u'⟩ := key h' g' g i' i
  exact ⟨CategoryTheory.Equivalence.mk g.obj g'.obj u.symm u', g.property, ⟨i⟩⟩

end BalancedFunctor

end Canon
