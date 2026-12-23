import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorDuality
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Opposite
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.ActionExtension
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Monoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.TensorDuality.VectSide
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.PairAction

/-!
# Moving actions of bimodules to the other side

Along a product `P` of tensor categories `C` and `D`, every bimodule from `C` to the opposite of
`D` is a bimodule from `P` to vector spaces: pairs act on it cocontinuously in each variable, so
the product does. Likewise every bimodule from the opposite of `D` to `C` is a bimodule from vector
spaces to a product of `D` and `C`, as the monoidal opposites form a product too.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear
  monoidalOppositeMonoidalPreadditive monoidalOppositeMonoidalLinear

variable {k : Type w} [Field k] {C D P : TensorCat.{w, w, w + 1} k}

namespace TensorCatBimodule

/-- Pairs act from the left on a bimodule from `C` to the opposite of `D`. -/
@[implicit_reducible]
def pairsAction (E : TensorCatBimodule C D.mop) :
    MonoidalLeftAction (C.carrier × D.carrier) E.carrier :=
  let A := Canon.pairLeftAction k C.carrier D.carrierᴹᵒᵖ E.carrier
  let X (x : C.carrier × D.carrier) : C.carrier × D.carrierᴹᵒᵖᴹᵒᵖ := (x.1, mop (mop x.2))
  let F {x y : C.carrier × D.carrier} (f : x ⟶ y) : X x ⟶ X y := Prod.mkHom f.1 f.2.mop.mop
  { actionObj := fun x m ↦ A.actionObj (X x) m
    actionHomLeft := fun f m ↦ A.actionHomLeft (F f) m
    actionHomRight := fun x _ _ g ↦ A.actionHomRight (X x) g
    actionHom := fun f g ↦ A.actionHom (F f) g
    actionAssocIso := fun x y m ↦ A.actionAssocIso (X x) (X y) m
    actionUnitIso := fun m ↦ A.actionUnitIso m
    actionHom_def := fun f g ↦ A.actionHom_def (F f) g
    actionHomRight_id := fun x m ↦ A.actionHomRight_id (X x) m
    id_actionHomLeft := fun x m ↦ A.id_actionHomLeft (X x) m
    actionHom_comp := fun f₁ f₂ g₁ g₂ ↦ A.actionHom_comp (F f₁) (F f₂) g₁ g₂
    actionAssocIso_hom_naturality := fun f g h ↦ A.actionAssocIso_hom_naturality (F f) (F g) h
    actionUnitIso_hom_naturality := fun h ↦ A.actionUnitIso_hom_naturality h
    whiskerLeft_actionHomLeft := fun x _ _ g m ↦ A.whiskerLeft_actionHomLeft (X x) (F g) m
    whiskerRight_actionHomLeft := fun y f m ↦ A.whiskerRight_actionHomLeft (X y) (F f) m
    associator_actionHom := fun x y z m ↦ A.associator_actionHom (X x) (X y) (X z) m
    leftUnitor_actionHom := fun x m ↦ A.leftUnitor_actionHom (X x) m
    rightUnitor_actionHom := fun x m ↦ A.rightUnitor_actionHom (X x) m }

/-- The left action of pairs is cocontinuous and linear in the object acted on. -/
theorem isCocontinuousLinear_pairLeft (E : TensorCatBimodule C D.mop)
    (x : C.carrier × D.carrier) :
    letI := E.pairsAction
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft E.carrier x) := by
  have h₁ := BimoduleCategory.left_actionLeft (k := k) (D := D.carrierᴹᵒᵖ) (M := E.carrier) x.1
  have h₂ := BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := E.carrier) (mop x.2)
  exact IsCocontinuousLinear.comp (F := MonoidalLeftAction.actionLeft E.carrier x.1)
    (G := MonoidalRightAction.actionRight E.carrier (mop x.2))
    ⟨h₁.additive, h₁.linear, E.preservesColimits_left x.1⟩
    ⟨h₂.additive, h₂.linear, E.preservesColimits_right (mop x.2)⟩

/-- The left action of pairs is cocontinuous and linear in each object of the pair. -/
theorem isCocontinuousBilinear_pairLeft (E : TensorCatBimodule C D.mop) (m : E.carrier) :
    letI := E.pairsAction
    IsCocontinuousBilinear k
      (Functor.curry.obj ((curriedAction (C.carrier × D.carrier) E.carrier).flip.obj m)) := by
  let := E.pairsAction
  refine ⟨fun c ↦ ?_, fun d ↦ ?_⟩
  · have h := BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) (D := D.carrierᴹᵒᵖ)
      (c ⊙ₗ m : E.carrier)
    refine (IsCocontinuousLinear.mop_comp (k := k)
      (F := MonoidalRightAction.actionLeft D.carrierᴹᵒᵖ (c ⊙ₗ m : E.carrier))
      ⟨h.additive, h.linear, E.preservesColimits_right' (c ⊙ₗ m)⟩).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {d d'} g ↦ ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change _ = (𝟙 c ⊵ₗ m) ⊵ᵣ mop d ≫ (c ⊙ₗ m) ⊴ᵣ g.mop
    simp only [MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp]
    rfl
  · have h₁ := BimoduleCategory.left_actionRight (k := k) (C := C.carrier) (D := D.carrierᴹᵒᵖ) m
    have h₂ := BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := E.carrier) (mop d)
    refine (IsCocontinuousLinear.comp (F := MonoidalLeftAction.actionRight C.carrier m)
      (G := MonoidalRightAction.actionRight E.carrier (mop d))
      ⟨h₁.additive, h₁.linear, E.preservesColimits_left' m⟩
      ⟨h₂.additive, h₂.linear, E.preservesColimits_right (mop d)⟩).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c c'} f ↦ ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (f ⊵ₗ m) ⊵ᵣ mop d = (f ⊵ₗ m) ⊵ᵣ mop d ≫ (c' ⊙ₗ m) ⊴ᵣ 𝟙 (mop d)
    simp

end TensorCatBimodule

/-- Every bimodule from `C` to the opposite of `D` moves to the left along a product of `C` and
`D`. -/
theorem TensorCatProduct.exists_leftFlip (π : TensorCatProduct C D P)
    (E : TensorCatBimodule C D.mop) :
    ∃ E' : TensorCatBimodule P (BraidedTensorCat.vect k).toTensorCat,
      Nonempty (TensorCatBimodule.LeftFlip π.box E E') := by
  let := E.pairsAction
  have := E.isLocallyPresentable
  obtain ⟨A, hA₁, hA₂, θ, hθ₁, hθ₂, hθ₃, hθ₄⟩ := π.isDeligneKellyProduct.exists_action
    (M := E.carrier) P.isCocontinuousLinear_tensorLeft P.isCocontinuousLinear_tensorRight
    E.isCocontinuousLinear_pairLeft E.isCocontinuousBilinear_pairLeft
  let := A
  obtain ⟨R, hR₁, hR₂⟩ := D.mop.exists_rightAction_vect (M := E.carrier)
    (fun d ↦
      have h := BimoduleCategory.right_actionRight (k := k) (C := C.carrier) (M := E.carrier) d
      ⟨h.additive, h.linear, E.preservesColimits_right d⟩)
    (fun m ↦
      have h := BimoduleCategory.right_actionLeft (k := k) (C := C.carrier) (D := D.carrierᴹᵒᵖ) m
      ⟨h.additive, h.linear, E.preservesColimits_right' m⟩)
  let := R
  obtain ⟨B⟩ := nonempty_bimoduleCategory_moduleCat hA₁ hA₂ hR₁ hR₂
  refine ⟨{ toPresentableLinearCategory := E.toPresentableLinearCategory
            leftAction := A
            rightAction := R
            bimodule := B
            preservesColimits_left := fun p ↦ (hA₁ p).preservesColimits
            preservesColimits_left' := fun m ↦ (hA₂ m).preservesColimits
            preservesColimits_right := fun V ↦ (hR₁ V).preservesColimits
            preservesColimits_right' := fun m ↦ (hR₂ m).preservesColimits }, ⟨?_⟩⟩
  refine
    { equiv := CategoryTheory.Equivalence.refl
      linear := inferInstanceAs ((𝟭 E.carrier).Linear k)
      iso := fun c d m ↦ θ (c, d) m
      naturality_left := fun {c c'} f d m ↦ ?_
      naturality_right := fun c {d d'} g m ↦ ?_
      naturality := fun c d {m m'} g ↦ hθ₂ (c, d) g
      assoc := fun c c' d d' m ↦ hθ₃ (c, d) (c', d') m
      unit := fun m ↦ hθ₄ m }
  · refine Eq.trans ?_ (hθ₁ (Prod.mkHom f (𝟙 d)) m)
    refine congrArg (· ≫ (θ (c', d) m).hom) ?_
    change (f ⊵ₗ m) ⊵ᵣ mop d = (f ⊵ₗ m) ⊵ᵣ mop d ≫ (c' ⊙ₗ m) ⊴ᵣ 𝟙 (mop d)
    simp
  · refine Eq.trans ?_ (hθ₁ (Prod.mkHom (𝟙 c) g) m)
    refine congrArg (· ≫ (θ (c, d') m).hom) ?_
    change (c ⊙ₗ m) ⊴ᵣ g.mop = (𝟙 c ⊵ₗ m) ⊵ᵣ mop d ≫ (c ⊙ₗ m) ⊴ᵣ g.mop
    simp

/-- The functor on pairs of a product, read on the monoidal opposites, is monoidal. -/
@[implicit_reducible]
def mopBoxMonoidal (box : C.carrier × D.carrier ⥤ P.carrier) [box.Monoidal] :
    ((unmopFunctor C.carrier).prod (unmopFunctor D.carrier) ⋙ box ⋙
      mopFunctor P.carrier).Monoidal :=
  let u (x : C.carrierᴹᵒᵖ × D.carrierᴹᵒᵖ) : C.carrier × D.carrier := (x.1.unmop, x.2.unmop)
  Functor.CoreMonoidal.toMonoidal
    { εIso := (mopFunctor P.carrier).mapIso (Functor.Monoidal.εIso box)
      μIso := fun x y ↦ (mopFunctor P.carrier).mapIso (Functor.Monoidal.μIso box (u y) (u x))
      μIso_hom_natural_left := fun _ _ ↦ Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_right box _ _)
      μIso_hom_natural_right := fun _ _ ↦ Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.μ_natural_left box _ _)
      associativity := fun x y z ↦ Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.associativity_inv box (u z) (u y) (u x))
      left_unitality := fun x ↦ Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.right_unitality box (u x))
      right_unitality := fun x ↦ Quiver.Hom.unmop_inj
        (Functor.LaxMonoidal.left_unitality box (u x)) }

/-- The monoidal opposites of a product form a product. -/
def TensorCatProduct.mop (π : TensorCatProduct C D P) : TensorCatProduct C.mop D.mop P.mop where
  box := (unmopFunctor C.carrier).prod (unmopFunctor D.carrier) ⋙ π.box ⋙ mopFunctor P.carrier
  monoidal := mopBoxMonoidal π.box
  isDeligneKellyProduct := π.isDeligneKellyProduct.mopTarget.mopRight.mopLeft

/-- The left action of pairs of opposite objects is cocontinuous and linear in the object acted
on. -/
theorem TensorCatBimodule.isCocontinuousLinear_pairRight (G : TensorCatBimodule D.mop C)
    (x : D.carrierᴹᵒᵖ × C.carrierᴹᵒᵖ) :
    letI := Canon.pairLeftAction k D.carrierᴹᵒᵖ C.carrier G.carrier
    IsCocontinuousLinear k (MonoidalLeftAction.actionLeft G.carrier x) := by
  have h₁ := BimoduleCategory.left_actionLeft (k := k) (D := C.carrier) (M := G.carrier) x.1
  have h₂ := BimoduleCategory.right_actionRight (k := k) (C := D.carrierᴹᵒᵖ) (M := G.carrier)
    x.2.unmop
  exact IsCocontinuousLinear.comp (F := MonoidalLeftAction.actionLeft G.carrier x.1)
    (G := MonoidalRightAction.actionRight G.carrier x.2.unmop)
    ⟨h₁.additive, h₁.linear, G.preservesColimits_left x.1⟩
    ⟨h₂.additive, h₂.linear, G.preservesColimits_right x.2.unmop⟩

/-- The left action of pairs of opposite objects is cocontinuous and linear in each object of the
pair. -/
theorem TensorCatBimodule.isCocontinuousBilinear_pairRight (G : TensorCatBimodule D.mop C)
    (m : G.carrier) :
    letI := Canon.pairLeftAction k D.carrierᴹᵒᵖ C.carrier G.carrier
    IsCocontinuousBilinear k
      (Functor.curry.obj ((curriedAction (D.carrierᴹᵒᵖ × C.carrierᴹᵒᵖ) G.carrier).flip.obj m)) := by
  let := Canon.pairLeftAction k D.carrierᴹᵒᵖ C.carrier G.carrier
  refine ⟨fun d ↦ ?_, fun c ↦ ?_⟩
  · have h := BimoduleCategory.right_actionLeft (k := k) (C := D.carrierᴹᵒᵖ) (D := C.carrier)
      (d ⊙ₗ m : G.carrier)
    refine (IsCocontinuousLinear.unmop_comp (k := k)
      (F := MonoidalRightAction.actionLeft C.carrier (d ⊙ₗ m : G.carrier))
      ⟨h.additive, h.linear, G.preservesColimits_right' (d ⊙ₗ m)⟩).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {c c'} g ↦ ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change _ = (𝟙 d ⊵ₗ m) ⊵ᵣ c.unmop ≫ (d ⊙ₗ m) ⊴ᵣ g.unmop
    simp only [MonoidalLeftAction.id_actionHomLeft, MonoidalRightAction.id_actionHomLeft,
      Category.id_comp]
    rfl
  · have h₁ := BimoduleCategory.left_actionRight (k := k) (C := D.carrierᴹᵒᵖ) (D := C.carrier) m
    have h₂ := BimoduleCategory.right_actionRight (k := k) (C := D.carrierᴹᵒᵖ) (M := G.carrier)
      c.unmop
    refine (IsCocontinuousLinear.comp (F := MonoidalLeftAction.actionRight D.carrierᴹᵒᵖ m)
      (G := MonoidalRightAction.actionRight G.carrier c.unmop)
      ⟨h₁.additive, h₁.linear, G.preservesColimits_left' m⟩
      ⟨h₂.additive, h₂.linear, G.preservesColimits_right c.unmop⟩).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {d d'} f ↦ ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    change (f ⊵ₗ m) ⊵ᵣ c.unmop = (f ⊵ₗ m) ⊵ᵣ c.unmop ≫ (d' ⊙ₗ m) ⊴ᵣ 𝟙 c.unmop
    simp

/-- Every bimodule from the opposite of `D` to `C` moves to the right along a product of `D` and
`C`. -/
theorem TensorCatProduct.exists_rightFlip (π : TensorCatProduct D C P)
    (G : TensorCatBimodule D.mop C) :
    ∃ G' : TensorCatBimodule (BraidedTensorCat.vect k).toTensorCat P,
      Nonempty (TensorCatBimodule.RightFlip π.box G G') := by
  let := Canon.pairLeftAction k D.carrierᴹᵒᵖ C.carrier G.carrier
  let := mopBoxMonoidal π.box
  have := G.isLocallyPresentable
  have hπ : IsDeligneKellyProduct k (Functor.curry.obj
      ((unmopFunctor D.carrier).prod (unmopFunctor C.carrier) ⋙ π.box ⋙
        mopFunctor P.carrier)) := π.mop.isDeligneKellyProduct
  have hPl (X : P.carrierᴹᵒᵖ) : IsCocontinuousLinear k (tensorLeft X) :=
    P.mop.isCocontinuousLinear_tensorLeft X
  have hPr (X : P.carrierᴹᵒᵖ) : IsCocontinuousLinear k (tensorRight X) :=
    P.mop.isCocontinuousLinear_tensorRight X
  obtain ⟨A, hA₁, hA₂, θ, hθ₁, hθ₂, hθ₃, hθ₄⟩ := hπ.exists_action (M := G.carrier)
    hPl hPr
    G.isCocontinuousLinear_pairRight G.isCocontinuousBilinear_pairRight
  let := A
  let R : MonoidalRightAction P.carrier G.carrier :=
    @MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction P.carrier G.carrier _ _ _ A
  obtain ⟨L, hL₁, hL₂⟩ := D.mop.exists_leftAction_vect (M := G.carrier)
    (fun d ↦
      have h := BimoduleCategory.left_actionLeft (k := k) (D := C.carrier) (M := G.carrier) d
      ⟨h.additive, h.linear, G.preservesColimits_left d⟩)
    (fun m ↦
      have h := BimoduleCategory.left_actionRight (k := k) (C := D.carrierᴹᵒᵖ) (D := C.carrier) m
      ⟨h.additive, h.linear, G.preservesColimits_left' m⟩)
  let := L
  obtain ⟨B⟩ := nonempty_bimoduleCategory_moduleCat_left (M := G.carrier) hL₁ hL₂
    (fun p ↦ (hA₁ (MonoidalOpposite.mop p) :)) (fun m ↦ (IsCocontinuousLinear.mop_comp (hA₂ m) :))
  refine ⟨{ toPresentableLinearCategory := G.toPresentableLinearCategory
            leftAction := L
            rightAction := R
            bimodule := B
            preservesColimits_left := fun V ↦ (hL₁ V).preservesColimits
            preservesColimits_left' := fun m ↦ (hL₂ m).preservesColimits
            preservesColimits_right := fun p ↦ (hA₁ (MonoidalOpposite.mop p)).preservesColimits
            preservesColimits_right' := fun m ↦ (hA₂ m).mop_comp.preservesColimits }, ⟨?_⟩⟩
  refine
    { equiv := CategoryTheory.Equivalence.refl
      linear := inferInstanceAs ((𝟭 G.carrier).Linear k)
      iso := fun d c m ↦ θ (MonoidalOpposite.mop d, MonoidalOpposite.mop c) m
      naturality_left := fun {d d'} g c m ↦ ?_
      naturality_right := fun d {c c'} f m ↦ ?_
      naturality := fun d c {m m'} h ↦ hθ₂ (MonoidalOpposite.mop d, MonoidalOpposite.mop c) h
      assoc := fun d d' c c' m ↦ hθ₃ (MonoidalOpposite.mop d', MonoidalOpposite.mop c')
        (MonoidalOpposite.mop d, MonoidalOpposite.mop c) m
      unit := fun m ↦ hθ₄ m }
  · refine Eq.trans ?_ (hθ₁ (Prod.mkHom g.mop (𝟙 (MonoidalOpposite.mop c))) m)
    refine congrArg (· ≫ (θ (MonoidalOpposite.mop d', MonoidalOpposite.mop c) m).hom) ?_
    change (g.mop ⊵ₗ m) ⊵ᵣ c = (g.mop ⊵ₗ m) ⊵ᵣ c ≫ (MonoidalOpposite.mop d' ⊙ₗ m) ⊴ᵣ 𝟙 c
    simp
  · refine Eq.trans ?_ (hθ₁ (Prod.mkHom (𝟙 (MonoidalOpposite.mop d)) f.mop) m)
    refine congrArg (· ≫ (θ (MonoidalOpposite.mop d, MonoidalOpposite.mop c') m).hom) ?_
    change (MonoidalOpposite.mop d ⊙ₗ m) ⊴ᵣ f =
      (𝟙 (MonoidalOpposite.mop d) ⊵ₗ m) ⊵ᵣ c ≫ (MonoidalOpposite.mop d ⊙ₗ m) ⊴ᵣ f
    simp

end Canon
