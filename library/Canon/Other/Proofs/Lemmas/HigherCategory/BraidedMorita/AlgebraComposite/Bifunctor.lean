import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Tensor

/-!
# The tensor bifunctor on a balanced product of two central algebras

Evaluating the translates at an object gives a balanced functor, so the translates extend to a
bifunctor on the balanced product, cocontinuous and linear in each variable, which is the
componentwise tensor product on pure tensors and takes balancings to balancings of translates.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}

namespace AlgebraComposite

attribute [local instance] rightAction leftAction tensorLeftLinearC tensorRightLinearC
  tensorLeftLinearD tensorRightLinearD

variable {C : CentralAlgebra A B} {D : CentralAlgebra B E}
  {P : PresentableLinearCategory.{w, v, u} k}
  {U : BalancedFunctor k B.carrier C.carrier D.carrier P.carrier}
  (hU : U.IsBalancedDeligneKellyProduct)

local instance : IsLocallyPresentable.{v} P.carrier := P.isLocallyPresentable

/-- Transformations of translates agree when they agree on pure tensors. -/
theorem translate_ext {x x' : C.carrier × D.carrier}
    {α β : (leftTranslate hU).obj x ⟶ (leftTranslate hU).obj x'}
    (a a' : ∀ m n, (U.toFunctor.obj (x.1 ⊗ m)).obj (x.2 ⊗ n) ⟶
      (U.toFunctor.obj (x'.1 ⊗ m)).obj (x'.2 ⊗ n))
    (hα : ∀ m n, α.app ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU x' m n).hom =
      (leftTranslateIso hU x m n).hom ≫ a m n)
    (hβ : ∀ m n, β.app ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU x' m n).hom =
      (leftTranslateIso hU x m n).hom ≫ a' m n)
    (h : ∀ m n, a m n = a' m n) : α = β :=
  hU.natTrans_ext (isCocontinuousLinear_leftTranslate hU x)
    (isCocontinuousLinear_leftTranslate hU x') fun m n ↦
      (cancel_mono _).1 ((hα m n).trans ((congrArg (_ ≫ ·) (h m n)).trans (hβ m n).symm))

/-- On pure tensors a composite of transformations of translates is the composite. -/
theorem translate_comp {x x' x'' : C.carrier × D.carrier}
    {α : (leftTranslate hU).obj x ⟶ (leftTranslate hU).obj x'}
    {β : (leftTranslate hU).obj x' ⟶ (leftTranslate hU).obj x''} (m : C.carrier) (n : D.carrier)
    {a : (U.toFunctor.obj (x.1 ⊗ m)).obj (x.2 ⊗ n) ⟶ (U.toFunctor.obj (x'.1 ⊗ m)).obj (x'.2 ⊗ n)}
    {a' : (U.toFunctor.obj (x'.1 ⊗ m)).obj (x'.2 ⊗ n) ⟶
      (U.toFunctor.obj (x''.1 ⊗ m)).obj (x''.2 ⊗ n)}
    (hα : α.app ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU x' m n).hom =
      (leftTranslateIso hU x m n).hom ≫ a)
    (hβ : β.app ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU x'' m n).hom =
      (leftTranslateIso hU x' m n).hom ≫ a') :
    (α ≫ β).app ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU x'' m n).hom =
      (leftTranslateIso hU x m n).hom ≫ a ≫ a' := by
  rw [NatTrans.comp_app, Category.assoc, hβ, reassoc_of% hα]

/-- A morphism in the first object of a pair, on pure tensors. -/
theorem translate_map_left {c c' : C.carrier} (f : c ⟶ c') (d : D.carrier) (m : C.carrier)
    (n : D.carrier) :
    ((leftTranslate hU).map (Prod.mkHom f (𝟙 d) : (c, d) ⟶ (c', d))).app
          ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU (c', d) m n).hom =
      (leftTranslateIso hU (c, d) m n).hom ≫ (U.toFunctor.map (f ▷ m)).app (d ⊗ n) := by
  refine (leftTranslateIso_natural_pair hU (Prod.mkHom f (𝟙 d) : (c, d) ⟶ (c', d)) m n).trans
    (congrArg (_ ≫ ·) ?_)
  simp

/-- A morphism in the second object of a pair, on pure tensors. -/
theorem translate_map_right (c : C.carrier) {d d' : D.carrier} (g : d ⟶ d') (m : C.carrier)
    (n : D.carrier) :
    ((leftTranslate hU).map (Prod.mkHom (𝟙 c) g : (c, d) ⟶ (c, d'))).app
          ((U.toFunctor.obj m).obj n) ≫ (leftTranslateIso hU (c, d') m n).hom =
      (leftTranslateIso hU (c, d) m n).hom ≫ (U.toFunctor.obj (c ⊗ m)).map (g ▷ n) := by
  refine (leftTranslateIso_natural_pair hU (Prod.mkHom (𝟙 c) g : (c, d) ⟶ (c, d')) m n).trans
    (congrArg (_ ≫ ·) ?_)
  simp

/-- The isomorphism of translates by a balancing is natural in the first object. -/
theorem translateBalance_natural_left {c c' : C.carrier} (f : c ⟶ c') (b : B.carrier)
    (d : D.carrier) :
    (leftTranslate hU).map (Prod.mkHom (f ⊵ᵣ b) (𝟙 d) : (c ⊙ᵣ b, d) ⟶ (c' ⊙ᵣ b, d)) ≫
        (translateBalance hU c' b d).hom =
      (translateBalance hU c b d).hom ≫
        (leftTranslate hU).map (Prod.mkHom f (𝟙 (b ⊙ₗ d)) : (c, b ⊙ₗ d) ⟶ (c', b ⊙ₗ d)) :=
  translate_ext hU _ _
    (fun m n ↦ translate_comp hU m n (translate_map_left hU _ d m n)
      (translateBalance_app hU c' b d m n))
    (fun m n ↦ translate_comp hU m n (translateBalance_app hU c b d m n)
      (translate_map_left hU f _ m n))
    fun m n ↦ (rightTensor U (m, n)).balance_naturality_left f b d

/-- The isomorphism of translates by a balancing is natural in the middle object. -/
theorem translateBalance_natural_middle (c : C.carrier) {b b' : B.carrier} (g : b ⟶ b')
    (d : D.carrier) :
    (leftTranslate hU).map (Prod.mkHom (c ⊴ᵣ g) (𝟙 d) : (c ⊙ᵣ b, d) ⟶ (c ⊙ᵣ b', d)) ≫
        (translateBalance hU c b' d).hom =
      (translateBalance hU c b d).hom ≫
        (leftTranslate hU).map (Prod.mkHom (𝟙 c) (g ⊵ₗ d) : (c, b ⊙ₗ d) ⟶ (c, b' ⊙ₗ d)) :=
  translate_ext hU _ _
    (fun m n ↦ translate_comp hU m n (translate_map_left hU _ d m n)
      (translateBalance_app hU c b' d m n))
    (fun m n ↦ translate_comp hU m n (translateBalance_app hU c b d m n)
      (translate_map_right hU c _ m n))
    fun m n ↦ (rightTensor U (m, n)).balance_naturality_middle c g d

/-- The isomorphism of translates by a balancing is natural in the second object. -/
theorem translateBalance_natural_right (c : C.carrier) (b : B.carrier) {d d' : D.carrier}
    (h : d ⟶ d') :
    (leftTranslate hU).map (Prod.mkHom (𝟙 (c ⊙ᵣ b)) h : (c ⊙ᵣ b, d) ⟶ (c ⊙ᵣ b, d')) ≫
        (translateBalance hU c b d').hom =
      (translateBalance hU c b d).hom ≫
        (leftTranslate hU).map (Prod.mkHom (𝟙 c) (b ⊴ₗ h) : (c, b ⊙ₗ d) ⟶ (c, b ⊙ₗ d')) :=
  translate_ext hU _ _
    (fun m n ↦ translate_comp hU m n (translate_map_right hU _ h m n)
      (translateBalance_app hU c b d' m n))
    (fun m n ↦ translate_comp hU m n (translateBalance_app hU c b d m n)
      (translate_map_right hU c _ m n))
    fun m n ↦ (rightTensor U (m, n)).balance_naturality_right c b h

/-- The pentagon of the isomorphisms of translates by balancings. -/
theorem translateBalance_pentagon (c : C.carrier) (b b' : B.carrier) (d : D.carrier) :
    (translateBalance hU c (b ⊗ b') d).hom ≫ (leftTranslate hU).map
        (Prod.mkHom (𝟙 c) (αₗ b b' d).hom : (c, (b ⊗ b') ⊙ₗ d) ⟶ (c, b ⊙ₗ b' ⊙ₗ d)) =
      (leftTranslate hU).map
          (Prod.mkHom (αᵣ c b b').hom (𝟙 d) : (c ⊙ᵣ (b ⊗ b'), d) ⟶ ((c ⊙ᵣ b) ⊙ᵣ b', d)) ≫
        (translateBalance hU (c ⊙ᵣ b) b' d).hom ≫
          (translateBalance hU c b (b' ⊙ₗ d)).hom :=
  translate_ext hU _ _
    (fun m n ↦ translate_comp hU m n (translateBalance_app hU c (b ⊗ b') d m n)
      (translate_map_right hU c _ m n))
    (fun m n ↦ translate_comp hU m n (translate_map_left hU _ d m n)
      (translate_comp hU m n (translateBalance_app hU (c ⊙ᵣ b) b' d m n)
        (translateBalance_app hU c b (b' ⊙ₗ d) m n)))
    fun m n ↦ (rightTensor U (m, n)).pentagon c b b' d

/-- The triangle of the isomorphisms of translates by balancings. -/
theorem translateBalance_triangle (c : C.carrier) (d : D.carrier) :
    (translateBalance hU c (𝟙_ B.carrier) d).hom ≫ (leftTranslate hU).map
        (Prod.mkHom (𝟙 c) (λₗ d).hom : (c, 𝟙_ B.carrier ⊙ₗ d) ⟶ (c, d)) =
      (leftTranslate hU).map
        (Prod.mkHom (ρᵣ c).hom (𝟙 d) : (c ⊙ᵣ 𝟙_ B.carrier, d) ⟶ (c, d)) :=
  translate_ext hU _ _
    (fun m n ↦ translate_comp hU m n (translateBalance_app hU c (𝟙_ B.carrier) d m n)
      (translate_map_right hU c _ m n))
    (fun m n ↦ translate_map_left hU _ d m n)
    fun m n ↦ (rightTensor U (m, n)).triangle c d

/-- The translates of an object, as a balanced functor of the pair. -/
noncomputable def translatesAt (q : P.carrier) :
    BalancedFunctor k B.carrier C.carrier D.carrier P.carrier where
  toFunctor := Functor.curry.obj ((leftTranslate hU).flip.obj q)
  rightExactLinear_left c :=
    ((isCocontinuousBilinear_leftTranslate hU q).cocontinuousLinear_left c).isRightExactLinear k
  rightExactLinear_right d :=
    ((isCocontinuousBilinear_leftTranslate hU q).cocontinuousLinear_right d).isRightExactLinear k
  balance c b d := (translateBalance hU c b d).app q
  balance_naturality_left f b d := congr_app (translateBalance_natural_left hU f b d) q
  balance_naturality_middle c _ _ g d := congr_app (translateBalance_natural_middle hU c g d) q
  balance_naturality_right c b _ _ h := congr_app (translateBalance_natural_right hU c b h) q
  pentagon c b b' d := congr_app (translateBalance_pentagon hU c b b' d) q
  triangle c d := congr_app (translateBalance_triangle hU c d) q

/-- The translates, as balanced functors of the pair, functorially in the object. -/
noncomputable def translatesFunctor :
    P.carrier ⥤ CocontinuousBalancedFunctor k B.carrier C.carrier D.carrier P.carrier where
  obj q := ⟨translatesAt hU q, isCocontinuousBilinear_leftTranslate hU q⟩
  map u := ObjectProperty.homMk
    { toNatTrans := Functor.curry.map ((leftTranslate hU).flip.map u)
      comm := fun c b d ↦ ((translateBalance hU c b d).hom.naturality u).symm }
  map_id q := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext (by
    ext c d
    exact ((leftTranslate hU).obj (c, d)).map_id q))
  map_comp u u' := ObjectProperty.hom_ext _ (BalancedFunctor.hom_ext (by
    ext c d
    exact ((leftTranslate hU).obj (c, d)).map_comp u u'))

/-- The tensor bifunctor on the product. -/
noncomputable def tensorBifunctor : P.carrier ⥤ P.carrier ⥤ P.carrier :=
  (hU.liftFamily (translatesFunctor hU)).flip

/-- Tensoring on the right is cocontinuous and linear. -/
theorem isCocontinuousLinear_tensorBifunctor_flip (q : P.carrier) :
    IsCocontinuousLinear k ((tensorBifunctor hU).flip.obj q) :=
  hU.isCocontinuousLinear_liftFamily_obj (translatesFunctor hU) q

/-- Tensoring on the left is cocontinuous and linear. -/
theorem isCocontinuousLinear_tensorBifunctor (p : P.carrier) :
    IsCocontinuousLinear k ((tensorBifunctor hU).obj p) :=
  hU.isCocontinuousLinear_liftFamily_flip (translatesFunctor hU)
    (fun c d ↦ (leftTranslate hU).obj (c, d))
    (fun c d ↦ isCocontinuousLinear_leftTranslate hU (c, d))
    (fun q c d ↦ hU.liftFamilyIso (translatesFunctor hU) q c d)
    (fun u c d ↦ hU.liftFamilyIso_naturality_param (translatesFunctor hU) u c d) p

/-- The tensor bifunctor with a pure tensor on the left is the translate. -/
noncomputable def tensorPureIso (x : C.carrier × D.carrier) :
    (tensorBifunctor hU).obj ((pureTensor U).obj x) ≅ (leftTranslate hU).obj x :=
  NatIso.ofComponents (fun q ↦ hU.liftFamilyIso (translatesFunctor hU) q x.1 x.2)
    fun u ↦ hU.liftFamilyIso_naturality_param (translatesFunctor hU) u x.1 x.2

/-- On a pure tensor the bifunctor is natural in the pair. -/
theorem tensorPureIso_natural {x x' : C.carrier × D.carrier} (h : x ⟶ x') :
    (tensorBifunctor hU).map ((pureTensor U).map h) ≫ (tensorPureIso hU x').hom =
      (tensorPureIso hU x).hom ≫ (leftTranslate hU).map h := by
  ext q
  change ((hU.liftFamily (translatesFunctor hU)).obj q).map
      ((U.toFunctor.map h.1).app x.2 ≫ (U.toFunctor.obj x'.1).map h.2) ≫
        (hU.liftFamilyIso (translatesFunctor hU) q x'.1 x'.2).hom =
    (hU.liftFamilyIso (translatesFunctor hU) q x.1 x.2).hom ≫ ((leftTranslate hU).map h).app q
  have e : h = (Prod.mkHom h.1 (𝟙 x.2) : x ⟶ (x'.1, x.2)) ≫ Prod.mkHom (𝟙 x'.1) h.2 :=
    Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm
  rw [Functor.map_comp, Category.assoc, hU.liftFamilyIso_naturality_right,
    hU.liftFamilyIso_naturality_left_assoc]
  conv_rhs => rw [e, Functor.map_comp, NatTrans.comp_app]
  rfl

/-- With a pure tensor on the left, the bifunctor takes a balancing to the isomorphism of
translates. -/
theorem tensorPureIso_balance (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    (tensorBifunctor hU).map (U.balance c b d).hom ≫ (tensorPureIso hU (c, b ⊙ₗ d)).hom =
      (tensorPureIso hU (c ⊙ᵣ b, d)).hom ≫ (translateBalance hU c b d).hom := by
  ext q
  exact hU.liftFamilyIso_balance (translatesFunctor hU) q c b d

/-- On two pure tensors the bifunctor is the componentwise tensor product. -/
noncomputable def tensorIso₂ (x y : C.carrier × D.carrier) :
    ((tensorBifunctor hU).obj ((pureTensor U).obj x)).obj ((pureTensor U).obj y) ≅
      (pureTensor U).obj (x ⊗ y) :=
  (tensorPureIso hU x).app _ ≪≫ leftTranslateIso hU x y.1 y.2

/-- The comparison on pure tensors is natural in the first pair. -/
@[reassoc]
theorem tensorIso₂_natural_left {x x' : C.carrier × D.carrier} (f : x ⟶ x')
    (y : C.carrier × D.carrier) :
    ((tensorBifunctor hU).map ((pureTensor U).map f)).app ((pureTensor U).obj y) ≫
        (tensorIso₂ hU x' y).hom = (tensorIso₂ hU x y).hom ≫ (pureTensor U).map (f ▷ y) := by
  change _ ≫ (tensorPureIso hU x').hom.app _ ≫ _ = ((tensorPureIso hU x).hom.app _ ≫ _) ≫ _
  rw [← NatTrans.comp_app_assoc, tensorPureIso_natural, NatTrans.comp_app_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (leftTranslateIso_natural_pair hU f y.1 y.2)

/-- The comparison on pure tensors is natural in the second pair. -/
@[reassoc]
theorem tensorIso₂_natural_right (x : C.carrier × D.carrier) {y y' : C.carrier × D.carrier}
    (g : y ⟶ y') :
    ((tensorBifunctor hU).obj ((pureTensor U).obj x)).map ((pureTensor U).map g) ≫
        (tensorIso₂ hU x y').hom = (tensorIso₂ hU x y).hom ≫ (pureTensor U).map (x ◁ g) := by
  change _ ≫ (tensorPureIso hU x).hom.app _ ≫ _ = ((tensorPureIso hU x).hom.app _ ≫ _) ≫ _
  rw [NatTrans.naturality_assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  change ((leftTranslate hU).obj x).map
      ((U.toFunctor.map g.1).app y.2 ≫ (U.toFunctor.obj y'.1).map g.2) ≫ _ =
    _ ≫ (U.toFunctor.map (x.1 ◁ g.1)).app _ ≫ (U.toFunctor.obj _).map (x.2 ◁ g.2)
  rw [Functor.map_comp, Category.assoc, leftTranslateIso_natural_right,
    leftTranslateIso_natural_left_assoc]

/-- The bifunctor takes a balancing on the left to the balancing of the translate from the right. -/
@[reassoc]
theorem tensorIso₂_balance_left (c : C.carrier) (b : B.carrier) (d : D.carrier)
    (y : C.carrier × D.carrier) :
    ((tensorBifunctor hU).map (U.balance c b d).hom).app ((pureTensor U).obj y) ≫
        (tensorIso₂ hU (c, b ⊙ₗ d) y).hom =
      (tensorIso₂ hU (c ⊙ᵣ b, d) y).hom ≫ ((rightTensor U y).balance c b d).hom := by
  change _ ≫ (tensorPureIso hU (c, b ⊙ₗ d)).hom.app _ ≫ _ =
    ((tensorPureIso hU (c ⊙ᵣ b, d)).hom.app _ ≫ _) ≫ _
  have h := congr_app (tensorPureIso_balance hU c b d) ((pureTensor U).obj y)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (translateBalance_app hU c b d y.1 y.2)

/-- The bifunctor takes a balancing on the right to the balancing of the translate from the
left. -/
@[reassoc]
theorem tensorIso₂_balance_right (x : C.carrier × D.carrier) (m : C.carrier) (b : B.carrier)
    (n : D.carrier) :
    ((tensorBifunctor hU).obj ((pureTensor U).obj x)).map (U.balance m b n).hom ≫
        (tensorIso₂ hU x (m, b ⊙ₗ n)).hom =
      (tensorIso₂ hU x (m ⊙ᵣ b, n)).hom ≫ ((leftTensor U x).balance m b n).hom := by
  change _ ≫ (tensorPureIso hU x).hom.app _ ≫ _ = ((tensorPureIso hU x).hom.app _ ≫ _) ≫ _
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) ((tensorPureIso hU x).hom.naturality (U.balance m b n).hom)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) (leftTranslateIso_balance hU x m b n)

end AlgebraComposite

end Canon
