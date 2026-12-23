import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Family
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraComposite.Swap

/-!
# The tensor product on a balanced product of two central algebras

On a balanced Deligne–Kelly product of two composable central algebras the componentwise tensor
product of pure tensors extends to a bifunctor which is cocontinuous and linear in each variable.
On pure tensors it takes the balancings to the balancings of translates.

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

variable (U) in
/-- The functor of pure tensors. -/
abbrev pureTensor : C.carrier × D.carrier ⥤ P.carrier := Functor.uncurry.obj U.toFunctor

/-- Tensoring with a pair on the left, extended to the product. -/
noncomputable def leftTranslate : C.carrier × D.carrier ⥤ P.carrier ⥤ P.carrier :=
  hU.liftFamily (leftTensorFunctor U hU.isCocontinuousBilinear)

/-- A translate on a pure tensor. -/
noncomputable def leftTranslateIso (x : C.carrier × D.carrier) (m : C.carrier) (n : D.carrier) :
    ((leftTranslate hU).obj x).obj ((U.toFunctor.obj m).obj n) ≅
      (U.toFunctor.obj (x.1 ⊗ m)).obj (x.2 ⊗ n) :=
  hU.liftFamilyIso (leftTensorFunctor U hU.isCocontinuousBilinear) x m n

/-- The translates are cocontinuous and linear. -/
theorem isCocontinuousLinear_leftTranslate (x : C.carrier × D.carrier) :
    IsCocontinuousLinear k ((leftTranslate hU).obj x) :=
  hU.isCocontinuousLinear_liftFamily_obj _ x

/-- A translate on pure tensors is natural in the first object. -/
@[reassoc]
theorem leftTranslateIso_natural_left (x : C.carrier × D.carrier) {m m' : C.carrier} (f : m ⟶ m')
    (n : D.carrier) :
    ((leftTranslate hU).obj x).map ((U.toFunctor.map f).app n) ≫
        (leftTranslateIso hU x m' n).hom =
      (leftTranslateIso hU x m n).hom ≫ (U.toFunctor.map (x.1 ◁ f)).app (x.2 ⊗ n) :=
  hU.liftFamilyIso_naturality_left _ x f n

/-- A translate on pure tensors is natural in the second object. -/
@[reassoc]
theorem leftTranslateIso_natural_right (x : C.carrier × D.carrier) (m : C.carrier)
    {n n' : D.carrier} (g : n ⟶ n') :
    ((leftTranslate hU).obj x).map ((U.toFunctor.obj m).map g) ≫
        (leftTranslateIso hU x m n').hom =
      (leftTranslateIso hU x m n).hom ≫ (U.toFunctor.obj (x.1 ⊗ m)).map (x.2 ◁ g) :=
  hU.liftFamilyIso_naturality_right _ x m g

/-- A translate takes a balancing to the balancing of the translate. -/
@[reassoc]
theorem leftTranslateIso_balance (x : C.carrier × D.carrier) (m : C.carrier) (b : B.carrier)
    (n : D.carrier) :
    ((leftTranslate hU).obj x).map (U.balance m b n).hom ≫
        (leftTranslateIso hU x m (b ⊙ₗ n)).hom =
      (leftTranslateIso hU x (m ⊙ᵣ b) n).hom ≫ ((leftTensor U x).balance m b n).hom :=
  hU.liftFamilyIso_balance _ x m b n

/-- A translate on pure tensors is natural in the pair. -/
@[reassoc]
theorem leftTranslateIso_natural_pair {x x' : C.carrier × D.carrier} (h : x ⟶ x') (m : C.carrier)
    (n : D.carrier) :
    ((leftTranslate hU).map h).app ((U.toFunctor.obj m).obj n) ≫
        (leftTranslateIso hU x' m n).hom =
      (leftTranslateIso hU x m n).hom ≫
        (U.toFunctor.map (h.1 ▷ m)).app (x.2 ⊗ n) ≫ (U.toFunctor.obj (x'.1 ⊗ m)).map (h.2 ▷ n) :=
  hU.liftFamilyIso_naturality_param _ h m n

/-- Translates are cocontinuous and linear in each component of the pair. -/
theorem isCocontinuousBilinear_leftTranslate (q : P.carrier) :
    IsCocontinuousBilinear k (Functor.curry.obj ((leftTranslate hU).flip.obj q)) where
  cocontinuousLinear_left c :=
    (hU.isCocontinuousLinear_liftFamily_flip
      (Prod.sectR c D.carrier ⋙ leftTensorFunctor U hU.isCocontinuousBilinear)
      (fun m n ↦ tensorRight n ⋙ U.toFunctor.obj (c ⊗ m))
      (fun m n ↦ (D.isCocontinuousLinear_tensorRight n).comp
        (hU.isCocontinuousBilinear.cocontinuousLinear_left _))
      (fun d m n ↦ leftTranslateIso hU (c, d) m n)
      (fun {d d'} g m n ↦ by
        refine (leftTranslateIso_natural_pair hU (Prod.mkHom (𝟙 c) g : (c, d) ⟶ (c, d')) m n).trans
          (congrArg (_ ≫ ·) ?_)
        simp) q).of_iso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
  cocontinuousLinear_right d :=
    (hU.isCocontinuousLinear_liftFamily_flip
      (Prod.sectL C.carrier d ⋙ leftTensorFunctor U hU.isCocontinuousBilinear)
      (fun m n ↦ tensorRight m ⋙ U.toFunctor.flip.obj (d ⊗ n))
      (fun m n ↦ (C.isCocontinuousLinear_tensorRight m).comp
        (hU.isCocontinuousBilinear.cocontinuousLinear_right _))
      (fun c m n ↦ leftTranslateIso hU (c, d) m n)
      (fun {c c'} f m n ↦ by
        refine (leftTranslateIso_natural_pair hU (Prod.mkHom f (𝟙 d) : (c, d) ⟶ (c', d)) m n).trans
          (congrArg (_ ≫ ·) ?_)
        simp) q).of_iso (NatIso.ofComponents (fun _ ↦ Iso.refl _)
          fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- A square conjugated by isomorphisms commutes when the square does. -/
private theorem square_conj {X X' Y Y' X₀ X₀' Y₀ Y₀' : P.carrier} (a : X ≅ X₀) (a' : X' ≅ X₀')
    (e : Y ≅ Y₀) (e' : Y' ≅ Y₀') {F : X ⟶ X'} {F' : X₀ ⟶ X₀'} {G : Y ⟶ Y'} {G' : Y₀ ⟶ Y₀'}
    {R : X₀ ⟶ Y₀} {R' : X₀' ⟶ Y₀'} (hF : F ≫ a'.hom = a.hom ≫ F') (hG : G ≫ e'.hom = e.hom ≫ G')
    (h : F' ≫ R' = R ≫ G') :
    F ≫ a'.hom ≫ R' ≫ e'.inv = (a.hom ≫ R ≫ e.inv) ≫ G := by
  rw [reassoc_of% hF, reassoc_of% h, ← cancel_mono e'.hom]
  simp [hG]

/-- Translating by the two sides of a balancing agrees, by the balancings of translates. -/
theorem exists_translateBalance (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    ∃ η : (leftTranslate hU).obj (c ⊙ᵣ b, d) ≅ (leftTranslate hU).obj (c, b ⊙ₗ d),
      ∀ m n, η.hom.app ((U.toFunctor.obj m).obj n) = (leftTranslateIso hU (c ⊙ᵣ b, d) m n).hom ≫
        ((rightTensor U (m, n)).balance c b d).hom ≫
          (leftTranslateIso hU (c, b ⊙ₗ d) m n).inv := by
  exact hU.exists_natIso (isCocontinuousLinear_leftTranslate hU _)
    (isCocontinuousLinear_leftTranslate hU _) _
    (fun f n ↦ square_conj _ _ _ _ (leftTranslateIso_natural_left hU _ f n)
      (leftTranslateIso_natural_left hU _ f n) (translateBalance_aux₁ c b d f n))
    (fun m _ _ g ↦ square_conj _ _ _ _ (leftTranslateIso_natural_right hU _ m g)
      (leftTranslateIso_natural_right hU _ m g) (translateBalance_aux₂ c b d m g))
    (fun m b' n ↦ square_conj _ _ _ _ (leftTranslateIso_balance hU _ m b' n)
      (leftTranslateIso_balance hU _ m b' n) (balance_comm U c m b b' d n))
    fun m n ↦ (leftTranslateIso hU (c ⊙ᵣ b, d) m n ≪≫ (rightTensor U (m, n)).balance c b d ≪≫
      (leftTranslateIso hU (c, b ⊙ₗ d) m n).symm).isIso_hom
where
  translateBalance_aux₁ (c : C.carrier) (b : B.carrier) (d : D.carrier) {m m' : C.carrier}
      (f : m ⟶ m') (n : D.carrier) :
      (U.toFunctor.map ((c ⊙ᵣ b) ◁ f)).app (d ⊗ n) ≫ ((rightTensor U (m', n)).balance c b d).hom =
        ((rightTensor U (m, n)).balance c b d).hom ≫
          (U.toFunctor.map (c ◁ f)).app ((b ⊙ₗ d) ⊗ n) := by
    have h := (rightTensorMap U (Prod.mkHom f (𝟙 n) : (m, n) ⟶ (m', n))).comm c b d
    change _ ≫ ((U.toFunctor.map (c ◁ f)).app _ ≫ (U.toFunctor.obj _).map ((b ⊙ₗ d) ◁ 𝟙 n)) =
      ((U.toFunctor.map ((c ⊙ᵣ b) ◁ f)).app _ ≫ (U.toFunctor.obj _).map (d ◁ 𝟙 n)) ≫ _ at h
    simp only [MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id,
      Category.comp_id] at h
    exact ((h.symm).trans rfl)
  translateBalance_aux₂ (c : C.carrier) (b : B.carrier) (d : D.carrier) (m : C.carrier)
      {n n' : D.carrier} (g : n ⟶ n') :
      (U.toFunctor.obj ((c ⊙ᵣ b) ⊗ m)).map (d ◁ g) ≫ ((rightTensor U (m, n')).balance c b d).hom =
        ((rightTensor U (m, n)).balance c b d).hom ≫
          (U.toFunctor.obj (c ⊗ m)).map ((b ⊙ₗ d) ◁ g) := by
    have h := (rightTensorMap U (Prod.mkHom (𝟙 m) g : (m, n) ⟶ (m, n'))).comm c b d
    change _ ≫ ((U.toFunctor.map (c ◁ 𝟙 m)).app _ ≫ (U.toFunctor.obj _).map ((b ⊙ₗ d) ◁ g)) =
      ((U.toFunctor.map ((c ⊙ᵣ b) ◁ 𝟙 m)).app _ ≫ (U.toFunctor.obj _).map (d ◁ g)) ≫ _ at h
    simp only [MonoidalCategory.whiskerLeft_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp] at h
    exact ((h.symm).trans rfl)

/-- The isomorphism of the translates by the two sides of a balancing. -/
noncomputable def translateBalance (c : C.carrier) (b : B.carrier) (d : D.carrier) :
    (leftTranslate hU).obj (c ⊙ᵣ b, d) ≅ (leftTranslate hU).obj (c, b ⊙ₗ d) :=
  (exists_translateBalance hU c b d).choose

/-- On pure tensors it is the balancing of a translate from the right. -/
@[reassoc]
theorem translateBalance_app (c : C.carrier) (b : B.carrier) (d : D.carrier) (m : C.carrier)
    (n : D.carrier) :
    (translateBalance hU c b d).hom.app ((U.toFunctor.obj m).obj n) ≫
        (leftTranslateIso hU (c, b ⊙ₗ d) m n).hom =
      (leftTranslateIso hU (c ⊙ᵣ b, d) m n).hom ≫ ((rightTensor U (m, n)).balance c b d).hom := by
  exact (congrArg (· ≫ _) ((exists_translateBalance hU c b d).choose_spec m n)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _)))))

end AlgebraComposite

end Canon
