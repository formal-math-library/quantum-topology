import Canon.Other.Proofs.HigherCategory.BraidedMorita.HigherProduct
import Canon.Other.Proofs.Lemmas.Category.Center.Along
import Canon.Other.Proofs.Lemmas.Category.Center.Prod
import Canon.Other.Proofs.Lemmas.Category.Monoidal.DescentCenter
import Canon.Other.Proofs.Lemmas.Category.Monoidal.Lift
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductStructure.Tensor

/-!
# Products of central algebras on a Deligne–Kelly product

A Deligne–Kelly product of the underlying categories of two central algebras is a product of the
central algebras: pairs of central functors go to the centre of the product, and so extend to the
products of the braided tensor categories; they stay braided and keep centralizing each other.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 3.1.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace Canon

universe w v u v₁ u₁ v₂ u₂

/-- A braided functor keeps centralizing objects centralizing. -/
theorem centralize_map {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (Φ : C ⥤ D)
    [Φ.Braided] {X Y : C} (h : (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y)) :
    (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (β_ (Φ.obj Y) (Φ.obj X)).hom = 𝟙 _ := by
  rw [← cancel_mono (μ Φ X Y), Category.assoc, ← Functor.LaxBraided.braided Y X,
    ← Functor.LaxBraided.braided_assoc X Y, ← Φ.map_comp, h, Φ.map_id, Category.comp_id,
    Category.id_comp]

/-- Centralizing is invariant under isomorphisms. -/
theorem centralize_of_iso {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
    {X X' Y Y' : C} (e : X ≅ X') (e' : Y ≅ Y')
    (h : (β_ X' Y').hom ≫ (β_ Y' X').hom = 𝟙 _) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _ := by
  rw [← cancel_mono (e.hom ⊗ₘ e'.hom), Category.id_comp, Category.assoc,
    ← BraidedCategory.braiding_naturality, ← BraidedCategory.braiding_naturality_assoc, h,
    Category.comp_id]

attribute [local instance] prodBraidedCategory

variable {k : Type w} [CommRing k] {C D T : TensorCat.{w, v, u} k}
  (X : TensorCatProduct C D T)

namespace TensorCatProduct

/-- Transformations between cocontinuous linear endofunctors of a product are given on pairs. -/
theorem extendsAlong :
    ExtendsAlong X.box (fun _ _ _ ↦ False)
      (fun G : T.carrier ⥤ T.carrier ↦ IsCocontinuousLinear k G) :=
  X.isDeligneKellyProduct.extendsAlong T

/-- Pairs of central objects in the centre of a product. -/
noncomputable def centerPairing :
    DrinfeldCenter C.carrier × DrinfeldCenter D.carrier ⥤ DrinfeldCenter T.carrier :=
  (ExtendsAlong.Crosses (b := X.box) (fun _ _ _ ↦ False)).lift DrinfeldCenter.prodFunctor
      (fun _ ↦ ExtendsAlong.crosses_none _) ⋙
    X.extendsAlong.centerMap (b := X.box) ⟨inferInstance, inferInstance, inferInstance⟩

noncomputable instance centerPairingBraided : X.centerPairing.Braided :=
  letI := X.extendsAlong.centerMapBraided (b := X.box)
    ⟨inferInstance, inferInstance, inferInstance⟩
  letI := liftBraided (ExtendsAlong.Crosses (b := X.box) (fun _ _ _ ↦ False))
    DrinfeldCenter.prodFunctor (fun _ ↦ ExtendsAlong.crosses_none _)
  inferInstanceAs ((ExtendsAlong.Crosses (b := X.box) (fun _ _ _ ↦ False)).lift
      DrinfeldCenter.prodFunctor (fun _ ↦ ExtendsAlong.crosses_none _) ⋙
    X.extendsAlong.centerMap (b := X.box) ⟨inferInstance, inferInstance, inferInstance⟩).Braided

/-- The half-braiding of a pair crosses a pair by the image of the pair of half-braidings. -/
theorem centerPairing_β (Z : DrinfeldCenter C.carrier) (W : DrinfeldCenter D.carrier)
    (p : C.carrier × D.carrier) :
    ((X.centerPairing.obj (Z, W)).2.β (X.box.obj p)).hom = pairCrossing X.box Z W p :=
  X.extendsAlong.crossing_app (b := X.box) ⟨inferInstance, inferInstance, inferInstance⟩
    ⟨DrinfeldCenter.prodObj Z W, ExtendsAlong.crosses_none _⟩ p

variable {A A' PA : BraidedTensorCat.{w, v, u} k} (π : BraidedTensorCatProduct A A' PA)
  (U : A.carrier ⥤ DrinfeldCenter C.carrier) [U.Monoidal]
  (U' : A'.carrier ⥤ DrinfeldCenter D.carrier) [U'.Monoidal]

/-- A pair of functors into the centres extends from a product of braided categories to the centre
of a product, compatibly. -/
theorem exists_centralFunctor
    (hU : IsCocontinuousLinear k (U ⋙ DrinfeldCenter.forget C.carrier))
    (hU' : IsCocontinuousLinear k (U' ⋙ DrinfeldCenter.forget D.carrier)) :
    ∃ (H : PA.carrier ⥤ DrinfeldCenter T.carrier) (_ : H.Monoidal)
      (θ : π.box ⋙ H ≅ U.prod U' ⋙ X.centerPairing),
      NatTrans.IsMonoidal θ.hom ∧
        IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget T.carrier) := by
  have := T.isLocallyPresentable
  obtain ⟨G, hG, ⟨a⟩⟩ := π.isDeligneKellyProduct.exists_functor_pairs
    ((U ⋙ DrinfeldCenter.forget C.carrier).prod (U' ⋙ DrinfeldCenter.forget D.carrier) ⋙ X.box)
    (X.isDeligneKellyProduct.isCocontinuousBilinear.prod_comp hU hU')
  exact (π.isDeligneKellyProduct.extendsAlong T).exists_centerFunctor
    (F := U.prod U' ⋙ X.centerPairing) hG a (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim)
    (fun _ _ _ _ h ↦ h.elim)

/-- The extension is braided for any pair of braidings which the two functors respect. -/
theorem map_braiding_of_pairs {PA' : BraidedCategory PA.carrier}
    (c : ∀ x y : A.carrier, x ⊗ y ⟶ y ⊗ x) (c' : ∀ x y : A'.carrier, x ⊗ y ⟶ y ⊗ x)
    (hbox : ∀ x y, μ π.box x y ≫ π.box.map (Prod.mkHom (c x.1 y.1) (c' x.2 y.2)) =
      (β_ (π.box.obj x) (π.box.obj y)).hom ≫ μ π.box y x)
    (hc : ∀ x y, μ U x y ≫ U.map (c x y) = (β_ (U.obj x) (U.obj y)).hom ≫ μ U y x)
    (hc' : ∀ x y, μ U' x y ≫ U'.map (c' x y) = (β_ (U'.obj x) (U'.obj y)).hom ≫ μ U' y x)
    {H : PA.carrier ⥤ DrinfeldCenter T.carrier} [H.Monoidal]
    (θ : π.box ⋙ H ≅ U.prod U' ⋙ X.centerPairing) [NatTrans.IsMonoidal θ.hom]
    (hH : IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget T.carrier)) (p q : PA.carrier) :
    μ H p q ≫ H.map (β_ p q).hom = (β_ (H.obj p) (H.obj q)).hom ≫ μ H q p := by
  refine (π.isDeligneKellyProduct.extendsAlong T).map_braiding
    (fun x y ↦ Prod.mkHom (c x.1 y.1) (c' x.2 y.2)) hbox (fun x y ↦ ?_) θ hH p q
  have e : μ (U.prod U') x y ≫ (U.prod U').map (Prod.mkHom (c x.1 y.1) (c' x.2 y.2)) =
      (β_ ((U.prod U').obj x) ((U.prod U').obj y)).hom ≫ μ (U.prod U') y x :=
    Prod.ext (hc x.1 y.1) (hc' x.2 y.2)
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
    ← X.centerPairing.map_comp, e, X.centerPairing.map_comp, Functor.LaxBraided.braided_assoc]
  rfl

variable {U U'} {H : PA.carrier ⥤ DrinfeldCenter T.carrier} [H.Monoidal]
  (θ : π.box ⋙ H ≅ U.prod U' ⋙ X.centerPairing) [NatTrans.IsMonoidal θ.hom]

/-- The comparison of the underlying functors on pairs. -/
noncomputable def forgetIso :
    π.box ⋙ H ⋙ DrinfeldCenter.forget T.carrier ≅
      (U ⋙ DrinfeldCenter.forget C.carrier).prod (U' ⋙ DrinfeldCenter.forget D.carrier) ⋙
        X.box :=
  Functor.isoWhiskerRight θ (DrinfeldCenter.forget T.carrier)

/-- The comparison of the underlying functors is monoidal. -/
theorem forgetIso_isMonoidal : NatTrans.IsMonoidal (X.forgetIso π θ).hom where
  unit := by
    have h : (ε H).f ≫ (H.map (ε π.box)).f ≫ (θ.hom.app (𝟙_ _)).f =
        (ε X.box ≫ X.box.map (𝟙 _)) ≫ X.box.map ((ε U).f ×ₘ (ε U').f) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun t ↦ t.f) (NatTrans.IsMonoidal.unit (τ := θ.hom)))
    change ((𝟙 _ ≫ (ε H).f) ≫ (H.map (ε π.box)).f) ≫ (θ.hom.app (𝟙_ _)).f =
      ε X.box ≫ X.box.map ((𝟙 _ ≫ (ε U).f) ×ₘ (𝟙 _ ≫ (ε U').f))
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc]
    exact h
  tensor x y := by
    have h : (μ H (π.box.obj x) (π.box.obj y)).f ≫ (H.map (μ π.box x y)).f ≫
        (θ.hom.app (x ⊗ y)).f =
        ((θ.hom.app x).f ⊗ₘ (θ.hom.app y).f) ≫
          (μ X.box ((U.obj x.1).1, (U'.obj x.2).1) ((U.obj y.1).1, (U'.obj y.2).1) ≫
            X.box.map (𝟙 _)) ≫
            X.box.map ((μ U x.1 y.1).f ×ₘ (μ U' x.2 y.2).f) :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun t ↦ t.f) (NatTrans.IsMonoidal.tensor (τ := θ.hom) x y))
    change ((𝟙 _ ≫ (μ H (π.box.obj x) (π.box.obj y)).f) ≫ (H.map (μ π.box x y)).f) ≫
        (θ.hom.app (x ⊗ y)).f =
      ((θ.hom.app x).f ⊗ₘ (θ.hom.app y).f) ≫
        μ X.box ((U.obj x.1).1, (U'.obj x.2).1) ((U.obj y.1).1, (U'.obj y.2).1) ≫
          X.box.map ((𝟙 _ ≫ (μ U x.1 y.1).f) ×ₘ (𝟙 _ ≫ (μ U' x.2 y.2).f))
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.assoc]
    exact h

omit [U.Monoidal] [U'.Monoidal] [H.Monoidal] [NatTrans.IsMonoidal θ.hom] in
/-- The half-braidings of the extension are those of pairs. -/
theorem forgetIso_crossing (x : A.carrier × A'.carrier) (p : C.carrier × D.carrier) :
    ((H.obj (π.box.obj x)).2.β (X.box.obj p)).hom ≫ X.box.obj p ◁ (X.forgetIso π θ).hom.app x =
      (X.forgetIso π θ).hom.app x ▷ X.box.obj p ≫
        pairCrossing X.box (U.obj x.1) (U'.obj x.2) p := by
  rw [← X.centerPairing_β]
  exact ((θ.hom.app x).comm (X.box.obj p)).symm

end TensorCatProduct

variable {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}
    {P : PresentableLinearCategory.{w, v, u} k}

/-- A Deligne–Kelly product of the underlying categories of two central algebras is a product of
central algebras. -/
theorem IsDeligneKellyProduct.exists_centralAlgebraProduct (πA : BraidedTensorCatProduct A A' PA)
    (πB : BraidedTensorCatProduct B B' PB) (C : CentralAlgebra A B) (D : CentralAlgebra A' B')
    {box : C.carrier × D.carrier ⥤ P.carrier}
    (h : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ E : CentralAlgebra PA PB, E.toPresentableLinearCategory = P ∧
      Nonempty (CentralAlgebraProduct πA πB C D E) := by
  let X := h.tensorCatProduct
  obtain ⟨L, _, θ, hθ, hL⟩ := X.exists_centralFunctor πA C.central.left D.central.left
    ⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩
    ⟨D.central.left_additive, D.central.left_linear, D.central.left_preservesColimits⟩
  obtain ⟨R, _, θ', hθ', hR⟩ := X.exists_centralFunctor πB C.central.right D.central.right
    ⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩
    ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
  have hLb : ∀ p q, μ L p q ≫ L.map (β_ p q).hom = (β_ (L.obj p) (L.obj q)).hom ≫ μ L q p :=
    X.map_braiding_of_pairs πA C.central.left D.central.left
      (PA' := PA.braided) (fun x y ↦ (β_ x y).hom) (fun x y ↦ (β_ x y).hom)
      πA.map_braiding
      (fun x y ↦ Functor.LaxBraided.braided x y) (fun x y ↦ Functor.LaxBraided.braided x y) θ hL
  have hbox : ∀ x y, μ πB.box x y ≫
      πB.box.map (Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) =
        (β_ (πB.box.obj y) (πB.box.obj x)).inv ≫ μ πB.box y x := fun x y ↦ by
    rw [Iso.eq_inv_comp, ← reassoc_of% (πB.map_braiding y x), ← πB.box.map_comp]
    exact (congrArg (fun t ↦ μ πB.box y x ≫ πB.box.map t)
      (Prod.ext (β_ y.1 x.1).hom_inv_id (β_ y.2 x.2).hom_inv_id)).trans
      ((congrArg (_ ≫ ·) (πB.box.map_id _)).trans (Category.comp_id _))
  have hRb : ∀ p q, μ R p q ≫ R.map (β_ q p).inv = (β_ (R.obj p) (R.obj q)).hom ≫ μ R q p :=
    X.map_braiding_of_pairs πB C.central.right D.central.right
      (PA' := reverseBraidedCategory PB.carrier) (fun x y ↦ (β_ y x).inv)
      (fun x y ↦ (β_ y x).inv) hbox C.central.right_braided D.central.right_braided θ' hR
  have hc₀ : ∀ x y, (β_ (L.obj (πA.box.obj x)) (R.obj (πB.box.obj y))).hom ≫
      (β_ (R.obj (πB.box.obj y)) (L.obj (πA.box.obj x))).hom = 𝟙 _ := fun x y ↦
    centralize_of_iso (θ.app x) (θ'.app y) (centralize_map X.centerPairing
      (Prod.ext (C.central.centralize x.1 y.1) (D.central.centralize x.2 y.2)))
  have hSA := πA.isDeligneKellyProduct.extendsAlong h.tensorCat
  have hSB := πB.isDeligneKellyProduct.extendsAlong h.tensorCat
  have hc₁ : ∀ p y, (β_ (L.obj p) (R.obj (πB.box.obj y))).hom ≫
      (β_ (R.obj (πB.box.obj y)) (L.obj p)).hom = 𝟙 _ := fun p y ↦ DrinfeldCenter.hom_ext <|
    hSA.app_eq (hSA.comp_tensorRight _ hL) (hSA.comp_tensorRight _ hL)
      (fun p ↦ ((β_ (L.obj p) (R.obj (πB.box.obj y))).hom ≫
        (β_ (R.obj (πB.box.obj y)) (L.obj p)).hom).f)
      (fun p ↦ 𝟙 ((L.obj p).1 ⊗ (R.obj (πB.box.obj y)).1))
      (fun {p q} u ↦ congrArg (fun t ↦ t.f)
        (show L.map u ▷ R.obj (πB.box.obj y) ≫ _ ≫ _ = (_ ≫ _) ≫ L.map u ▷ _ by
          rw [BraidedCategory.braiding_naturality_left_assoc,
            BraidedCategory.braiding_naturality_right, Category.assoc]))
      (fun u ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun x ↦ congrArg (fun t ↦ t.f) (hc₀ x y)) p
  have hc : ∀ p q, (β_ (L.obj p) (R.obj q)).hom ≫ (β_ (R.obj q) (L.obj p)).hom = 𝟙 _ :=
    fun p q ↦ DrinfeldCenter.hom_ext <|
    hSB.app_eq (hSB.comp_tensorLeft _ hR) (hSB.comp_tensorLeft _ hR)
      (fun q ↦ ((β_ (L.obj p) (R.obj q)).hom ≫ (β_ (R.obj q) (L.obj p)).hom).f)
      (fun q ↦ 𝟙 ((L.obj p).1 ⊗ (R.obj q).1))
      (fun {q q'} u ↦ congrArg (fun t ↦ t.f)
        (show L.obj p ◁ R.map u ≫ _ ≫ _ = (_ ≫ _) ≫ _ ◁ R.map u by
          rw [BraidedCategory.braiding_naturality_right_assoc,
            BraidedCategory.braiding_naturality_left, Category.assoc]))
      (fun u ↦ (Category.comp_id _).trans (Category.id_comp _).symm)
      (fun y ↦ congrArg (fun t ↦ t.f) (hc₁ p y)) q
  exact ⟨
    { toTensorCat := h.tensorCat
      central :=
        { left := L
          leftBraided := { braided := hLb }
          right := R
          right_braided := hRb
          centralize := hc
          left_additive := hL.additive
          left_linear := hL.linear
          left_preservesColimits := hL.preservesColimits
          right_additive := hR.additive
          right_linear := hR.linear
          right_preservesColimits := hR.preservesColimits } }, rfl,
    ⟨{ toTensorCatProduct := X
       leftIso := X.forgetIso πA θ
       leftIso_isMonoidal := X.forgetIso_isMonoidal πA θ
       leftIso_crossing := X.forgetIso_crossing πA θ
       rightIso := X.forgetIso πB θ'
       rightIso_isMonoidal := X.forgetIso_isMonoidal πB θ'
       rightIso_crossing := X.forgetIso_crossing πB θ' }⟩⟩

end Canon
