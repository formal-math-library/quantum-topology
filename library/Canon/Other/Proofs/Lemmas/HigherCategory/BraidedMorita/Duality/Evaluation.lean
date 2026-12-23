import Canon.Other.Proofs.HigherCategory.BraidedMorita.Duality
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.OfIso
import Canon.Other.Proofs.Lemmas.Category.TensorBraiding
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Duality.Scalars

/-!
# Evaluations and coevaluations out of central algebras

An `A`-`B̃`-central algebra is moved along a product of `A` and `B` to a central algebra from the
product to vector spaces, and an `Ã`-`B`-central algebra to one from vector spaces to the product:
the tensor product of the two central functors extends to the product by its universal property.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u

variable {k : Type w} [CommRing k]

namespace CentralAlgebra

variable {A B : BraidedTensorCat.{w, v, u} k} (C : CentralAlgebra A B)

/-- The underlying functor of pairs is linear and cocontinuous in each variable. -/
theorem isCocontinuousBilinear_pairFunctor :
    IsCocontinuousBilinear k
      (Functor.curry.obj (C.pairFunctor ⋙ DrinfeldCenter.forget C.carrier)) where
  cocontinuousLinear_left a :=
    ((⟨C.central.right_additive, C.central.right_linear, C.central.right_preservesColimits⟩ :
        IsCocontinuousLinear k C.rightFunctor).comp
      (C.toTensorCat.isCocontinuousLinear_tensorLeft (C.central.left.obj a).1)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {b b'} f ↦ by
        simp [Functor.prod, tensorHom_def])
  cocontinuousLinear_right b :=
    ((⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩ :
        IsCocontinuousLinear k C.leftFunctor).comp
      (C.toTensorCat.isCocontinuousLinear_tensorRight (C.central.right.obj b).1)).of_iso
      (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {a a'} f ↦ by
        simp [Functor.prod, tensorHom_def])

/-- The functor of pairs carries crossings of pairs to the braiding of the centre when the two
central functors do so. -/
theorem map_crossing_pairFunctor (c₁ : ∀ x y : A.carrier, x ⊗ y ⟶ y ⊗ x)
    (c₂ : ∀ x y : B.carrier, x ⊗ y ⟶ y ⊗ x)
    (h₁ : ∀ x y, μ C.central.left x y ≫ C.central.left.map (c₁ x y) =
      (β_ (C.central.left.obj x) (C.central.left.obj y)).hom ≫ μ C.central.left y x)
    (h₂ : ∀ x y, μ C.central.right x y ≫ C.central.right.map (c₂ x y) =
      (β_ (C.central.right.obj x) (C.central.right.obj y)).hom ≫ μ C.central.right y x)
    (x y : A.carrier × B.carrier) :
    μ C.pairFunctor x y ≫ C.pairFunctor.map (Prod.mkHom (c₁ x.1 y.1) (c₂ x.2 y.2)) =
      (β_ (C.pairFunctor.obj x) (C.pairFunctor.obj y)).hom ≫ μ C.pairFunctor y x := by
  let L := C.central.left
  let R := C.central.right
  change (tensorμ _ _ _ _ ≫ (μ L x.1 y.1 ⊗ₘ μ R x.2 y.2)) ≫
      (L.map (c₁ x.1 y.1) ⊗ₘ R.map (c₂ x.2 y.2)) =
    (β_ (L.obj x.1 ⊗ R.obj x.2) (L.obj y.1 ⊗ R.obj y.2)).hom ≫
      tensorμ _ _ _ _ ≫ (μ L y.1 x.1 ⊗ₘ μ R y.2 x.2)
  rw [Category.assoc, tensorHom_comp_tensorHom, h₁, h₂, ← tensorHom_comp_tensorHom,
    reassoc_of% (tensorμ_comp_braiding (L.obj x.1) (R.obj x.2) (L.obj y.1) (R.obj y.2)
      (C.central.centralize x.1 y.2))]

end CentralAlgebra

section

variable {A B P : BraidedTensorCat.{w, v, u} k} {A' B' : BraidedTensorCat.{w, v, u} k}

/-- The functor of pairs of a central algebra extends to a product of its factors, as a monoidal
functor into the centre by which it is a flip. -/
theorem CentralAlgebra.exists_pairExtension (C : CentralAlgebra A' B')
    {box : A'.carrier × B'.carrier ⥤ P.carrier} [box.Monoidal]
    (hbox : IsDeligneKellyProduct k (Functor.curry.obj box)) :
    ∃ (H : P.carrier ⥤ DrinfeldCenter C.carrier) (_ : H.Monoidal)
      (θ : box ⋙ H ≅ C.pairFunctor), NatTrans.IsMonoidal θ.hom ∧
      IsCocontinuousLinear k (H ⋙ DrinfeldCenter.forget C.carrier) ∧
      IsCentralFlip box C.pairFunctor H := by
  have := C.isLocallyPresentable
  obtain ⟨G, hG, ⟨a⟩⟩ := hbox.exists_functor_pairs _ C.isCocontinuousBilinear_pairFunctor
  obtain ⟨H, _, θ, hθ, hH⟩ :=
    (hbox.extendsAlong C.toTensorCat).exists_centerFunctor (F := C.pairFunctor) hG a
      (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim) (fun _ _ _ _ h ↦ h.elim)
  have := hθ
  refine ⟨H, ‹_›, θ, hθ, hH, 𝟭 C.carrier, inferInstance, inferInstance,
    Functor.isoWhiskerRight θ.symm (DrinfeldCenter.forget C.carrier), ?_, fun x m ↦ ?_⟩
  · have hμ : ∀ X Y, μ (DrinfeldCenter.forget C.carrier) X Y = 𝟙 _ := fun _ _ ↦ rfl
    have hε : ε (DrinfeldCenter.forget C.carrier) = 𝟙 _ := rfl
    refine ⟨?_, fun x y ↦ ?_⟩
    · have e : (ε C.pairFunctor ≫ θ.inv.app (𝟙_ _)).f = (ε (box ⋙ H)).f :=
        congrArg (fun m ↦ m.f) (NatTrans.IsMonoidal.unit (τ := θ.inv))
      simp [hε] at e ⊢
      exact (Category.assoc _ _ _).trans (e.trans ((Category.id_comp _).symm =≫ _))
    · have e : (μ C.pairFunctor x y ≫ θ.inv.app (x ⊗ y)).f =
          ((θ.inv.app x ⊗ₘ θ.inv.app y) ≫ μ (box ⋙ H) x y).f :=
        congrArg (fun m ↦ m.f) (NatTrans.IsMonoidal.tensor (τ := θ.inv) x y)
      simp [hμ] at e ⊢
      exact (Category.assoc _ _ _).trans
        (e.trans (congrArg (_ ≫ ·) ((Category.id_comp _).symm =≫ _)))
  · change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ m ◁ (θ.inv.app x).f = (θ.inv.app x).f ▷ m ≫ _
    rw [Category.id_comp, Category.id_comp]
    exact ((θ.inv.app x).comm m).symm

end

variable {k : Type w} [Field k] {A B P : BraidedTensorCat.{w, w, w + 1} k}

/-- An `A`-`B̃`-central algebra gives a central structure on it from a product of `A` and `B` to
vector spaces, which on pure tensors is the functor of pairs. -/
theorem BraidedTensorCatProduct.exists_evaluationCentral (π : BraidedTensorCatProduct A B P)
    (C : CentralAlgebra A B.rev) :
    ∃ (cs : CentralStructure k P.carrier (BraidedTensorCat.vect k).carrier C.carrier)
      (θ : π.box ⋙ cs.left ≅ C.pairFunctor), NatTrans.IsMonoidal θ.hom ∧
        IsCentralFlip π.box C.pairFunctor cs.left := by
  obtain ⟨H, _, θ, hθ, hH, hflip⟩ :=
    C.exists_pairExtension (box := π.box) π.isDeligneKellyProduct
  have := hθ
  obtain ⟨R, hRm, hR, hRβ, hRc⟩ := C.toTensorCat.exists_scalars_centerFunctor
  have hb : ∀ p q, μ H p q ≫ H.map (β_ p q).hom =
      (β_ (H.obj p) (H.obj q)).hom ≫ μ H q p :=
    (π.isDeligneKellyProduct.extendsAlong C.toTensorCat).map_braiding (F := C.pairFunctor)
      (fun x y : A.carrier × B.carrier ↦ Prod.mkHom (β_ x.1 y.1).hom (β_ x.2 y.2).hom)
      π.map_braiding
      (fun x y ↦ C.map_crossing_pairFunctor (fun x y ↦ (β_ x y).hom)
        (fun x y ↦ (@BraidedCategory.braiding B.carrier _ _ B.braided x y).hom)
        (fun x y ↦ Functor.LaxBraided.braided x y) C.central.right_braided x y) θ hH
  exact ⟨{
    left := H
    leftBraided := { (inferInstance : H.Monoidal) with braided := hb }
    right := R
    rightMonoidal := hRm
    right_braided := hRβ
    centralize := fun p V ↦ hRc _ _
    left_additive := hH.additive
    left_linear := hH.linear
    left_preservesColimits := hH.preservesColimits
    right_additive := hR.additive
    right_linear := hR.linear
    right_preservesColimits := hR.preservesColimits }, θ, hθ, hflip⟩

/-- An `A`-`B̃`-central algebra gives a central algebra from a product of `A` and `B` to vector
spaces. -/
theorem BraidedTensorCatProduct.exists_evaluation (π : BraidedTensorCatProduct A B P)
    (C : CentralAlgebra A B.rev) :
    ∃ ev : CentralAlgebra P (BraidedTensorCat.vect k),
      IsCentralFlip π.box C.pairFunctor ev.central.left ∧ ev.toTensorCat = C.toTensorCat :=
  let ⟨cs, _, _, hflip⟩ := π.exists_evaluationCentral C
  ⟨⟨C.toTensorCat, cs⟩, hflip, rfl⟩

/-- An `Ã`-`B`-central algebra gives a central algebra from vector spaces to a product of `A` and
`B`. -/
theorem BraidedTensorCatProduct.exists_coevaluation (π : BraidedTensorCatProduct A B P)
    (C : CentralAlgebra A.rev B) :
    ∃ coev : CentralAlgebra (BraidedTensorCat.vect k) P,
      IsCentralFlip π.box C.pairFunctor coev.central.right ∧
        coev.toTensorCat = C.toTensorCat := by
  obtain ⟨H, _, θ, hθ, hH, hflip⟩ :=
    C.exists_pairExtension (box := π.box) π.isDeligneKellyProduct
  have := hθ
  obtain ⟨R, hRm, hR, hRβ, hRc⟩ := C.toTensorCat.exists_scalars_centerFunctor
  have hπ : ∀ x y, μ π.box x y ≫ π.box.map (Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) =
      (β_ (π.box.obj y) (π.box.obj x)).inv ≫ μ π.box y x := fun x y ↦ by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← π.map_braiding y x, Category.assoc, ← π.box.map_comp]
    have : Prod.mkHom (β_ y.1 x.1).hom (β_ y.2 x.2).hom ≫
        Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv = 𝟙 (y ⊗ x) :=
      Prod.ext (β_ y.1 x.1).hom_inv_id (β_ y.2 x.2).hom_inv_id
    rw [this, π.box.map_id, Category.comp_id]
  have hb : ∀ p q, μ H p q ≫ H.map (β_ q p).inv =
      (β_ (H.obj p) (H.obj q)).hom ≫ μ H q p :=
    @ExtendsAlong.map_braiding _ _ _ _ _ _ _ _ _ π.box _ C.pairFunctor _ _ _
      (π.isDeligneKellyProduct.extendsAlong C.toTensorCat) (reverseBraidedCategory P.carrier)
      (fun x y : A.carrier × B.carrier ↦ Prod.mkHom (β_ y.1 x.1).inv (β_ y.2 x.2).inv) hπ
      (fun x y ↦ C.map_crossing_pairFunctor
        (fun x y ↦ (@BraidedCategory.braiding A.carrier _ _ A.braided y x).inv)
        (fun x y ↦ (β_ y x).inv)
        (fun x y ↦ Functor.LaxBraided.braided (F := C.central.left) x y)
        C.central.right_braided x y) H _ θ hθ hH
  exact ⟨{
    toTensorCat := C.toTensorCat
    central :=
      { left := R
        leftBraided :=
          { (inferInstance : R.Monoidal) with
            braided := fun V W ↦ by
              rw [show (β_ V W).hom = (β_ W V).inv from ((cancel_mono (β_ W V).hom).1 (by
                rw [Iso.inv_hom_id]; exact SymmetricCategory.symmetry (C := ModuleCat.{w} k) V W))]
              exact hRβ V W }
        right := H
        right_braided := hb
        centralize := fun V p ↦ by
          rw [← cancel_epi (β_ (H.obj p) (R.obj V)).hom, reassoc_of% (hRc (H.obj p) V),
            Category.comp_id]
        left_additive := hR.additive
        left_linear := hR.linear
        left_preservesColimits := hR.preservesColimits
        right_additive := hH.additive
        right_linear := hH.linear
        right_preservesColimits := hH.preservesColimits } }, hflip, rfl⟩

end Canon
