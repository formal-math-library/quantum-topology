import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreComparison
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.CalabiYauTransport
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.SerreInverse
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TransformationPair

/-!
# Homomorphisms and dualizable objects

A homomorphism takes fully dualizable objects to fully dualizable objects. At an object with a
dual the component of a symmetric monoidal transformation is an equivalence, and if the evaluation
has a right adjoint the component of a symmetric monoidal modification is invertible.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A homomorphism takes a fully dualizable object to one. -/
theorem IsFullyDualizableObject.map [SymmetricMonoidalBicategory B]
    [SymmetricMonoidalBicategory C] (Z : SymmetricMonoidalHomomorphismData B C) {X : B}
    (h : IsFullyDualizableObject X) : IsFullyDualizableObject (Z.obj X) :=
  let d := h.serreData
  haveI : IsRightAdjoint d.ev := h.exists_adjoint_ev.choose_spec.1
  (Z.imageSerreData d).toDualData.isFullyDualizableObject_of_adjoints
    (IsRightAdjoint.mk (BicatAdjunction.ofIsoLeft
      ((Equivalence.homAdjunction Z.unitComparison).comp
        ((Z.toPseudofunctor.mapAdjunction (Adjunction.ofIsRightAdjoint d.ev)).comp
          (Equivalence.invAdjunction (Z.tensorComparison _ _))))
      (α_ _ _ _).symm |> fun adj => BicatAdjunction.ofIsoRight adj (α_ _ _ _)))
    (IsLeftAdjoint.mk (Z.imageSerreData d).adj)

/-- The turned dual, with the right adjoint of its evaluation. -/
abbrev SerreData.turn [SymmetricMonoidalBicategory B] {X : B} (d : SerreData X) :
    SerreData d.dual where
  toDualData := d.toDualData.turn
  evRight := d.evRight ≫ braiding X d.dual
  adj := (BicatAdjunction.braiding d.dual X).comp d.adj

variable [SymmetricMonoidalBicategory B] [SymmetricMonoidalBicategory C]
  {H K : SymmetricMonoidalHomomorphism B C}

open ClassCategory MonoidalCategory in
/-- The component of a transformation at an object with a dual is an equivalence. -/
theorem SymmetricMonoidalTransformation.isInternalEquivalence_app
    (θ : SymmetricMonoidalTransformation H K) {X : B} (d : DualData X) :
    IsInternalEquivalence (θ.app X) := by
  let x : ClassCategory C := ⟨H.obj X⟩
  let y : ClassCategory C := ⟨K.obj X⟩
  let x' : ClassCategory C := ⟨H.obj d.dual⟩
  let y' : ClassCategory C := ⟨K.obj d.dual⟩
  have he : (cls (θ.app X) ⊗ₘ cls (θ.app d.dual)) ≫
      (cls (K.imageEv d.ev) : y ⊗ y' ⟶ 𝟙_ _) = (cls (H.imageEv d.ev) : x ⊗ x' ⟶ 𝟙_ _) :=
    cls_eq ((ArrowPair.Hom.square (θ.pairData.imageEv d.ev)) ≪≫ Bicategory.rightUnitor _)
  have hc : (cls (H.imageCoev d.coev) : 𝟙_ _ ⟶ x' ⊗ x) ≫
      (cls (θ.app d.dual) ⊗ₘ cls (θ.app X)) = (cls (K.imageCoev d.coev) : 𝟙_ _ ⟶ y' ⊗ y) :=
    (cls_eq ((Bicategory.leftUnitor _).symm ≪≫
      ArrowPair.Hom.square (θ.pairData.imageCoev d.coev))).symm
  have := isIso_of_dualPairs (f := cls (θ.app X)) (g := cls (θ.app d.dual)) he hc
    (cls_eq (H.imageZigzagFst d.ev d.coev ≪≫ H.map₂Iso d.zigzag.some ≪≫ H.mapId X))
    (cls_eq (K.imageZigzagFst d.ev d.coev ≪≫ K.map₂Iso d.zigzag.some ≪≫ K.mapId X))
  obtain ⟨g, hg⟩ := Quotient.exists_rep (inv (cls (θ.app X)))
  obtain ⟨u⟩ := nonempty_iso (f := θ.app X ≫ g) (g := 𝟙 _) (by
    change cls (θ.app X) ≫ Quotient.mk _ g = _
    rw [hg, IsIso.hom_inv_id]; rfl)
  obtain ⟨c⟩ := nonempty_iso (f := g ≫ θ.app X) (g := 𝟙 _) (by
    change Quotient.mk _ g ≫ cls (θ.app X) = _
    rw [hg, IsIso.inv_hom_id]; rfl)
  exact ⟨g, ⟨u.symm⟩, ⟨c⟩⟩

namespace SymmetricMonoidalModification

open HomFunctor

variable {θ θ' : SymmetricMonoidalTransformation H K} (m : SymmetricMonoidalModification θ θ')

/-- The component of a modification at the unit is invertible. -/
theorem isIso_app_unit : IsIso (m.app unit) := by
  have h : IsIso (H.unitComparison.hom ◁ m.app unit) := by
    rw [show H.unitComparison.hom ◁ m.app unit = θ.unitCell.hom ≫ θ'.unitCell.inv by
      rw [m.unitCell_compatible]; simp]
    infer_instance
  have := isEquivalence_precomp (WeakInverse.ofEquivalence H.unitComparison) (K.obj unit)
  have : IsIso ((Bicategory.precomp (K.obj unit) H.unitComparison.hom).map (m.app unit)) := h
  exact isIso_of_fully_faithful (Bicategory.precomp (K.obj unit) H.unitComparison.hom) (m.app unit)

/-- The tensor product of the components at an object and at its dual, followed by the image of
the evaluation, is invertible. -/
theorem isIso_whiskerRight_imageEv {a b : B} (e : tensorObj a b ⟶ unit) :
    IsIso (tensorHom₂ (m.app a) (m.app b) ▷ K.imageEv e) := by
  have := m.isIso_app_unit
  have h₁ : IsIso (m.app (tensorObj a b) ▷ K.map e) := by
    rw [show m.app (tensorObj a b) ▷ K.map e =
        (θ.naturality e).inv ≫ H.map e ◁ m.app unit ≫ (θ'.naturality e).hom by
      rw [Iso.eq_inv_comp]; exact (m.naturality e).symm]
    infer_instance
  have h₂ : tensorHom₂ (m.app a) (m.app b) ▷ (K.tensorComparison a b).hom =
      (θ.tensorCell a b).hom ≫ (H.tensorComparison a b).hom ◁ m.app (tensorObj a b) ≫
        (θ'.tensorCell a b).inv := by
    rw [reassoc_of% (m.tensorCell_compatible a b), Iso.hom_inv_id, Category.comp_id]
  have h₃ : IsIso (tensorHom₂ (m.app a) (m.app b) ▷ (K.tensorComparison a b).hom ▷ K.map e) := by
    rw [h₂, comp_whiskerRight, comp_whiskerRight, whisker_assoc]
    infer_instance
  change IsIso (_ ▷ ((K.tensorComparison a b).hom ≫ K.map e ≫ K.unitComparison.inv))
  rw [whiskerRight_comp, whiskerRight_comp]
  infer_instance

/-- The component of a modification at an object whose dual has an adjoint of its evaluation is
invertible. -/
theorem isIso_app {X : B} (d : SerreData X) : IsIso (m.app X) := by
  let dH := (H.imageSerreData d).turn
  let dK := (K.imageSerreData d).turn
  have h := m.isIso_whiskerRight_imageEv d.ev
  let e : tensorObj (K.obj d.dual) (K.obj X) ⟶ unit :=
    braiding (K.obj d.dual) (K.obj X) ≫ K.imageEv d.ev
  have hb : IsIso (tensorHom₂ (m.app d.dual) (m.app X) ▷ e) := by
    have hn := SymmetricMonoidalBicategory.isTransformation.braidingNat_natural (m.app d.dual)
      (m.app X)
    rw [← Iso.eq_comp_inv, Category.assoc] at hn
    rw [whiskerRight_comp, hn]
    simp only [comp_whiskerRight, whisker_assoc]
    infer_instance
  have hθ := θ.isInternalEquivalence_app d.toDualData.turn
  have hθ' := θ'.isInternalEquivalence_app d.toDualData.turn
  have := SerreData.isEquivalence_liftFunctor dH dK hθ
  have := SerreData.isEquivalence_liftFunctor dH dK hθ'
  let p := tensorHom₂ (𝟙 (θ.app d.dual)) (m.app X) ▷ e
  let q := tensorHom₂ (m.app d.dual) (𝟙 (θ'.app X)) ▷ e
  let p' := tensorHom₂ (m.app d.dual) (𝟙 (θ.app X)) ▷ e
  let q' := tensorHom₂ (𝟙 (θ'.app d.dual)) (m.app X) ▷ e
  have e₁ : tensorHom₂ (m.app d.dual) (m.app X) ▷ e = p ≫ q := by
    rw [← comp_whiskerRight, ← tensorHom₂_comp, Category.id_comp, Category.comp_id]
  have e₂ : tensorHom₂ (m.app d.dual) (m.app X) ▷ e = p' ≫ q' := by
    rw [← comp_whiskerRight, ← tensorHom₂_comp, Category.id_comp, Category.comp_id]
  obtain ⟨r, hr₁, hr₂⟩ := hb.out
  have s₁ : IsSplitMono ((SerreData.liftFunctor dH dK (θ.app d.dual)).map (m.app X)) :=
    ⟨⟨⟨q ≫ r, (Category.assoc p q r).symm.trans ((congrArg (· ≫ r) e₁.symm).trans hr₁)⟩⟩⟩
  have s₂ : IsSplitEpi ((SerreData.liftFunctor dH dK (θ'.app d.dual)).map (m.app X)) :=
    ⟨⟨⟨r ≫ p', (Category.assoc r p' q').trans ((congrArg (r ≫ ·) e₂.symm).trans hr₂)⟩⟩⟩
  have := (SerreData.liftFunctor dH dK (θ.app d.dual)).isSplitMono_iff (m.app X) |>.1 s₁
  have := (SerreData.liftFunctor dH dK (θ'.app d.dual)).isSplitEpi_iff (m.app X) |>.1 s₂
  exact isIso_of_epi_of_isSplitMono _

end SymmetricMonoidalModification

end Canon
