/-
A 2-subgroup of bimodule categories presented by a discrete group.
-/
import Canon.Lemmas.TensorCat.BimoduleFunctorIso
import Canon.Lemmas.TensorCat.Dual.AssociatorNaturality
import Canon.Lemmas.TensorCat.InducedFunctorBasic
import Canon.Lemmas.TensorCat.InducedPostcomp
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.TensorCat.Picard.BrauerPicard

/-!
# Discrete groups as categorical groups of 2-subgroups

For a group `G`, the 2-subgroup whose objects are the elements of `G`, all naming `C`, with the
functors isomorphic to the identity and the composites whose labels multiply, is presented by the
discrete categorical group of `G`.

* `TensorCat.BimodClass.labelClass`: the 2-subgroup.
* `TensorCat.BimodClass.discretePresentation`: its presentation.
-/

noncomputable section

namespace TensorCat.BimodClass

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- An associativity isomorphism makes the identity an associator. -/
theorem isAssociator_id_of_assocIso {C : FinTensorCat.{w, w, w + 1} k}
    {M₁ M₂ M₃ M₁₂ M₂₃ X : FinBimodCat k C C} {cP : FinBimodCat.Composite M₁ M₂ M₁₂}
    {cX : FinBimodCat.Composite M₁₂ M₃ X} {cQ : FinBimodCat.Composite M₂ M₃ M₂₃}
    {cY : FinBimodCat.Composite M₁ M₂₃ X} (a : AssocIso cP cX cQ cY) :
    FinBimodCat.Composite.IsAssociator cP cX cQ cY (𝟙 X) :=
  ⟨cP.isBimoduleBalanced, cX.isBimoduleBalanced, cQ.isBimoduleBalanced, cY.isBimoduleBalanced,
    a.iso, fun f g h => (Category.assoc _ _ _).trans (a.iso_naturality f g h),
    fun m β n x => a.iso_balancing_left m β n x,
    fun m n γ x => (Category.assoc _ _ _).trans (a.iso_balancing_right m n γ x),
    fun α m n x => by
      refine (Category.assoc _ _ _).trans ?_
      refine Eq.trans ?_ (a.iso_left α m n x)
      exact congrArg _ (congrArg _ (Category.id_comp _)),
    fun m n x d => by
      refine Eq.trans ?_ (a.iso_right m n x d)
      exact congrArg _ (Category.id_comp _)⟩

variable (C : FinTensorCat.{w, w, w + 1} k) (G : Type) [Group G]

/-- The 2-subgroup with the labels in `G` as objects, all naming `C`: the functors between equal
labels isomorphic to the identity, and the composites equal to the unit law up to such functors
whose labels multiply. -/
def labelClass : BimodClass.{w, w, w + 1, 0} k C where
  Obj := G
  toBimod _ := FinBimodCat.regular C
  unit := 1
  unit_isEquivalent :=
    ⟨𝟙 (FinBimodCat.regular C), inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  IsHom {M N} F := M = N ∧ Nonempty (F ≅ 𝟙 (FinBimodCat.regular C))
  isEquivalence_of_isHom := fun ⟨_, ⟨e⟩⟩ =>
    have : (𝟭 C.carrier).IsEquivalence := inferInstance
    @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e).symm this
  isHom_id _ := ⟨rfl, ⟨Iso.refl _⟩⟩
  isHom_comp := fun {_ _ _ _ F'} ⟨h, ⟨e⟩⟩ ⟨h', ⟨e'⟩⟩ =>
    ⟨h.trans h', ⟨Bicategory.whiskerRightIso e F' ≪≫ Bicategory.leftUnitor F' ≪≫ e'⟩⟩
  isHom_of_iso := fun i ⟨h, ⟨e⟩⟩ => ⟨h, ⟨i.symm ≪≫ e⟩⟩
  isHom_inverse := fun {_ _ _ J} ⟨h, ⟨e⟩⟩ η₁ _ => ⟨h.symm,
    ⟨(Bicategory.leftUnitor J).symm ≪≫ Bicategory.whiskerRightIso e.symm J ≪≫ η₁⟩⟩
  IsComposite {M N P} c := M * N = P ∧
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInduced c (𝟙 _) (𝟙 _) (𝟙 _)
  exists_isComposite M N :=
    ⟨M * N, FinBimodCat.Composite.leftUnit _, rfl, isInducedFunctor_id _⟩
  exists_inverse_obj M :=
    ⟨M⁻¹, FinBimodCat.Composite.leftUnit _, FinBimodCat.Composite.leftUnit _,
      ⟨mul_inv_cancel M, isInducedFunctor_id _⟩, ⟨inv_mul_cancel M, isInducedFunctor_id _⟩⟩
  exists_leftUnit M := ⟨FinBimodCat.Composite.leftUnit _, one_mul M, isInducedFunctor_id _⟩
  exists_rightUnit M := ⟨FinBimodCat.Composite.leftUnit _, mul_one M, isInducedFunctor_id _⟩
  isComposite_postcomp := fun {_ _ _ _ c K} hK ⟨h, hc⟩ => by
    obtain ⟨hl, ⟨e⟩⟩ := hK
    have hKe : K.toFunctor.IsEquivalence :=
      have : (𝟭 C.carrier).IsEquivalence := inferInstance
      @Functor.isEquivalence_of_iso _ _ _ _ _ _ (FinBimodCat.toFunctorIso e).symm this
    refine ⟨h.trans hl, IsInducedFunctor.of_iso (Bicategory.leftUnitor K ≪≫ e) ?_⟩
    exact IsInducedFunctor.congr (c.postcomp K hKe).isBimoduleBalanced
      (Bicategory.leftUnitor (𝟙 (FinBimodCat.regular C)))
      (Bicategory.leftUnitor (𝟙 (FinBimodCat.regular C)))
      (IsInducedFunctor.comp hc (c.isInduced_postcomp K hKe))
  isHom_of_isInduced := by
    rintro M N L M' N' L' c c' F F' H ⟨h, hc⟩ ⟨h', hc'⟩ ⟨hF, ⟨e⟩⟩ ⟨hG, ⟨e'⟩⟩ hH
    refine ⟨by rw [← h, ← h', hF, hG], ?_⟩
    obtain ⟨i⟩ := FinBimodCat.Composite.IsInduced.iso_of_iso
      (IsInducedFunctor.comp hc hH) hc' (Bicategory.leftUnitor F ≪≫ e)
      (Bicategory.leftUnitor F' ≪≫ e')
    exact ⟨(Bicategory.leftUnitor H).symm ≪≫ i⟩
  isHom_of_isAssociator := by
    rintro M N K P Q X Y cP cX cQ cY a ⟨hP, iP⟩ ⟨hX, iX⟩ ⟨hQ, iQ⟩ ⟨hY, iY⟩ ha
    refine ⟨by rw [← hX, ← hY, ← hP, ← hQ, mul_assoc], ?_⟩
    let a₀ := leftUnitAssocIso (FinBimodCat.regular C)
    let L := FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)
    have h₀ : FinBimodCat.Composite.IsAssociator L L L L (𝟙 _) :=
      isAssociator_id_of_assocIso a₀
    obtain ⟨i⟩ := FinBimodCat.Composite.IsAssociator.nonempty_iso_comp h₀ ha iP iX iQ iY
    exact ⟨(Bicategory.leftUnitor a).symm ≪≫ i ≪≫ Bicategory.leftUnitor _⟩

/-- The identities are induced by the unit law. -/
theorem isInduced_leftUnit :
    (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInduced
      (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) (𝟙 _) (𝟙 _) (𝟙 _) :=
  isInducedFunctor_id _

/-- **The discrete categorical group of `G` presents the labels.** -/
def discretePresentation : (labelClass C G).GroupPresentation (Discrete G) where
  isCategoricalGroup :=
    { isUnit_skeleton := fun x => by
        obtain ⟨X, rfl⟩ : ∃ X, toSkeleton X = x := _root_.Quotient.exists_rep x
        refine isUnit_iff_exists.2 ⟨toSkeleton ⟨X.as⁻¹⟩, ?_, ?_⟩ <;>
          rw [← Skeleton.toSkeleton_tensorObj, Skeleton.one_eq]
        · exact congr_toSkeleton_of_iso (Discrete.eqToIso (mul_inv_cancel X.as))
        · exact congr_toSkeleton_of_iso (Discrete.eqToIso (inv_mul_cancel X.as)) }
  obj X := X.as
  map _ := 𝟙 (FinBimodCat.regular C)
  map_isEquiv f := ⟨⟨Discrete.eq_of_hom f, ⟨Iso.refl _⟩⟩,
    inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  map_id _ := ⟨Iso.refl _⟩
  map_comp _ _ := ⟨(Bicategory.leftUnitor _).symm⟩
  map_injective _ := Subsingleton.elim _ _
  map_surjective _ h := ⟨Discrete.eqToHom h.1.1, ⟨h.1.2.some.symm⟩⟩
  exists_obj M := ⟨⟨M⟩, 𝟙 _, ⟨rfl, ⟨Iso.refl _⟩⟩,
    inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  exists_unit := ⟨𝟙 _, ⟨rfl, ⟨Iso.refl _⟩⟩, inferInstanceAs (𝟭 C.carrier).IsEquivalence⟩
  tensor _ _ := FinBimodCat.Composite.leftUnit _
  tensor_isComposite _ _ := ⟨rfl, isInduced_leftUnit C⟩
  map_tensor _ _ := isInduced_leftUnit C
  map_associator _ _ _ :=
    isAssociator_id_of_assocIso (leftUnitAssocIso (FinBimodCat.regular C))
  exists_unitor := ⟨𝟙 _, inferInstanceAs (𝟭 C.carrier).IsEquivalence,
    show (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)).IsInduced
        (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) (𝟙 (FinBimodCat.regular C))
        (𝟙 (FinBimodCat.regular C)) (𝟙 (FinBimodCat.regular C) ≫ 𝟙 (FinBimodCat.regular C)) from
      IsInducedFunctor.of_iso (Bicategory.leftUnitor _).symm (isInduced_leftUnit C)⟩

end TensorCat.BimodClass

end
