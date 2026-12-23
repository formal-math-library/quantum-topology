import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.BraidedDualizability.Base.Proofs.TripleProduct
import Canon.BraidedDualizability.Base.Proofs.UnitProduct
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.LabelData
import Canon.Lemmas.Links3.Proofs.TensDuality.Mate
import Canon.Lemmas.Links3.Proofs.TensDuality.Reassociation
import Canon.Lemmas.Links3.Proofs.TensDuality.UnitProduct

/-!
# Associated products and unit products on labels

Let a monoidal category carry labels of tensor categories and bimodule categories. Associated
products reassociate the tensor product of three labels, and products through the unit constraints
compare a label with its tensor product with the unit object. These isomorphisms are natural and do
not depend on the products.

* `Published3.Links.TensDuals.exists_isProductConstraints`: the statement.
-/

open CategoryTheory MonoidalCategory PrTensor BraidedDualizability BraidedDualizability.TensBridge

namespace Published3.Links.TensDuals

universe w v u

variable {k : Type u} [Field k] {H : Type w} [Category.{v} H] [MonoidalCategory H]
  (L : LabelData k H)

section Reassociation

variable {C₁ C₂ C₃ E₁₂ E₂₃ W : TensCat k}

/-- The reassociation of three labels that products in the two bracketings give. -/
def reassociation (T₁₂ : TensCat.Product C₁ C₂ E₁₂) (T₂₃ : TensCat.Product C₂ C₃ E₂₃)
    (T : TensCat.Product C₁ E₂₃ W) (T' : TensCat.Product E₁₂ C₃ W) :
    L.obj C₁ ⊗ L.obj C₂ ⊗ L.obj C₃ ≅ (L.obj C₁ ⊗ L.obj C₂) ⊗ L.obj C₃ :=
  whiskerLeftIso (L.obj C₁) (L.prodIso T₂₃) ≪≫ L.prodIso T ≪≫ (L.prodIso T').symm ≪≫
    whiskerRightIso (L.prodIso T₁₂).symm (L.obj C₃)

variable {A₁ A₂ A₃ A₁₂ A₂₃ A B₁ B₂ B₃ B₁₂ B₂₃ B : TensCat k}
  {TA₁₂ : TensCat.Product A₁ A₂ A₁₂} {TA₂₃ : TensCat.Product A₂ A₃ A₂₃}
  {TA : TensCat.Product A₁ A₂₃ A} {TA' : TensCat.Product A₁₂ A₃ A}
  {TB₁₂ : TensCat.Product B₁ B₂ B₁₂} {TB₂₃ : TensCat.Product B₂ B₃ B₂₃}
  {TB : TensCat.Product B₁ B₂₃ B} {TB' : TensCat.Product B₁₂ B₃ B}

/-- The reassociations that associated products give are natural. -/
theorem reassociation_natural
    (hA : IsAssociatedProduct TA₁₂.functor TA₂₃.functor TA.functor TA'.functor)
    (hB : IsAssociatedProduct TB₁₂.functor TB₂₃.functor TB.functor TB'.functor)
    (f₁ : L.obj A₁ ⟶ L.obj B₁) (f₂ : L.obj A₂ ⟶ L.obj B₂) (f₃ : L.obj A₃ ⟶ L.obj B₃) :
    (f₁ ⊗ₘ f₂ ⊗ₘ f₃) ≫ (reassociation L TB₁₂ TB₂₃ TB TB').hom =
      (reassociation L TA₁₂ TA₂₃ TA TA').hom ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) := by
  obtain ⟨M₁, rfl⟩ := L.hom_surjective f₁
  obtain ⟨M₂, rfl⟩ := L.hom_surjective f₂
  obtain ⟨M₃, rfl⟩ := L.hom_surjective f₃
  obtain ⟨R₁₂, ⟨e₁₂⟩⟩ := exists_externalProduct M₁ M₂ TA₁₂ TB₁₂
  obtain ⟨R, ⟨e'⟩⟩ := exists_externalProduct R₁₂ M₃ TA' TB'
  obtain ⟨Q₂₃, ⟨e₂₃⟩⟩ := exists_externalProduct M₂ M₃ TA₂₃ TB₂₃
  obtain ⟨Q, ⟨e⟩⟩ := exists_externalProduct M₁ Q₂₃ TA TB
  have h := (L.hom_eq_iff R Q).2 (nonempty_equivalence_triple hA hB e₁₂ e' e₂₃ e)
  have h₁₂ : L.hom R₁₂ ≫ (L.prodIso TB₁₂).inv = (L.prodIso TA₁₂).inv ≫
      (L.hom M₁ ⊗ₘ L.hom M₂) := by
    rw [Iso.comp_inv_eq, Category.assoc, L.prodIso_natural e₁₂, Iso.inv_hom_id_assoc]
  have h' : L.hom R ≫ (L.prodIso TB').inv = (L.prodIso TA').inv ≫
      (L.hom R₁₂ ⊗ₘ L.hom M₃) := by
    rw [Iso.comp_inv_eq, Category.assoc, L.prodIso_natural e', Iso.inv_hom_id_assoc]
  calc
    _ = (L.hom M₁ ⊗ₘ (L.hom M₂ ⊗ₘ L.hom M₃) ≫ (L.prodIso TB₂₃).hom) ≫ (L.prodIso TB).hom ≫
        (L.prodIso TB').inv ≫ (L.prodIso TB₁₂).inv ▷ L.obj B₃ := by
      simp [reassociation, ← id_tensorHom]
    _ = L.obj A₁ ◁ (L.prodIso TA₂₃).hom ≫ ((L.hom M₁ ⊗ₘ L.hom Q₂₃) ≫ (L.prodIso TB).hom) ≫
        (L.prodIso TB').inv ≫ (L.prodIso TB₁₂).inv ▷ L.obj B₃ := by
      rw [L.prodIso_natural e₂₃]
      simp [← id_tensorHom]
    _ = L.obj A₁ ◁ (L.prodIso TA₂₃).hom ≫ (L.prodIso TA).hom ≫ (L.hom R ≫ (L.prodIso TB').inv) ≫
        (L.prodIso TB₁₂).inv ▷ L.obj B₃ := by
      rw [L.prodIso_natural e, h]
      simp
    _ = L.obj A₁ ◁ (L.prodIso TA₂₃).hom ≫ (L.prodIso TA).hom ≫ (L.prodIso TA').inv ≫
        (L.hom R₁₂ ≫ (L.prodIso TB₁₂).inv ⊗ₘ L.hom M₃) := by
      rw [h']
      simp [← tensorHom_id]
    _ = _ := by
      rw [h₁₂]
      simp only [reassociation, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
        Iso.symm_hom, Category.assoc, ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]

end Reassociation

section Unit

variable {A B : TensCat k}

/-- The comparison of a label with its tensor product with the unit object on the right that a
product with vector spaces gives. -/
def rightUnit (U : TensCat.Product A (BrTensCat.vect k).toTensCat A) :
    L.obj A ⊗ 𝟙_ H ≅ L.obj A :=
  whiskerLeftIso (L.obj A) L.unitIso ≪≫ L.prodIso U

/-- The comparison of a label with its tensor product with the unit object on the left that a
product with vector spaces gives. -/
def leftUnit (U : TensCat.Product (BrTensCat.vect k).toTensCat A A) :
    𝟙_ H ⊗ L.obj A ≅ L.obj A :=
  whiskerRightIso L.unitIso (L.obj A) ≪≫ L.prodIso U

/-- The comparisons on the right that unit constraints give are natural. -/
theorem rightUnit_natural {U : TensCat.Product A (BrTensCat.vect k).toTensCat A}
    {U' : TensCat.Product B (BrTensCat.vect k).toTensCat B} (hU : IsRightUnitProduct U.functor)
    (hU' : IsRightUnitProduct U'.functor) (f : L.obj A ⟶ L.obj B) :
    f ▷ 𝟙_ H ≫ (rightUnit L U').hom = (rightUnit L U).hom ≫ f := by
  obtain ⟨M, rfl⟩ := L.hom_surjective f
  obtain ⟨Q, ⟨e⟩⟩ := exists_externalProduct M (BimodCatB.regular (BrTensCat.vect k).toTensCat) U U'
  have h := L.prodIso_natural e
  rw [L.hom_regular, tensorHom_id,
    ← (L.hom_eq_iff M Q).2 (nonempty_equivalence_right_unit hU hU' e)] at h
  simp only [rightUnit, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [← whisker_exchange_assoc, h]

/-- The comparisons on the left that unit constraints give are natural. -/
theorem leftUnit_natural {U : TensCat.Product (BrTensCat.vect k).toTensCat A A}
    {U' : TensCat.Product (BrTensCat.vect k).toTensCat B B} (hU : IsLeftUnitProduct U.functor)
    (hU' : IsLeftUnitProduct U'.functor) (f : L.obj A ⟶ L.obj B) :
    𝟙_ H ◁ f ≫ (leftUnit L U').hom = (leftUnit L U).hom ≫ f := by
  obtain ⟨M, rfl⟩ := L.hom_surjective f
  obtain ⟨Q, ⟨e⟩⟩ := exists_externalProduct (BimodCatB.regular (BrTensCat.vect k).toTensCat) M U U'
  have h := L.prodIso_natural e
  rw [L.hom_regular, id_tensorHom,
    ← (L.hom_eq_iff M Q).2 (nonempty_equivalence_left_unit hU hU' e)] at h
  simp only [leftUnit, Iso.trans_hom, whiskerRightIso_hom, Category.assoc]
  rw [whisker_exchange_assoc, h]

end Unit

/-- The reassociations and unit comparisons of labels are those that associated products and
products through the unit constraints give. -/
structure IsProductConstraints (K : LooseConstraints L.obj) : Prop where
  assoc_eq {C₁ C₂ C₃ E₁₂ E₂₃ W : TensCat k} {T₁₂ : TensCat.Product C₁ C₂ E₁₂}
    {T₂₃ : TensCat.Product C₂ C₃ E₂₃} {T : TensCat.Product C₁ E₂₃ W}
    {T' : TensCat.Product E₁₂ C₃ W}
    (h : IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor) :
    K.assoc C₁ C₂ C₃ = reassociation L T₁₂ T₂₃ T T'
  right_eq {A : TensCat k} {U : TensCat.Product A (BrTensCat.vect k).toTensCat A}
    (h : IsRightUnitProduct U.functor) : K.right A = rightUnit L U
  left_eq {A : TensCat k} {U : TensCat.Product (BrTensCat.vect k).toTensCat A A}
    (h : IsLeftUnitProduct U.functor) : K.left A = leftUnit L U

/-- Associated products and products through the unit constraints give natural reassociations and
unit comparisons of labels, whatever products are taken. -/
theorem exists_isProductConstraints : ∃ K, IsProductConstraints L K := by
  choose E T using exists_tensProduct (k := k)
  choose T' hT' using fun C₁ C₂ C₃ : TensCat k =>
    exists_isAssociatedProduct (T C₁ C₂).some (T C₂ C₃).some (T C₁ (E C₂ C₃)).some
  choose R hR using exists_rightUnitProduct (k := k)
  choose S hS using exists_leftUnitProduct (k := k)
  refine ⟨⟨fun C₁ C₂ C₃ => reassociation L _ _ _ (T' C₁ C₂ C₃),
    fun f g h => reassociation_natural L (hT' _ _ _) (hT' _ _ _) f g h, fun A => rightUnit L (R A),
    fun f => rightUnit_natural L (hR _) (hR _) f, fun A => leftUnit L (S A),
    fun f => leftUnit_natural L (hS _) (hS _) f⟩, fun h => Iso.ext ?_, fun h => Iso.ext ?_,
    fun h => Iso.ext ?_⟩
  · simpa using (reassociation_natural L (hT' _ _ _) h (𝟙 _) (𝟙 _) (𝟙 _)).symm
  · simpa using (rightUnit_natural L (hR _) h (𝟙 _)).symm
  · simpa using (leftUnit_natural L (hS _) h (𝟙 _)).symm

end Published3.Links.TensDuals
