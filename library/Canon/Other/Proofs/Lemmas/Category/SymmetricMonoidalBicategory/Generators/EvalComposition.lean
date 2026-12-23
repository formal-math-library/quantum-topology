import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalModification

/-!
# Identities and composites of transformations of evaluations

A transformation between evaluations in models whose component at each generating object maps to
an identity, or to a composite of the components of two others, maps by a modification to the
identity transformation, or to the composite, as soon as these maps extended along words by tensor
products are natural at the generating 1-morphisms.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategoryData
  SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {I J L : P.Model C}

section

variable {φ : ∀ x : P.Obj, I.obj x ⟶ I.obj x}

/-- 2-cells to identities, extended along a word by tensor products. -/
def wordTensorId (c : ∀ x : P.Obj, φ x ⟶ 𝟙 (I.obj x)) :
    ∀ w : Word P.Obj, wordTensor φ w ⟶ 𝟙 (I.evalObj w)
  | .unit => 𝟙 _
  | .of x => c x
  | .tensor a b => tensorHom₂ (wordTensorId c a) (wordTensorId c b) ≫ (tensorId _ _).hom

variable {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  (h : (evalComponents φ).IsNaturalAtGenerators σ)

/-- The extension along words is compatible with `Π` and `M`. -/
theorem isStructureCompatible_wordTensorId (c : ∀ x : P.Obj, φ x ⟶ 𝟙 (I.obj x)) :
    IsStructureCompatible ((evalComponents φ).transformation σ h)
      (SymmetricMonoidalTransformation.id (evalHomomorphism I))
      fun a => wordTensorId c a.word where
  tensor a b := by
    have h₁ := BicatSquare.isNatural_id
      (tensorHom₂ (wordTensorId c a.word) (wordTensorId c b.word) ≫ (tensorId _ _).hom)
    have h₂ := BicatSquare.isNatural_changeSides
      (BicatSquare.idSides (𝟙 (tensorObj (I.evalObj a.word) (I.evalObj b.word))))
      (tensorId _ _).symm (Iso.refl _)
    rw [BicatSquare.id_id] at h₁
    have h₃ := h₁.trans h₂
    simp only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.refl_hom]
      at h₃
    exact h₃
  unit := by
    have h₁ : ((evalComponents φ).transformation σ h).unitSquare =
        BicatSquare.idSides (𝟙 (SymmetricMonoidalBicategoryData.unit : C)) := by
      ext
      simp [SymmetricMonoidalTransformationData.unitSquare, unitors_equal]
      exact Iso.hom_inv_id _
    rw [h₁]
    exact BicatSquare.isNatural_refl _

/-- Maps to identities natural at the generating 1-morphisms are those of exactly one modification
to the identity transformation. -/
theorem existsUnique_modificationToId (c : ∀ x : P.Obj, φ x ⟶ 𝟙 (I.obj x))
    (hc : ∀ {x y : Word P.Obj} (f : P.Hom x y), BicatSquare.IsNatural (σ f)
      (BicatSquare.idSides ((evalHomomorphism I).map (ofHom f))) (wordTensorId c x)
      (wordTensorId c y)) :
    ∃! μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
      (SymmetricMonoidalTransformation.id (evalHomomorphism I)),
      ∀ x : P.Obj, μ.app ⟨.of x⟩ = c x :=
  ⟨modificationOfFamily (isStructureCompatible_wordTensorId h c) fun f => by
      have e : (BicatSquare.id ((evalHomomorphism I).map (ofHom f))).symm =
          BicatSquare.idSides ((evalHomomorphism I).map (ofHom f)) := by ext; simp
      change BicatSquare.IsNatural _ (BicatSquare.id _).symm _ _
      rw [e]
      exact hc f,
    fun _ => rfl, fun _ hμ => modification_ext hμ⟩

end

section

variable {φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x} {φ' : ∀ x : P.Obj, J.obj x ⟶ L.obj x}
  {φ'' : ∀ x : P.Obj, I.obj x ⟶ L.obj x}

/-- 2-cells to composites, extended along a word by tensor products. -/
def wordTensorComp (c : ∀ x : P.Obj, φ'' x ⟶ φ x ≫ φ' x) :
    ∀ w : Word P.Obj, wordTensor φ'' w ⟶ wordTensor φ w ≫ wordTensor φ' w
  | .unit => (λ_ (𝟙 _)).inv
  | .of x => c x
  | .tensor a b => tensorHom₂ (wordTensorComp c a) (wordTensorComp c b) ≫
      (tensorComp (wordTensor φ a) (wordTensor φ b) (wordTensor φ' a) (wordTensor φ' b)).inv

variable {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  {σ' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ').SquareAt (ofHom f)}
  {σ'' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ'').SquareAt (ofHom f)}
  (h : (evalComponents φ).IsNaturalAtGenerators σ)
  (h' : (evalComponents φ').IsNaturalAtGenerators σ')
  (h'' : (evalComponents φ'').IsNaturalAtGenerators σ'')

/-- The extension along words is compatible with `Π` and `M`. -/
theorem isStructureCompatible_wordTensorComp (c : ∀ x : P.Obj, φ'' x ⟶ φ x ≫ φ' x) :
    IsStructureCompatible ((evalComponents φ'').transformation σ'' h'')
      (((evalComponents φ).transformation σ h).comp ((evalComponents φ').transformation σ' h'))
      fun a => wordTensorComp c a.word where
  tensor a b := by
    have h₁ := BicatSquare.isNatural_id
      (tensorHom₂ (wordTensorComp c a.word) (wordTensorComp c b.word) ≫
        (tensorComp (wordTensor φ a.word) (wordTensor φ b.word) (wordTensor φ' a.word)
          (wordTensor φ' b.word)).inv)
    have h₂ := BicatSquare.isNatural_changeSides
      (BicatSquare.comp (BicatSquare.id (tensorHom (wordTensor φ a.word) (wordTensor φ b.word)))
        (BicatSquare.id (tensorHom (wordTensor φ' a.word) (wordTensor φ' b.word))))
      (tensorComp (wordTensor φ a.word) (wordTensor φ b.word) (wordTensor φ' a.word)
        (wordTensor φ' b.word)) (Iso.refl _)
    rw [← BicatSquare.id_comp] at h₁
    have h₃ := h₁.trans h₂
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.refl_hom] at h₃
    exact h₃
  unit := by
    have hu : ∀ {I J : P.Model C} {φ : ∀ x : P.Obj, I.obj x ⟶ J.obj x}
        {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
        (h : (evalComponents φ).IsNaturalAtGenerators σ),
        ((evalComponents φ).transformation σ h).unitSquare =
          BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : C)) := fun h => by
      ext
      simp [SymmetricMonoidalTransformationData.unitSquare]
      exact Iso.hom_inv_id _
    change BicatSquare.IsNatural ((evalComponents φ'').transformation σ'' h'').unitSquare
      (((evalComponents φ).transformation σ h).toSymmetricMonoidalTransformationData.comp
        ((evalComponents φ').transformation σ' h').toSymmetricMonoidalTransformationData).unitSquare
      _ _
    rw [SymmetricMonoidalTransformationData.comp_unitSquare, hu h, hu h', hu h'']
    have h₁ := BicatSquare.isNatural_id (λ_ (𝟙 (SymmetricMonoidalBicategoryData.unit : C))).inv
    rw [← BicatSquare.id_comp] at h₁
    have h₃ := h₁.trans (BicatSquare.isNatural_changeSides
      (BicatSquare.comp (BicatSquare.id (𝟙 (SymmetricMonoidalBicategoryData.unit : C)))
        (BicatSquare.id (𝟙 _))) (λ_ (𝟙 _)) (Iso.refl _))
    simp only [Iso.inv_hom_id, Category.comp_id, Iso.refl_hom] at h₃
    exact h₃

/-- Maps to composites natural at the generating 1-morphisms are those of exactly one modification
to the composite transformation. -/
theorem existsUnique_modificationToComp (c : ∀ x : P.Obj, φ'' x ⟶ φ x ≫ φ' x)
    (hc : ∀ {x y : Word P.Obj} (f : P.Hom x y), BicatSquare.IsNatural (σ'' f)
      (BicatSquare.comp (σ f) (σ' f)) (wordTensorComp c x) (wordTensorComp c y)) :
    ∃! μ : SymmetricMonoidalModification ((evalComponents φ'').transformation σ'' h'')
      (((evalComponents φ).transformation σ h).comp ((evalComponents φ').transformation σ' h')),
      ∀ x : P.Obj, μ.app ⟨.of x⟩ = c x :=
  ⟨modificationOfFamily (isStructureCompatible_wordTensorComp h h' h'' c) fun f => by
      change BicatSquare.IsNatural _ (BicatSquare.paste _ _).symm _ _
      rw [BicatSquare.paste_symm]
      exact hc f,
    fun _ => rfl, fun _ hμ => modification_ext hμ⟩

end

end Canon.SymmetricMonoidalPresentation.Free
