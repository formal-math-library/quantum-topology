import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.EvalComponents

/-!
# Modifications between transformations of evaluations

Between the transformations given by components built from tensor products, a modification is the
family of tensor products of its 2-cells at the generating objects, and such cells give one as
soon as these products are natural at the generating 1-morphisms.
-/

universe w v u u'

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalComputad SymmetricMonoidalBicategoryData
  SymmetricMonoidalTransformation

variable {P : SymmetricMonoidalPresentation.{u}} {C : Type u'} [Bicategory.{w, v} C]
  [SymmetricMonoidalBicategory C] {I J : P.Model C}
  {φ φ' : ∀ x : P.Obj, I.obj x ⟶ J.obj x}

/-- The tensor products of given 2-cells, along a word. -/
def wordTensor₂ (c : ∀ x : P.Obj, φ x ⟶ φ' x) :
    ∀ w : Word P.Obj, wordTensor φ w ⟶ wordTensor φ' w
  | .unit => 𝟙 _
  | .of x => c x
  | .tensor a b => tensorHom₂ (wordTensor₂ c a) (wordTensor₂ c b)

variable {σ : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ).SquareAt (ofHom f)}
  {σ' : ∀ {x y : Word P.Obj} (f : P.Hom x y), (evalComponents φ').SquareAt (ofHom f)}
  (h : (evalComponents φ).IsNaturalAtGenerators σ)
  (h' : (evalComponents φ').IsNaturalAtGenerators σ')

/-- The tensor products of 2-cells are compatible with `Π` and `M`. -/
theorem isStructureCompatible_wordTensor₂ (c : ∀ x : P.Obj, φ x ⟶ φ' x) :
    IsStructureCompatible ((evalComponents φ).transformation σ h)
      ((evalComponents φ').transformation σ' h') fun a => wordTensor₂ c a.word where
  tensor a b := BicatSquare.isNatural_id (tensorHom₂ (wordTensor₂ c a.word) (wordTensor₂ c b.word))
  unit := BicatSquare.isNatural_refl ((evalComponents φ).transformation σ h).unitSquare

/-- A modification is the family of tensor products of its 2-cells at the generating objects. -/
theorem modification_app_eq
    (μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
      ((evalComponents φ').transformation σ' h')) :
    μ.app = fun a : P.Free => wordTensor₂ (fun x => μ.app ⟨.of x⟩) a.word :=
  eq_of_isStructureCompatible (isStructureCompatible_app μ)
    (isStructureCompatible_wordTensor₂ h h' _) fun _ => rfl

/-- The tensor products of the 2-cells of a modification at the generating objects are natural at
the generating 1-morphisms. -/
theorem isNatural_modification
    (μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
      ((evalComponents φ').transformation σ' h')) {x y : Word P.Obj} (f : P.Hom x y) :
    BicatSquare.IsNatural (σ f) (σ' f) (wordTensor₂ (fun x => μ.app ⟨.of x⟩) x)
      (wordTensor₂ (fun x => μ.app ⟨.of x⟩) y) := by
  have e := (isNaturalAt_iff (θ := (evalComponents φ).transformation σ h)
    (θ' := (evalComponents φ').transformation σ' h') (m := μ.app) (ofHom f)).2
      (μ.naturality (ofHom f))
  rw [modification_app_eq h h' μ] at e
  exact e

/-- 2-cells at the generating objects whose tensor products are natural at the generating
1-morphisms are those of exactly one modification. -/
theorem existsUnique_evalModification (c : ∀ x : P.Obj, φ x ⟶ φ' x)
    (hc : ∀ {x y : Word P.Obj} (f : P.Hom x y),
      BicatSquare.IsNatural (σ f) (σ' f) (wordTensor₂ c x) (wordTensor₂ c y)) :
    ∃! μ : SymmetricMonoidalModification ((evalComponents φ).transformation σ h)
      ((evalComponents φ').transformation σ' h'), ∀ x : P.Obj, μ.app ⟨.of x⟩ = c x :=
  ⟨modificationOfFamily (isStructureCompatible_wordTensor₂ h h' c) fun f => hc f,
    fun _ => rfl, fun _ hμ => modification_ext hμ⟩

end Canon.SymmetricMonoidalPresentation.Free
