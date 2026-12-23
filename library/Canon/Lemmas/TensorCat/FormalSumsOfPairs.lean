/-
The category of formal direct sums of pairs is the Deligne product of two modular categories.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.CategoryTheory.MatMonoidal.Twist
import Canon.Lemmas.DeligneProduct.LinearProductMap
import Canon.Lemmas.FurtherTheory.BraidedDeligneUnique
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.TensorCat.ModularDeligneProduct

/-!
# The modular Deligne product as formal direct sums of pairs

Let `C` and `D` be modular categories over a field `k`. The category
`TensorCat.DeligneProduct k C D` has the finite formal direct sums of pairs `(X, Y)` as objects.
The morphisms between two pairs are the tensor product `Hom(X, X') ⊗ₖ Hom(Y, Y')`, those between
two formal sums are the matrices of such elements, and composition, tensor product, unit and
braiding are those of `C` and `D` in each coordinate. This file adds the duals and the twist.

* `TensorCat.LinearProduct.rightRigidCategory`: the dual of a pair is the pair of the duals.
* `TensorCat.DeligneProduct.twist`: the twist is `θ_X ⊗ θ'_Y` on each member `(X, Y)` of a formal
  sum.
* `TensorCat.DeligneProduct.formalSums_structure`: the category of formal sums, written out.
* `TensorCat.DeligneProduct.isModularDeligneProduct`: with these structures the category of formal
  sums is the Deligne product of `C` and `D` in the sense of `TensorCat.IsModularDeligneProduct`.
* `TensorCat.IsModularDeligneProduct.exists_braidedEquivalence_formalSums`: conversely, every
  Deligne product of `C` and `D` in this sense is braided equivalent to the category of formal sums.
-/

universe w v u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

section Linear

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The automorphism of the identity functor of the linear product of `C` and `D` whose component
at a pair `(X, Y)` is `θ_X ⊗ θ'_Y`. -/
def LinearProduct.twist (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    𝟭 (LinearProduct k C D) ≅ 𝟭 (LinearProduct k C D) :=
  NatIso.ofComponents (fun p => LinearProduct.isoMk (θ.app p.1) (θ'.app p.2)) fun {p q} s => by
    induction s using LinearProduct.hom_induction with
    | add s s' hs hs' =>
      simp only [Functor.id_map] at hs hs' ⊢
      rw [Preadditive.add_comp, Preadditive.comp_add, hs, hs']
    | homMk f g =>
      exact congrArg₂ (LinearProduct.homMk (p := p) (q := q)) (θ.hom.naturality f)
        (θ'.hom.naturality g)

/-- The twist of the category of formal direct sums of pairs: on each member `(X, Y)` of a formal
sum it is `θ_X ⊗ θ'_Y`. -/
noncomputable def DeligneProduct.twist (k : Type w) [Field k] [Linear k C] [Linear k D]
    (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    𝟭 (DeligneProduct k C D) ≅ 𝟭 (DeligneProduct k C D) :=
  Mat_.twist (LinearProduct.twist θ θ')

/-- On a pair `(X, Y)` the twist of the category of formal sums is the image of
`(θ_X, θ'_Y)`. -/
theorem DeligneProduct.isProdTwist_twist (θ : 𝟭 C ≅ 𝟭 C) (θ' : 𝟭 D ≅ 𝟭 D) :
    IsProdTwist (box k C D) θ θ' (twist k θ θ') := fun X Y =>
  (Mat_.twist_hom_app _ _).trans (box_map_eq_mono (k := k) (Z := (X, Y)) (Z' := (X, Y))
    (Prod.mkHom (θ.hom.app X) (θ'.hom.app Y))).symm

end Linear

section Monoidal

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RightRigidCategory D]

/-- The pair of the duals is dual to the pair, by the tensors of the coevaluations and of the
evaluations. -/
@[instance_reducible]
def LinearProduct.exactPairing (p : LinearProduct k C D) :
    ExactPairing p ((p.1ᘁ, p.2ᘁ) : LinearProduct k C D) where
  coevaluation' := homMk (p := 𝟙_ (LinearProduct k C D))
    (q := p ⊗ ((p.1ᘁ, p.2ᘁ) : LinearProduct k C D)) (η_ p.1 p.1ᘁ) (η_ p.2 p.2ᘁ)
  evaluation' := homMk (p := ((p.1ᘁ, p.2ᘁ) : LinearProduct k C D) ⊗ p)
    (q := 𝟙_ (LinearProduct k C D)) (ε_ p.1 p.1ᘁ) (ε_ p.2 p.2ᘁ)
  coevaluation_evaluation' :=
    congrArg₂ (homMk (p := ((p.1ᘁ, p.2ᘁ) : LinearProduct k C D) ⊗ 𝟙_ (LinearProduct k C D))
        (q := 𝟙_ (LinearProduct k C D) ⊗ ((p.1ᘁ, p.2ᘁ) : LinearProduct k C D)))
      (show (𝟙 (p.1ᘁ : C) ⊗ₘ η_ p.1 p.1ᘁ) ≫ (α_ (p.1ᘁ : C) p.1 p.1ᘁ).inv ≫
          (ε_ p.1 p.1ᘁ ⊗ₘ 𝟙 (p.1ᘁ : C)) = (ρ_ (p.1ᘁ : C)).hom ≫ (λ_ (p.1ᘁ : C)).inv by simp)
      (show (𝟙 (p.2ᘁ : D) ⊗ₘ η_ p.2 p.2ᘁ) ≫ (α_ (p.2ᘁ : D) p.2 p.2ᘁ).inv ≫
          (ε_ p.2 p.2ᘁ ⊗ₘ 𝟙 (p.2ᘁ : D)) = (ρ_ (p.2ᘁ : D)).hom ≫ (λ_ (p.2ᘁ : D)).inv by simp)
  evaluation_coevaluation' :=
    congrArg₂ (homMk (p := 𝟙_ (LinearProduct k C D) ⊗ p) (q := p ⊗ 𝟙_ (LinearProduct k C D)))
      (show (η_ p.1 p.1ᘁ ⊗ₘ 𝟙 p.1) ≫ (α_ p.1 (p.1ᘁ : C) p.1).hom ≫ (𝟙 p.1 ⊗ₘ ε_ p.1 p.1ᘁ) =
          (λ_ p.1).hom ≫ (ρ_ p.1).inv by simp)
      (show (η_ p.2 p.2ᘁ ⊗ₘ 𝟙 p.2) ≫ (α_ p.2 (p.2ᘁ : D) p.2).hom ≫ (𝟙 p.2 ⊗ₘ ε_ p.2 p.2ᘁ) =
          (λ_ p.2).hom ≫ (ρ_ p.2).inv by simp)

/-- The linear product of two categories with duals has duals, in each coordinate. -/
@[instance_reducible]
def LinearProduct.rightRigidCategory : RightRigidCategory (LinearProduct k C D) where
  rightDual p := { rightDual := (p.1ᘁ, p.2ᘁ), exact := exactPairing p }

attribute [local instance] LinearProduct.rightRigidCategory matCompletionLinear
  Mat_.monoidalLinear_envelope

variable [BraidedCategory C] [BraidedCategory D]

open TensorProduct in
/-- **The category of formal sums, written out.** An object `Z` is a finite family of pairs
`((Z.X i).1, (Z.X i).2)`, and a morphism from `Z` to `Z'` is a matrix of elements of the tensor
products of the morphism spaces of `C` and `D`.  Composition, tensor product, unit, duals and
braiding of the pairs are those of `C` and `D` in each coordinate. -/
theorem DeligneProduct.formalSums_structure :
    (∀ Z Z' : DeligneProduct k C D, (Z ⟶ Z') =
      ∀ (i : Z.ι) (j : Z'.ι), ((Z.X i).1 ⟶ (Z'.X j).1) ⊗[k] ((Z.X i).2 ⟶ (Z'.X j).2)) ∧
    𝟙_ (LinearProduct k C D) = (𝟙_ C, 𝟙_ D) ∧
    ∀ p q r : LinearProduct k C D, p ⊗ q = (p.1 ⊗ q.1, p.2 ⊗ q.2) ∧ pᘁ = (p.1ᘁ, p.2ᘁ) ∧
      (β_ p q).hom = (β_ p.1 q.1).hom ⊗ₜ[k] (β_ p.2 q.2).hom ∧
      ∀ (f : p.1 ⟶ q.1) (g : p.2 ⟶ q.2) (f' : q.1 ⟶ r.1) (g' : q.2 ⟶ r.2),
        CategoryStruct.comp (X := p) (Y := q) (Z := r) (f ⊗ₜ[k] g) (f' ⊗ₜ[k] g') =
          (f ≫ f') ⊗ₜ[k] (g ≫ g') :=
  ⟨fun _ _ => rfl, rfl, fun _ _ _ => ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl⟩⟩

/-- **The source's construction is a Deligne product.** For all modular categories `C` and `D` the
category of finite formal direct sums of pairs `(X, Y)`, with `Hom(X, X') ⊗ₖ Hom(Y, Y')` as
morphisms between pairs and with the tensor product, unit, duals, braiding and twist of `C` and
`D` in each coordinate, is the Deligne product of `C` and `D`, by the inclusion of the pairs. -/
theorem DeligneProduct.isModularDeligneProduct {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D}
    (h : IsModular k θ) (h' : IsModular k θ') :
    IsModularDeligneProduct k (box k C D) θ θ' (twist k θ θ') :=
  ⟨h, h', isDeligneProduct_box k C D, isProdBraided_box k C D, isProdTwist_twist θ θ'⟩

/-- **Every Deligne product is the source's construction.** Let `T : C × D ⥤ E` and `θE` be a
Deligne product of the modular categories `C` and `D`. Then the category of finite formal direct
sums of pairs is linearly and braided equivalent to `E`, by an equivalence that sends a pair
`(X, Y)` to `T (X, Y)` and the twist of the formal sums to `θE`. -/
theorem IsModularDeligneProduct.exists_braidedEquivalence_formalSums {E : Type u₃} [Category.{v} E]
    [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [MonoidalPreadditive E]
    [MonoidalLinear k E] [RightRigidCategory E] {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C}
    {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E} (h : IsModularDeligneProduct k T θ θ' θE) :
    ∃ (F : DeligneProduct k C D ⥤ E) (_ : F.Braided) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence ∧ Nonempty (DeligneProduct.box k C D ⋙ F ≅ T) ∧
        ∀ Z, F.map ((DeligneProduct.twist k θ θ').hom.app Z) = θE.hom.app (F.obj Z) := by
  obtain ⟨F, h₁, h₂, h₃, h₄, h₅, h₆⟩ := FurtherTheory.exists_braidedEquivalence_map_twist
    (DeligneProduct.isDeligneProduct_box k C D) (DeligneProduct.isProdBraided_box k C D) h.2.2.1
    h.2.2.2.1
  exact ⟨F, h₁, h₂, h₃, h₄, h₅, h₆ (DeligneProduct.isProdTwist_twist θ θ') h.2.2.2.2⟩

end Monoidal

end TensorCat
