/-
The unitary condensable algebra of a boson of order two.
-/
import Canon.Lemmas.TensorCat.CStar.OrthogonalBiproduct
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive

/-!
# The unitary algebra `𝟙 ⊕ X` of a boson of order two

Let `X` be an object of a braided monoidal category with an isomorphism `ε : X ⊗ X ≅ 𝟙` and
trivial braiding with itself.  The direct sum `𝟙 ⊕ X` is a condensable algebra
(`TensorCat.exists_isCondensable_of_boson`).  In a unitary fusion category with a positive
dagger the sum may be taken orthogonal, and for a unitary `ε` the algebra is then a special
Frobenius algebra for the dagger of its multiplication.

## Main definitions and results

* `TensorCat.IsBosonSum A r p q ε`: the algebra `A` is the direct sum of the unit object,
  included by its unit, and of `X`, included by `r`, with projections `p` and `q`, and the
  square of `r` is the unit of `A` along `ε`.
* `TensorCat.IsBosonSum.mul_eq`: the multiplication of such an algebra, by components.
* `TensorCat.IsBosonSum.comul`, `TensorCat.IsBosonSum.comul_comp_mul`,
  `TensorCat.IsBosonSum.frobenius`: the comultiplication that splits an element into all
  products; followed by the multiplication it is twice the identity, and it satisfies the
  Frobenius law.
* `TensorCat.IsBosonSum.centralize`: the algebra centralizes every object that `X` centralizes.
* `TensorCat.IsBosonSum.dagger_mul`: for an orthogonal sum (`p = η†`, `q = r†`) and a unitary
  `ε`, the comultiplication is the dagger of the multiplication; hence
  `TensorCat.IsBosonSum.dagger_mul_comp_mul`, `TensorCat.IsBosonSum.dagger_mul_frobenius`,
  `TensorCat.IsBosonSum.dagger_mul_frobenius'`.
* `TensorCat.exists_isCondensable_isBosonSum`: in a unitary braided fusion category with a
  positive dagger, a boson `X` of order two with a unitary `ε` and no non-zero morphism from
  the unit object has a condensable algebra on an orthogonal sum `𝟙 ⊕ X`.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace TensorCat

section Split

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- An algebra `A` is the direct sum of the unit object, included by its unit, and of an object
`X`, included by `r : X ⟶ A`, with projections `p` and `q`, and the square of `r` is the unit
of `A` along `ε : X ⊗ X ≅ 𝟙`. -/
structure IsBosonSum (A : C) [MonObj A] {X : C} (r : X ⟶ A) (p : A ⟶ 𝟙_ C) (q : A ⟶ X)
    (ε : X ⊗ X ≅ 𝟙_ C) : Prop where
  /-- The unit of `A` is a section of `p`. -/
  one_comp_p : η[A] ≫ p = 𝟙 _
  /-- The inclusion `r` is a section of `q`. -/
  r_comp_q : r ≫ q = 𝟙 _
  /-- The summand `𝟙` does not map to the summand `X`. -/
  one_comp_q : η[A] ≫ q = 0
  /-- The summand `X` does not map to the summand `𝟙`. -/
  r_comp_p : r ≫ p = 0
  /-- The two summands exhaust `A`. -/
  total : p ≫ η[A] + q ≫ r = 𝟙 A
  /-- The square of the inclusion of `X` is the unit of `A`, along `ε`. -/
  mul : (r ⊗ₘ r) ≫ μ[A] = ε.hom ≫ η[A]

namespace IsBosonSum

variable {A : C} [MonObj A] {X : C} {r : X ⟶ A} {p : A ⟶ 𝟙_ C} {q : A ⟶ X}
  {ε : X ⊗ X ≅ 𝟙_ C}

omit [Preadditive C] in
/-- The product of the unit of an algebra with itself is the unit. -/
theorem one_tensorHom_one_comp_mul (A : C) [MonObj A] :
    (η[A] ⊗ₘ η[A]) ≫ μ[A] = (λ_ (𝟙_ C)).hom ≫ η[A] := by
  rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

omit [Preadditive C] in
/-- The product of the unit of an algebra with a morphism `r` to the algebra is `r`. -/
theorem one_tensorHom_comp_mul (r : X ⟶ A) :
    (η[A] ⊗ₘ r) ≫ μ[A] = (λ_ X).hom ≫ r := by
  rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]

omit [Preadditive C] in
/-- The product of a morphism `r` to an algebra with the unit of the algebra is `r`. -/
theorem tensorHom_one_comp_mul (r : X ⟶ A) :
    (r ⊗ₘ η[A]) ≫ μ[A] = (ρ_ X).hom ≫ r := by
  rw [tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]

variable [MonoidalPreadditive C]

/-- The tensor square of `A` is the direct sum of the four tensor products of the summands. -/
theorem tensor_total (h : IsBosonSum A r p q ε) :
    (p ⊗ₘ p) ≫ (η[A] ⊗ₘ η[A]) + (p ⊗ₘ q) ≫ (η[A] ⊗ₘ r) + (q ⊗ₘ p) ≫ (r ⊗ₘ η[A]) +
      (q ⊗ₘ q) ≫ (r ⊗ₘ r) = 𝟙 (A ⊗ A) := by
  simp only [tensorHom_comp_tensorHom]
  rw [add_assoc, ← MonoidalPreadditive.tensor_add, ← MonoidalPreadditive.tensor_add,
    ← MonoidalPreadditive.add_tensor, h.total, id_tensorHom_id]

/-- Morphisms out of the tensor square of `A` are determined by their restrictions to the four
tensor products of the summands. -/
theorem hom_ext (h : IsBosonSum A r p q ε) {Y : C} {f g : A ⊗ A ⟶ Y}
    (h₀₀ : (η[A] ⊗ₘ η[A]) ≫ f = (η[A] ⊗ₘ η[A]) ≫ g)
    (h₀₁ : (η[A] ⊗ₘ r) ≫ f = (η[A] ⊗ₘ r) ≫ g)
    (h₁₀ : (r ⊗ₘ η[A]) ≫ f = (r ⊗ₘ η[A]) ≫ g)
    (h₁₁ : (r ⊗ₘ r) ≫ f = (r ⊗ₘ r) ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← h.tensor_total]
  simp only [Preadditive.add_comp, Category.assoc, h₀₀, h₀₁, h₁₀, h₁₁]

/-- The multiplication of `A`, by components: the unitors on `𝟙 ⊗ 𝟙`, `𝟙 ⊗ X` and `X ⊗ 𝟙`, and
`ε` on `X ⊗ X`. -/
theorem mul_eq (h : IsBosonSum A r p q ε) :
    μ[A] = (p ⊗ₘ p) ≫ (λ_ (𝟙_ C)).hom ≫ η[A] + (p ⊗ₘ q) ≫ (λ_ X).hom ≫ r +
      (q ⊗ₘ p) ≫ (ρ_ X).hom ≫ r + (q ⊗ₘ q) ≫ ε.hom ≫ η[A] := by
  conv_lhs => rw [← Category.id_comp μ[A], ← h.tensor_total]
  simp only [Preadditive.add_comp, Category.assoc, one_tensorHom_comp_mul,
    tensorHom_one_comp_mul, h.mul]
  rw [unitors_equal]

/-- The comultiplication of the algebra `𝟙 ⊕ X`: on each summand, the sum of the inverses of the
two components of the multiplication that land in it. -/
def comul (A : C) [MonObj A] {X : C} (r : X ⟶ A) (p : A ⟶ 𝟙_ C) (q : A ⟶ X)
    (ε : X ⊗ X ≅ 𝟙_ C) : A ⟶ A ⊗ A :=
  p ≫ (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) + q ≫ (λ_ X).inv ≫ (η[A] ⊗ₘ r) +
    q ≫ (ρ_ X).inv ≫ (r ⊗ₘ η[A]) + p ≫ ε.inv ≫ (r ⊗ₘ r)

omit [MonoidalPreadditive C] in
/-- The comultiplication on the summand `𝟙`. -/
theorem one_comp_comul (h : IsBosonSum A r p q ε) :
    η[A] ≫ comul A r p q ε = (λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A]) + ε.inv ≫ (r ⊗ₘ r) := by
  simp only [comul, Preadditive.comp_add, reassoc_of% h.one_comp_p, reassoc_of% h.one_comp_q,
    Limits.zero_comp, add_zero]

omit [MonoidalPreadditive C] in
/-- The comultiplication on the summand `X`. -/
theorem r_comp_comul (h : IsBosonSum A r p q ε) :
    r ≫ comul A r p q ε = (λ_ X).inv ≫ (η[A] ⊗ₘ r) + (ρ_ X).inv ≫ (r ⊗ₘ η[A]) := by
  simp only [comul, Preadditive.comp_add, reassoc_of% h.r_comp_p, reassoc_of% h.r_comp_q,
    Limits.zero_comp, add_zero, zero_add]

omit [MonoidalPreadditive C] in
/-- The comultiplication followed by the multiplication is twice the identity. -/
theorem comul_comp_mul (h : IsBosonSum A r p q ε) :
    comul A r p q ε ≫ μ[A] = 𝟙 A + 𝟙 A := by
  simp only [comul, Preadditive.add_comp, Category.assoc, one_tensorHom_comp_mul,
    tensorHom_one_comp_mul, h.mul, Iso.inv_hom_id_assoc]
  rw [← unitors_equal, Iso.inv_hom_id_assoc, h.total, add_assoc, add_comm (q ≫ r), h.total]

omit [Preadditive C] in
/-- The product of the last two of three morphisms to an algebra, after a morphism `n` into the
tensor product of the sources of the first two. -/
theorem tensorHom_comp_associator_comp_whiskerLeft_mul {X₀ X₁ X₂ Y Z₀ : C} (n : X₀ ⟶ X₁ ⊗ X₂)
    (x₁ : X₁ ⟶ A) (x₂ : X₂ ⟶ A) (y : Y ⟶ A) (m : X₂ ⊗ Y ⟶ Z₀) (z : Z₀ ⟶ A)
    (hm : (x₂ ⊗ₘ y) ≫ μ[A] = m ≫ z) :
    ((n ≫ (x₁ ⊗ₘ x₂)) ⊗ₘ y) ≫ (α_ A A A).hom ≫ A ◁ μ[A] =
      n ▷ Y ≫ (α_ X₁ X₂ Y).hom ≫ X₁ ◁ m ≫ (x₁ ⊗ₘ z) := by
  have h1 : (n ≫ (x₁ ⊗ₘ x₂)) ⊗ₘ y = n ▷ Y ≫ ((x₁ ⊗ₘ x₂) ⊗ₘ y) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h2 : (x₁ ⊗ₘ (x₂ ⊗ₘ y)) ≫ A ◁ μ[A] = X₁ ◁ m ≫ (x₁ ⊗ₘ z) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id, hm, ← id_tensorHom,
      tensorHom_comp_tensorHom, Category.id_comp]
  rw [h1, Category.assoc, associator_naturality_assoc, h2]

omit [MonoidalPreadditive C] in
/-- The isomorphism `ε : X ⊗ X ≅ 𝟙` is associative: the two ways of contracting two of three
factors `X` agree. -/
theorem assoc (h : IsBosonSum A r p q ε) :
    ε.hom ▷ X ≫ (λ_ X).hom = (α_ X X X).hom ≫ X ◁ ε.hom ≫ (ρ_ X).hom := by
  have : Mono r := (SplitMono.mk q h.r_comp_q).mono
  rw [← cancel_mono r]
  have h1 : ((r ⊗ₘ r) ⊗ₘ r) ≫ μ[A] ▷ A ≫ μ[A] = ε.hom ▷ X ≫ (λ_ X).hom ≫ r := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, h.mul,
      ← one_tensorHom_comp_mul r, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
      Category.id_comp]
  have h2 : ((r ⊗ₘ r) ⊗ₘ r) ≫ (α_ A A A).hom ≫ A ◁ μ[A] ≫ μ[A] =
      (α_ X X X).hom ≫ X ◁ ε.hom ≫ (ρ_ X).hom ≫ r := by
    rw [associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, h.mul, ← tensorHom_one_comp_mul r, ← id_tensorHom,
      tensorHom_comp_tensorHom_assoc, Category.id_comp]
  rw [Category.assoc, Category.assoc, Category.assoc, ← h1, ← h2, MonObj.mul_assoc]

/-! The eight instances of associativity for the components of the multiplication: the first
seven are coherence and naturality of the unitors, the last is the associativity of `ε`. -/

section Coherence

omit [Preadditive C]

/-- Associativity of the components of the multiplication on three copies of the unit: coherence of
the unitors. -/
private theorem coh₀₀₀ :
    (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom =
      (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).inv := by
  monoidal

/-- Associativity of the components of the multiplication on the unit, the unit and `X`: coherence
of the unitors. -/
private theorem coh₀₀₁ (X : C) :
    (λ_ (𝟙_ C)).inv ▷ X ≫ (α_ (𝟙_ C) (𝟙_ C) X).hom ≫ 𝟙_ C ◁ (λ_ X).hom =
      (λ_ X).hom ≫ (λ_ X).inv := by
  monoidal

/-- Associativity of the components of the multiplication on the unit, `X` and the unit: coherence
of the unitors. -/
private theorem coh₀₁₀ (X : C) :
    (λ_ X).inv ▷ 𝟙_ C ≫ (α_ (𝟙_ C) X (𝟙_ C)).hom ≫ 𝟙_ C ◁ (ρ_ X).hom =
      (ρ_ X).hom ≫ (λ_ X).inv := by
  monoidal

/-- Associativity of the components of the multiplication on `X`, the unit and the unit: coherence
of the unitors. -/
private theorem coh₁₀₀ (X : C) :
    (ρ_ X).inv ▷ 𝟙_ C ≫ (α_ X (𝟙_ C) (𝟙_ C)).hom ≫ X ◁ (λ_ (𝟙_ C)).hom =
      (ρ_ X).hom ≫ (ρ_ X).inv := by
  monoidal

/-- Associativity of the components of the multiplication on `X`, the unit and `X`: coherence of the
unitors. -/
private theorem coh₁₀₁ (X : C) :
    (ρ_ X).inv ▷ X ≫ (α_ X (𝟙_ C) X).hom ≫ X ◁ (λ_ X).hom = 𝟙 (X ⊗ X) := by
  monoidal

/-- Associativity of the components of the multiplication on the unit, `X` and `X`: naturality of
the left unitor along `ε`. -/
private theorem coh₀₁₁ {X : C} (ε : X ⊗ X ≅ 𝟙_ C) :
    (λ_ X).inv ▷ X ≫ (α_ (𝟙_ C) X X).hom ≫ 𝟙_ C ◁ ε.hom = ε.hom ≫ (λ_ (𝟙_ C)).inv := by
  rw [leftUnitor_inv_naturality]
  monoidal

/-- Associativity of the components of the multiplication on `X`, `X` and the unit: naturality of
the right unitor along the inverse of `ε`. -/
private theorem coh₁₁₀ {X : C} (ε : X ⊗ X ≅ 𝟙_ C) :
    ε.inv ▷ 𝟙_ C ≫ (α_ X X (𝟙_ C)).hom ≫ X ◁ (ρ_ X).hom = (λ_ (𝟙_ C)).hom ≫ ε.inv := by
  rw [unitors_equal, ← rightUnitor_naturality]
  monoidal

end Coherence

omit [MonoidalPreadditive C] in
/-- Associativity of the components of the multiplication on three copies of `X`: the associativity
of `ε`. -/
private theorem coh₁₁₁ (h : IsBosonSum A r p q ε) :
    ε.inv ▷ X ≫ (α_ X X X).hom ≫ X ◁ ε.hom = (λ_ X).hom ≫ (ρ_ X).inv := by
  rw [← cancel_mono (ρ_ X).hom, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← h.assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
    Category.id_comp]

/-- **The Frobenius law** for the comultiplication: comultiplying the first factor of a product
and multiplying the last two of the three factors is multiplying and then comultiplying. -/
theorem frobenius (h : IsBosonSum A r p q ε) :
    comul A r p q ε ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ comul A r p q ε := by
  have hw : ∀ {Y Z : C} (x : Y ⟶ A) (y : Z ⟶ A),
      (x ⊗ₘ y) ≫ comul A r p q ε ▷ A = (x ≫ comul A r p q ε) ⊗ₘ y := fun x y => by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  refine h.hom_ext ?_ ?_ ?_ ?_
  · rw [reassoc_of% hw, h.one_comp_comul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (one_tensorHom_one_comp_mul A),
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (tensorHom_one_comp_mul r),
      reassoc_of% (one_tensorHom_one_comp_mul A), h.one_comp_comul, Preadditive.comp_add,
      reassoc_of% (coh₀₀₀ (C := C)), reassoc_of% (coh₁₁₀ ε)]
  · rw [reassoc_of% hw, h.one_comp_comul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (one_tensorHom_comp_mul r),
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ h.mul,
      reassoc_of% (one_tensorHom_comp_mul r), h.r_comp_comul, Preadditive.comp_add,
      reassoc_of% (coh₀₀₁ X), reassoc_of% h.coh₁₁₁]
  · rw [reassoc_of% hw, h.r_comp_comul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (tensorHom_one_comp_mul r),
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (one_tensorHom_one_comp_mul A),
      reassoc_of% (tensorHom_one_comp_mul r), h.r_comp_comul, Preadditive.comp_add,
      reassoc_of% (coh₀₁₀ X), reassoc_of% (coh₁₀₀ X)]
  · rw [reassoc_of% hw, h.r_comp_comul, MonoidalPreadditive.add_tensor, Preadditive.add_comp,
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ h.mul,
      tensorHom_comp_associator_comp_whiskerLeft_mul _ _ _ _ _ _ (one_tensorHom_comp_mul r),
      reassoc_of% h.mul, h.one_comp_comul, Preadditive.comp_add,
      reassoc_of% (coh₀₁₁ ε), reassoc_of% (coh₁₀₁ X), Iso.hom_inv_id_assoc]

/-- The algebra `𝟙 ⊕ X` centralizes every object that `X` centralizes. -/
theorem centralize [BraidedCategory C] (h : IsBosonSum A r p q ε) {V : C}
    (hV : Centralize X V) : Centralize A V := by
  unfold Centralize
  have h1 : η[A] ▷ V ≫ (β_ A V).hom ≫ (β_ V A).hom = η[A] ▷ V := by
    rw [doubleBraiding_naturality_left, reassoc_of% (show (β_ (𝟙_ C) V).hom ≫
      (β_ V (𝟙_ C)).hom = 𝟙 _ from centralize_unit_left V)]
  have h2 : r ▷ V ≫ (β_ A V).hom ≫ (β_ V A).hom = r ▷ V := by
    rw [doubleBraiding_naturality_left, reassoc_of% (show (β_ X V).hom ≫ (β_ V X).hom = 𝟙 _
      from hV)]
  calc (β_ A V).hom ≫ (β_ V A).hom
      = (p ≫ η[A] + q ≫ r) ▷ V ≫ (β_ A V).hom ≫ (β_ V A).hom := by
        rw [h.total, id_whiskerRight, Category.id_comp]
    _ = 𝟙 (A ⊗ V) := by
        rw [MonoidalPreadditive.add_whiskerRight, comp_whiskerRight, comp_whiskerRight,
          Preadditive.add_comp, Category.assoc, Category.assoc, h1, h2, ← comp_whiskerRight,
          ← comp_whiskerRight, ← MonoidalPreadditive.add_whiskerRight, h.total,
          id_whiskerRight]

end IsBosonSum

end Split

section Dagger

open DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]
  {A : C} [MonObj A] {X : C} {r : X ⟶ A} {ε : X ⊗ X ≅ 𝟙_ C}

namespace IsBosonSum

/-- For an orthogonal sum and a unitary `ε`, the dagger of the multiplication is the
comultiplication. -/
theorem dagger_mul (h : IsBosonSum A r (dagger η[A]) (dagger r) ε) (hε : dagger ε.hom = ε.inv) :
    dagger μ[A] = comul A r (dagger η[A]) (dagger r) ε := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  conv_lhs => rw [h.mul_eq]
  simp only [map_add, dagger_comp, IsUnitaryFusion.dagger_tensorHom, dagger_dagger,
    IsUnitaryFusion.dagger_leftUnitor, IsUnitaryFusion.dagger_rightUnitor, hε, comul,
    Category.assoc]

/-- The algebra is special: the comultiplication followed by the multiplication is twice the
identity. -/
theorem dagger_mul_comp_mul (h : IsBosonSum A r (dagger η[A]) (dagger r) ε)
    (hε : dagger ε.hom = ε.inv) : dagger μ[A] ≫ μ[A] = (2 : ℂ) • 𝟙 A := by
  rw [h.dagger_mul hε, h.comul_comp_mul, two_smul]

/-- The Frobenius law for the dagger of the multiplication. -/
theorem dagger_mul_frobenius (h : IsBosonSum A r (dagger η[A]) (dagger r) ε)
    (hε : dagger ε.hom = ε.inv) :
    dagger μ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ dagger μ[A] := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  rw [h.dagger_mul hε, h.frobenius]

/-- The mirror image of the Frobenius law for the dagger of the multiplication. -/
theorem dagger_mul_frobenius' (h : IsBosonSum A r (dagger η[A]) (dagger r) ε)
    (hε : dagger ε.hom = ε.inv) :
    A ◁ dagger μ[A] ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ dagger μ[A] := by
  have h1 := congrArg dagger (h.dagger_mul_frobenius hε)
  rw [dagger_comp, dagger_comp, dagger_comp, dagger_dagger, IsUnitaryFusion.dagger_whiskerLeft,
    IsUnitaryFusion.dagger_whiskerRight, IsUnitaryFusion.dagger_associator, dagger_dagger,
    Category.assoc] at h1
  exact h1

end IsBosonSum

end Dagger

section Exists

open DaggerCategory Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C]

/-- **The unitary condensable algebra `𝟙 ⊕ X` of a boson of order two.**  Let `X` be an object
of a unitary braided fusion category with a unitary isomorphism
`ε : X ⊗ X ≅ 𝟙`, whose braiding with itself is the identity and to which the unit object has no
non-zero morphism.  Then there are a condensable algebra `A` and an isometry `r : X ⟶ A` such
that `A` is the orthogonal sum of the unit object, included by the unit of `A`, and of `X`,
included by `r`, and the square of `r` is the unit along `ε`.  The dagger of the multiplication
is then a comultiplication for which `A` is a special Frobenius algebra
(`TensorCat.IsBosonSum.dagger_mul_comp_mul`, `TensorCat.IsBosonSum.dagger_mul_frobenius`). -/
theorem exists_isCondensable_isBosonSum (X : C) (ε : X ⊗ X ≅ 𝟙_ C)
    (hε : dagger ε.hom = ε.inv) (hβ : (β_ X X).hom = 𝟙 (X ⊗ X))
    (hX : ∀ f : 𝟙_ C ⟶ X, f = 0) :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A) (r : X ⟶ A), IsCondensable ℂ A ∧
      IsBosonSum A r (dagger η[A]) (dagger r) ε := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts ℂ C
  have hs : Simple (𝟙_ C) := IsFusion.simple_unit ℂ C
  have hU : ∀ f : 𝟙_ C ⟶ 𝟙_ C, ∃ c : ℂ, f = c • 𝟙 (𝟙_ C) := fun f =>
    IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ hs f
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  obtain ⟨A₀, i₁, i₂, hA₀, b, e, ⟨hb⟩, hη, hμ⟩ :=
    exists_isCondensable_of_boson ℂ two_ne_zero X ε hβ hU h1 hX
  obtain ⟨W, u, w, huu, hww, huw, htot⟩ := exists_isometries_binary (𝟙_ C) X
  have hwu : w ≫ dagger u = 0 := by
    have := congrArg dagger huw
    rwa [dagger_comp, dagger_dagger, map_zero] at this
  -- the decomposition of `A₀`
  have hη₀ : η[A₀] = b.inl ≫ e.inv := by rw [← hη, Category.assoc, e.hom_inv_id, Category.comp_id]
  let r₀ : X ⟶ A₀ := b.inr ≫ e.inv
  let p₀ : A₀ ⟶ 𝟙_ C := e.hom ≫ b.fst
  let q₀ : A₀ ⟶ X := e.hom ≫ b.snd
  have h₁ : η[A₀] ≫ p₀ = 𝟙 _ := by
    change η[A₀] ≫ e.hom ≫ b.fst = 𝟙 _
    rw [reassoc_of% hη, b.inl_fst]
  have h₂ : r₀ ≫ q₀ = 𝟙 _ := by
    change (b.inr ≫ e.inv) ≫ e.hom ≫ b.snd = 𝟙 _
    rw [Category.assoc, e.inv_hom_id_assoc, b.inr_snd]
  have h₃ : η[A₀] ≫ q₀ = 0 := by
    change η[A₀] ≫ e.hom ≫ b.snd = 0
    rw [reassoc_of% hη, b.inl_snd]
  have h₄ : r₀ ≫ p₀ = 0 := by
    change (b.inr ≫ e.inv) ≫ e.hom ≫ b.fst = 0
    rw [Category.assoc, e.inv_hom_id_assoc, b.inr_fst]
  have h₅ : p₀ ≫ η[A₀] + q₀ ≫ r₀ = 𝟙 A₀ := by
    change (e.hom ≫ b.fst) ≫ η[A₀] + (e.hom ≫ b.snd) ≫ b.inr ≫ e.inv = 𝟙 A₀
    rw [hη₀, Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc b.fst,
      ← Category.assoc b.snd, ← Preadditive.add_comp, IsBilimit.binary_total hb,
      Category.id_comp, e.hom_inv_id]
  -- the isomorphism with the orthogonal sum
  let j : A₀ ≅ W :=
    { hom := p₀ ≫ u + q₀ ≫ w
      inv := dagger u ≫ η[A₀] + dagger w ≫ r₀
      hom_inv_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          reassoc_of% huu, reassoc_of% hww, reassoc_of% huw, reassoc_of% hwu, zero_comp,
          comp_zero, add_zero, zero_add]
        exact h₅
      inv_hom_id := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc,
          reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, reassoc_of% h₄, zero_comp,
          comp_zero, add_zero, zero_add]
        exact htot }
  let mW : MonObj W := MonObj.ofIso j
  have hηW : η[W] = u := by
    rw [MonObj.ofIso_one]
    change η[A₀] ≫ (p₀ ≫ u + q₀ ≫ w) = u
    rw [Preadditive.comp_add, reassoc_of% h₁, reassoc_of% h₃, zero_comp, add_zero]
  have hwj : w ≫ j.inv = b.inr ≫ e.inv := by
    change w ≫ (dagger u ≫ η[A₀] + dagger w ≫ r₀) = r₀
    rw [Preadditive.comp_add, reassoc_of% hwu, reassoc_of% hww, zero_comp, zero_add]
  have hμW : (w ⊗ₘ w) ≫ μ[W] = ε.hom ≫ η[W] := by
    rw [MonObj.ofIso_mul, tensorHom_comp_tensorHom_assoc, hwj, reassoc_of% hμ, MonObj.ofIso_one]
  have hsum : IsBosonSum W w (dagger η[W]) (dagger w) ε :=
    { one_comp_p := by rw [hηW]; exact huu
      r_comp_q := hww
      one_comp_q := by rw [hηW]; exact huw
      r_comp_p := by rw [hηW]; exact hwu
      total := by rw [hηW]; exact htot
      mul := hμW }
  have hcomm : IsCommMonObj W :=
    ⟨by rw [MonObj.ofIso_mul, ← BraidedCategory.braiding_naturality_assoc,
      IsCommMonObj.mul_comm_assoc]⟩
  have hsep : IsSeparableAlgebra W := by
    refine ⟨(2⁻¹ : ℂ) • dagger μ[W], ?_, ?_, ?_⟩
    · rw [Linear.smul_comp, hsum.dagger_mul_comp_mul hε, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    · rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
        hsum.dagger_mul_frobenius' hε]
    · rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
        hsum.dagger_mul_frobenius hε]
  have hu0 : u ≠ 0 := fun h0 => h1 (by rw [← huu, h0, zero_comp])
  have hconn : Module.finrank ℂ (𝟙_ C ⟶ W) = 1 := by
    rw [finrank_eq_one_iff_of_nonzero' u hu0]
    intro f
    obtain ⟨c, hc⟩ := hU (f ≫ dagger u)
    refine ⟨c, ?_⟩
    have hf : f = (f ≫ dagger u) ≫ u + (f ≫ dagger w) ≫ w := by
      rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, htot, Category.comp_id]
    rw [hf, hX (f ≫ dagger w), zero_comp, add_zero, hc, Linear.smul_comp, Category.id_comp]
  exact ⟨W, mW, hcomm, w, ⟨hcomm, hsep, hconn⟩, hsum⟩

end Exists

end TensorCat
