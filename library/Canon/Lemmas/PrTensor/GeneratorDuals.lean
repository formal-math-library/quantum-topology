/-
Duals of compact projective objects: in a cocomplete linear monoidal category generated under
small colimits by objects with duals, every compact projective object has a dual.
-/
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.TensorCat.ExactPairingRetract
import Canon.PrTensor.CompactProjective
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Equalizers
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Duals of generators give duals of all compact projective objects

Brochier, Jordan and Snyder, Definition-Proposition 1.3, (2) ⟹ (1): in a cocomplete linear
monoidal category that is generated under small colimits by a family of objects with duals,
every compact projective object has a dual.

## Exact pairings of biproducts

Finitely many exact pairings add up to an exact pairing of the biproducts.

## Compact projective objects are retracts of finite sums of generators

An object `x` whose linear Hom functor preserves small colimits, in a cocomplete linear
category generated under small colimits by a family `G`, admits finitely many maps
`s j : x ⟶ G (a j)` and `p j : G (a j) ⟶ x` with `∑ j, s j ≫ p j = 𝟙 x`.

## Duals

Idempotents split in a cocomplete category, so such an `x` has a right (left) dual as soon
as all the `G i` have right (left) duals.
-/

universe u

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

/-! ### Exact pairings of biproducts -/

section Pairing

variable {A : Type*} [Category A] [MonoidalCategory A]

open ExactPairing

/-- First zigzag composite of a pairing obtained from an exact pairing of `X` and `Y` by
composing the coevaluation with `a ⊗ b` and the evaluation with `c ⊗ d`, when `b ≫ c`
is absorbed by the evaluation. -/
theorem exactPairing_zigzag_fst {X Y P Q : A} [ExactPairing X Y] (a : X ⟶ P) (b : Y ⟶ Q) (c : Q ⟶ Y)
    (d : P ⟶ X) (h : (b ≫ c) ▷ P ≫ Y ◁ d ≫ ε_ X Y = Y ◁ d ≫ ε_ X Y) :
    (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (c ▷ P ≫ Y ◁ d ≫ ε_ X Y) =
      (λ_ P).hom ≫ (d ≫ a) ≫ (ρ_ P).inv := by
  calc (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (c ▷ P ≫ Y ◁ d ≫ ε_ X Y)
      = η_ X Y ▷ P ⊗≫ a ▷ (Y ⊗ P) ≫ P ◁ ((b ≫ c) ▷ P ≫ Y ◁ d ≫ ε_ X Y) := by monoidal
    _ = η_ X Y ▷ P ⊗≫ (a ▷ (Y ⊗ P) ≫ P ◁ (Y ◁ d ≫ ε_ X Y)) := by rw [h]
    _ = η_ X Y ▷ P ⊗≫ (X ◁ (Y ◁ d ≫ ε_ X Y) ≫ a ▷ 𝟙_ A) := by rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ X Y ▷ P ≫ (X ⊗ Y) ◁ d) ⊗≫ X ◁ ε_ X Y ≫ a ▷ 𝟙_ A := by monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ A ◁ d ≫ η_ X Y ▷ X) ⊗≫ X ◁ ε_ X Y ≫ a ▷ 𝟙_ A := by rw [← whisker_exchange]
    _ = 𝟙_ A ◁ d ≫ (η_ X Y ▷ X ⊗≫ X ◁ ε_ X Y) ≫ a ▷ 𝟙_ A := by monoidal
    _ = 𝟙_ A ◁ d ≫ ⊗𝟙.hom ≫ a ▷ 𝟙_ A := by rw [evaluation_coevaluation'']
    _ = (λ_ P).hom ≫ (d ≫ a) ≫ (ρ_ P).inv := by monoidal

/-- Second zigzag composite of a pairing obtained from an exact pairing of `X` and `Y` by
composing the coevaluation with `a ⊗ b` and the evaluation with `c ⊗ d`, when `a ≫ d`
is absorbed by the evaluation. -/
theorem exactPairing_zigzag_snd {X Y P Q : A} [ExactPairing X Y] (a : X ⟶ P) (b : Y ⟶ Q) (c : Q ⟶ Y)
    (d : P ⟶ X) (h : Q ◁ a ≫ c ▷ P ≫ Y ◁ d ≫ ε_ X Y = c ▷ X ≫ ε_ X Y) :
    Q ◁ (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ≫ (α_ Q P Q).inv ≫ (c ▷ P ≫ Y ◁ d ≫ ε_ X Y) ▷ Q =
      (ρ_ Q).hom ≫ (c ≫ b) ≫ (λ_ Q).inv := by
  calc Q ◁ (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ≫ (α_ Q P Q).inv ≫ (c ▷ P ≫ Y ◁ d ≫ ε_ X Y) ▷ Q
      = Q ◁ η_ X Y ⊗≫ (Q ◁ a) ▷ Y ⊗≫ ((Q ⊗ P) ◁ b ≫ (c ▷ P ≫ Y ◁ d ≫ ε_ X Y) ▷ Q) := by monoidal
    _ = Q ◁ η_ X Y ⊗≫ (Q ◁ a) ▷ Y ⊗≫ ((c ▷ P ≫ Y ◁ d ≫ ε_ X Y) ▷ Y ≫ 𝟙_ A ◁ b) := by
      rw [whisker_exchange]
    _ = Q ◁ η_ X Y ⊗≫ (Q ◁ a ≫ c ▷ P ≫ Y ◁ d ≫ ε_ X Y) ▷ Y ≫ 𝟙_ A ◁ b := by monoidal
    _ = Q ◁ η_ X Y ⊗≫ (c ▷ X ≫ ε_ X Y) ▷ Y ≫ 𝟙_ A ◁ b := by rw [h]
    _ = 𝟙 _ ⊗≫ (Q ◁ η_ X Y ≫ c ▷ (X ⊗ Y)) ⊗≫ ε_ X Y ▷ Y ≫ 𝟙_ A ◁ b := by monoidal
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ A ≫ Y ◁ η_ X Y) ⊗≫ ε_ X Y ▷ Y ≫ 𝟙_ A ◁ b := by rw [whisker_exchange]
    _ = c ▷ 𝟙_ A ≫ (Y ◁ η_ X Y ⊗≫ ε_ X Y ▷ Y) ≫ 𝟙_ A ◁ b := by monoidal
    _ = c ▷ 𝟙_ A ≫ ⊗𝟙.hom ≫ 𝟙_ A ◁ b := by rw [coevaluation_evaluation'']
    _ = (ρ_ Q).hom ≫ (c ≫ b) ≫ (λ_ Q).inv := by monoidal

/-- A pairing obtained from two exact pairings by composing the coevaluation of the first
with `a ⊗ b` and the evaluation of the second with `c ⊗ d` has vanishing first zigzag
composite when `b ≫ c = 0`. -/
theorem exactPairing_zigzag_fst_eq_zero [Preadditive A] [MonoidalPreadditive A] {X Y X' Y' P Q : A}
    [ExactPairing X Y] [ExactPairing X' Y'] (a : X ⟶ P) (b : Y ⟶ Q) (c : Q ⟶ Y') (d : P ⟶ X')
    (h : b ≫ c = 0) :
    (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') = 0 := by
  calc (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ▷ P ≫ (α_ P Q P).hom ≫ P ◁ (c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y')
      = η_ X Y ▷ P ⊗≫ a ▷ (Y ⊗ P) ≫ P ◁ ((b ≫ c) ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') := by monoidal
    _ = 0 := by simp [h, monoidalComp]

/-- A pairing obtained from two exact pairings by composing the coevaluation of the first
with `a ⊗ b` and the evaluation of the second with `c ⊗ d` has vanishing second zigzag
composite when `a ≫ d = 0`. -/
theorem exactPairing_zigzag_snd_eq_zero [Preadditive A] [MonoidalPreadditive A] {X Y X' Y' P Q : A}
    [ExactPairing X Y] [ExactPairing X' Y'] (a : X ⟶ P) (b : Y ⟶ Q) (c : Q ⟶ Y') (d : P ⟶ X')
    (h : a ≫ d = 0) :
    Q ◁ (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ≫ (α_ Q P Q).inv ≫ (c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') ▷ Q = 0 := by
  have h0 : Q ◁ a ≫ c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y' = 0 := by
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
    simp
  calc Q ◁ (η_ X Y ≫ a ▷ Y ≫ P ◁ b) ≫ (α_ Q P Q).inv ≫ (c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') ▷ Q
      = Q ◁ η_ X Y ⊗≫ (Q ◁ a) ▷ Y ⊗≫ ((Q ⊗ P) ◁ b ≫ (c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') ▷ Q) := by
        monoidal
    _ = Q ◁ η_ X Y ⊗≫ (Q ◁ a) ▷ Y ⊗≫ ((c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') ▷ Y ≫ 𝟙_ A ◁ b) := by
        rw [whisker_exchange]
    _ = Q ◁ η_ X Y ⊗≫ (Q ◁ a ≫ c ▷ P ≫ Y' ◁ d ≫ ε_ X' Y') ▷ Y ≫ 𝟙_ A ◁ b := by monoidal
    _ = 0 := by simp [h0, monoidalComp]

/-- The biproduct of finitely many exact pairings is an exact pairing of the biproducts. -/
theorem nonempty_exactPairing_biproduct [Preadditive A] [MonoidalPreadditive A] {J : Type}
    [Fintype J] (Z W : J → A) [HasBiproduct Z] [HasBiproduct W]
    [∀ j, ExactPairing (Z j) (W j)] : Nonempty (ExactPairing (⨁ Z) (⨁ W)) := by
  classical
  refine ⟨{ coevaluation' := ∑ j, η_ (Z j) (W j) ≫ biproduct.ι Z j ▷ W j ≫ (⨁ Z) ◁ biproduct.ι W j
            evaluation' := ∑ j, biproduct.π W j ▷ (⨁ Z) ≫ W j ◁ biproduct.π Z j ≫ ε_ (Z j) (W j)
            coevaluation_evaluation' := ?_
            evaluation_coevaluation' := ?_ }⟩
  · have hterm : ∀ j l, (⨁ W) ◁ (η_ (Z j) (W j) ≫ biproduct.ι Z j ▷ W j ≫ (⨁ Z) ◁ biproduct.ι W j) ≫
        (α_ (⨁ W) (⨁ Z) (⨁ W)).inv ≫
          (biproduct.π W l ▷ (⨁ Z) ≫ W l ◁ biproduct.π Z l ≫ ε_ (Z l) (W l)) ▷ (⨁ W) =
        if j = l then (ρ_ (⨁ W)).hom ≫ (biproduct.π W j ≫ biproduct.ι W j) ≫ (λ_ (⨁ W)).inv
        else 0 := by
      intro j l
      by_cases hjl : j = l
      · subst hjl
        rw [if_pos rfl]
        refine exactPairing_zigzag_snd _ _ _ _ ?_
        rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
          biproduct.ι_π_self, MonoidalCategory.whiskerLeft_id, Category.id_comp]
      · rw [if_neg hjl]
        exact exactPairing_zigzag_snd_eq_zero _ _ _ _ (biproduct.ι_π_ne _ hjl)
    simp only [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
      hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  · have hterm : ∀ j l, (η_ (Z j) (W j) ≫ biproduct.ι Z j ▷ W j ≫ (⨁ Z) ◁ biproduct.ι W j) ▷ (⨁ Z) ≫
        (α_ (⨁ Z) (⨁ W) (⨁ Z)).hom ≫
          (⨁ Z) ◁ (biproduct.π W l ▷ (⨁ Z) ≫ W l ◁ biproduct.π Z l ≫ ε_ (Z l) (W l)) =
        if j = l then (λ_ (⨁ Z)).hom ≫ (biproduct.π Z j ≫ biproduct.ι Z j) ≫ (ρ_ (⨁ Z)).inv
        else 0 := by
      intro j l
      by_cases hjl : j = l
      · subst hjl
        rw [if_pos rfl]
        refine exactPairing_zigzag_fst _ _ _ _ ?_
        rw [biproduct.ι_π_self, id_whiskerRight, Category.id_comp]
      · rw [if_neg hjl]
        exact exactPairing_zigzag_fst_eq_zero _ _ _ _ (biproduct.ι_π_ne _ hjl)
    simp only [whiskerLeft_sum, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum,
      hterm, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, biproduct.total, Category.id_comp]

end Pairing

/-! ### Compact projective objects are retracts of finite sums of generators -/

section Duals

variable (k : Type u) [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A]

omit [MonoidalCategory A] [MonoidalPreadditive A] in
/-- An object whose linear Hom functor preserves small colimits, in a cocomplete linear
category generated under small colimits by a family `G`, is a retract of a finite biproduct
of members of `G`. -/
theorem exists_retract_biproduct_of_colimitsClosure_eq_top [HasColimitsOfSize.{u, u} A]
    {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (x : A) (hx : PreservesColimitsOfSize.{u, u} ((linearCoyoneda k A).obj (op x))) :
    ∃ (n : ℕ) (a : Fin n → ι) (s : ∀ j, x ⟶ G (a j)) (p : ∀ j, G (a j) ⟶ x),
      ∑ j, s j ≫ p j = 𝟙 x := by
  -- the endomorphisms of `x` that factor through a member of the family span everything
  let T : Submodule k (x ⟶ x) :=
    Submodule.span k {φ | ∃ (i : ι) (g : x ⟶ G i) (h : G i ⟶ x), g ≫ h = φ}
  have hsep : (ObjectProperty.ofObj G).IsSeparating :=
    (isStrongGenerator_of_colimitsClosure_eq_top _ hgen).1
  let S : Type u := Σ i, (G i ⟶ x)
  let f : S → A := fun t => G t.1
  let π : ∐ f ⟶ x := Sigma.desc (fun t => t.2)
  have hπ : Epi π := by
    refine ⟨fun {Y} u v huv => hsep u v ?_⟩
    rintro _ ⟨i⟩ h
    have := Sigma.ι f ⟨i, h⟩ ≫= huv
    simpa [π, f] using this
  have hproj : Projective x := projective_of_preservesColimits_linearCoyoneda k x hx
  let σ : x ⟶ ∐ f := Projective.factorThru (𝟙 x) π
  have hσ : σ ≫ π = 𝟙 x := Projective.factorThru_comp (𝟙 x) π
  have hc := isColimitOfPreserves ((linearCoyoneda k A).obj (op x))
    (colimit.isColimit (Discrete.functor f))
  have htop := iSup_range_ι_eq_top _ hc
  have key : ∀ φ : x ⟶ ∐ f, φ ≫ π ∈ T := by
    intro φ
    have hφ := htop.ge (Submodule.mem_top (x := φ))
    refine Submodule.iSup_induction _ (motive := fun φ => φ ≫ π ∈ T) hφ ?_ ?_ ?_
    · rintro ⟨t⟩ _ ⟨g, rfl⟩
      have h1 : Sigma.ι f t ≫ π = t.2 := Sigma.ι_desc _ _
      have h2 : ∀ g' : x ⟶ G t.1, g' ≫ t.2 = (g' ≫ Sigma.ι f t) ≫ π := fun g' => by
        rw [Category.assoc, h1]
      exact Submodule.subset_span ⟨t.1, g, t.2, h2 g⟩
    · simp
    · intro a b ha hb
      rw [Preadditive.add_comp]
      exact T.add_mem ha hb
  have hid : 𝟙 x ∈ T := hσ ▸ key σ
  obtain ⟨n, c, e, he⟩ := (Submodule.mem_span_set').1 hid
  choose a g h hgh using fun j => (e j).2
  refine ⟨n, a, fun j => c j • g j, h, ?_⟩
  rw [← he]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Linear.smul_comp, hgh]

/-! ### Duals -/

omit [Preadditive A] [MonoidalCategory A] in
/-- In a category with small colimits every idempotent splits. -/
theorem isIdempotentComplete_of_hasColimits [HasColimitsOfSize.{u, u} A] :
    IsIdempotentComplete A := by
  have : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize A
  rw [← Idempotents.isIdempotentComplete_iff_opposite,
    Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent]
  intro X p _
  infer_instance

/-- If `x` is cut out of objects with right duals by finitely many maps `s j : x ⟶ Z j`,
`p j : Z j ⟶ x` with `∑ j, s j ≫ p j = 𝟙 x`, and idempotents split, then `x` has a right dual. -/
theorem nonempty_hasRightDual_of_sum_comp_eq_id [HasColimitsOfSize.{u, u} A] {n : ℕ}
    {x : A} (Z : Fin n → A) (hZ : ∀ j, Nonempty (HasRightDual (Z j)))
    (s : ∀ j, x ⟶ Z j) (p : ∀ j, Z j ⟶ x) (h : ∑ j, s j ≫ p j = 𝟙 x) :
    Nonempty (HasRightDual x) := by
  have : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize A
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteCoproducts
  have hsplit : IsIdempotentComplete A := isIdempotentComplete_of_hasColimits
  let D : ∀ j, HasRightDual (Z j) := fun j => (hZ j).some
  obtain ⟨ex⟩ := nonempty_exactPairing_biproduct Z (fun j => (Z j)ᘁ)
  let _ : HasRightDual (⨁ Z) := ⟨⨁ fun j => (Z j)ᘁ⟩
  have hir : biproduct.lift s ≫ biproduct.desc p = 𝟙 x := by rw [biproduct.lift_desc, h]
  have he : ((biproduct.desc p ≫ biproduct.lift s)ᘁ) ≫ ((biproduct.desc p ≫ biproduct.lift s)ᘁ) =
      (biproduct.desc p ≫ biproduct.lift s)ᘁ := by
    rw [← comp_rightAdjointMate, Category.assoc, reassoc_of% hir]
  obtain ⟨y, i', r', h1, h2⟩ := hsplit.idempotents_split _ _ he
  obtain ⟨ex'⟩ := ExactPairing.nonempty_of_retract (biproduct.lift s) (biproduct.desc p) i' r'
    hir h1 (by rw [h2]; exact rightAdjointMate_comp_evaluation _)
  exact ⟨⟨y⟩⟩

/-- If `x` is cut out of objects with left duals by finitely many maps `s j : x ⟶ Z j`,
`p j : Z j ⟶ x` with `∑ j, s j ≫ p j = 𝟙 x`, and idempotents split, then `x` has a left dual. -/
theorem nonempty_hasLeftDual_of_sum_comp_eq_id [HasColimitsOfSize.{u, u} A] {n : ℕ}
    {x : A} (Z : Fin n → A) (hZ : ∀ j, Nonempty (HasLeftDual (Z j)))
    (s : ∀ j, x ⟶ Z j) (p : ∀ j, Z j ⟶ x) (h : ∑ j, s j ≫ p j = 𝟙 x) :
    Nonempty (HasLeftDual x) := by
  have : HasFiniteColimits A := hasFiniteColimits_of_hasColimitsOfSize A
  have : HasFiniteBiproducts A := HasFiniteBiproducts.of_hasFiniteCoproducts
  have hsplit : IsIdempotentComplete A := isIdempotentComplete_of_hasColimits
  let D : ∀ j, HasLeftDual (Z j) := fun j => (hZ j).some
  obtain ⟨ex⟩ := nonempty_exactPairing_biproduct (fun j => ᘁ(Z j)) Z
  let _ : HasLeftDual (⨁ Z) := ⟨⨁ fun j => ᘁ(Z j)⟩
  have hir : biproduct.lift s ≫ biproduct.desc p = 𝟙 x := by rw [biproduct.lift_desc, h]
  have he : (ᘁ(biproduct.desc p ≫ biproduct.lift s)) ≫ (ᘁ(biproduct.desc p ≫ biproduct.lift s)) =
      ᘁ(biproduct.desc p ≫ biproduct.lift s) := by
    rw [← comp_leftAdjointMate, Category.assoc, reassoc_of% hir]
  obtain ⟨y, i', r', h1, h2⟩ := hsplit.idempotents_split _ _ he
  obtain ⟨ex'⟩ := ExactPairing.nonempty_of_retract i' r' (biproduct.lift s) (biproduct.desc p)
    h1 hir (by rw [h2]; exact (leftAdjointMate_comp_evaluation _).symm)
  exact ⟨⟨y⟩⟩

/-- Brochier–Jordan–Snyder, Definition-Proposition 1.3, (2) ⟹ (1), right duals: in a
cocomplete linear monoidal category generated under small colimits by a family of objects
with right duals, every compact projective object has a right dual. -/
theorem nonempty_hasRightDual_of_colimitsClosure_eq_top [HasColimitsOfSize.{u, u} A]
    {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hdual : ∀ i, Nonempty (HasRightDual (G i)))
    (x : A) (hx : PrTensor.IsCompactProjective k x) : Nonempty (HasRightDual x) := by
  obtain ⟨n, a, s, p, h⟩ := exists_retract_biproduct_of_colimitsClosure_eq_top k G hgen x hx
  exact nonempty_hasRightDual_of_sum_comp_eq_id (fun j => G (a j)) (fun j => hdual (a j)) s p h

/-- Brochier–Jordan–Snyder, Definition-Proposition 1.3, (2) ⟹ (1), left duals: in a
cocomplete linear monoidal category generated under small colimits by a family of objects
with left duals, every compact projective object has a left dual. -/
theorem nonempty_hasLeftDual_of_colimitsClosure_eq_top [HasColimitsOfSize.{u, u} A]
    {ι : Type u} (G : ι → A)
    (hgen : (ObjectProperty.ofObj G).colimitsClosure (fun J : Cat.{u, u} => (J : Type u)) = ⊤)
    (hdual : ∀ i, Nonempty (HasLeftDual (G i)))
    (x : A) (hx : PrTensor.IsCompactProjective k x) : Nonempty (HasLeftDual x) := by
  obtain ⟨n, a, s, p, h⟩ := exists_retract_biproduct_of_colimitsClosure_eq_top k G hgen x hx
  exact nonempty_hasLeftDual_of_sum_comp_eq_id (fun j => G (a j)) (fun j => hdual (a j)) s p h

end Duals

end PrTensorLemmas
