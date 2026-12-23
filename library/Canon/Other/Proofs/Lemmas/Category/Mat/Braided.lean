import Canon.Other.Proofs.Lemmas.Category.Mat.Diagonal
import Canon.Other.Proofs.Lemmas.Category.Mat.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Braided additive completions

The braiding of a braided preadditive category acts summand by summand on formal direct sums,
their tensor product is bilinear, and the embedding as formal sums of one summand is monoidal.
-/

noncomputable section

universe v u

namespace CategoryTheory.Mat_

open Limits MonoidalCategory

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A matrix along the identity bijection is diagonal. -/
theorem reindex_refl_eq_diagonal {ι : Type} [Fintype ι] {X Y : ι → C} (φ : ∀ i, X i ⟶ Y i) :
    reindex (M := (⟨ι, X⟩ : Mat_ C)) (N := ⟨ι, Y⟩) (Equiv.refl ι) φ = diagonal φ := by
  refine hom_ext _ _ fun i j => ?_
  by_cases h : i = j
  · subst h
    exact (reindex_self (M := (⟨ι, X⟩ : Mat_ C)) (N := ⟨ι, Y⟩) (Equiv.refl ι) φ i).trans
      (diagonal_self φ i).symm
  · exact (reindex_of_ne (Equiv.refl ι) φ h).trans (diagonal_of_ne φ h).symm

/-- A natural family of endomorphisms, put on the diagonal, is natural on formal direct sums. -/
theorem diagonal_naturality (θ : ∀ X : C, X ⟶ X)
    (hθ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f) {M N : Mat_ C} (f : M ⟶ N) :
    f ≫ diagonal (fun j => θ (N.X j)) = diagonal (fun i => θ (M.X i)) ≫ f :=
  hom_ext _ _ fun i j => (comp_diagonal (fun j => θ (N.X j)) f i j).trans
    ((hθ _).trans (diagonal_comp (fun i => θ (M.X i)) f i j).symm)

variable [MonoidalCategory C] [MonoidalPreadditive C]

attribute [local instance] monoidal

/-- The tensor product of formal direct sums is biadditive. -/
theorem monoidalPreadditive : MonoidalPreadditive (Mat_ C) where
  whiskerLeft_zero := hom_ext _ _ fun _ _ => MonoidalPreadditive.tensor_zero _
  zero_whiskerRight := hom_ext _ _ fun _ _ => MonoidalPreadditive.zero_tensor _
  whiskerLeft_add _ _ := hom_ext _ _ fun _ _ => MonoidalPreadditive.tensor_add ..
  add_whiskerRight _ _ := hom_ext _ _ fun _ _ => MonoidalPreadditive.add_tensor ..

section Linear

variable {R : Type*} [Semiring R] [Linear R C] [MonoidalLinear R C]

attribute [local instance] monoidalPreadditive linear

/-- The tensor product of formal direct sums is bilinear. -/
theorem monoidalLinear : MonoidalLinear R (Mat_ C) where
  whiskerLeft_smul X Y Z r f := hom_ext _ _ fun i j => by
    show (𝟙 X : X ⟶ X) i.1 j.1 ⊗ₘ (r • f i.2 j.2) = r • ((𝟙 X : X ⟶ X) i.1 j.1 ⊗ₘ f i.2 j.2)
    simp [MonoidalCategory.tensorHom_def]
  smul_whiskerRight r Y Z f X := hom_ext _ _ fun i j => by
    show (r • f i.1 j.1) ⊗ₘ (𝟙 X : X ⟶ X) i.2 j.2 = r • (f i.1 j.1 ⊗ₘ (𝟙 X : X ⟶ X) i.2 j.2)
    simp [MonoidalCategory.tensorHom_def]

end Linear

omit [MonoidalCategory C] [MonoidalPreadditive C] in
/-- The embedding sends a morphism to the one-entry matrix. -/
theorem embedding_map_eq_reindex {X Y : C} (f : X ⟶ Y) :
    (embedding C).map f = reindex (M := (embedding C).obj X) (N := (embedding C).obj Y)
      (Equiv.refl PUnit) fun _ => f :=
  hom_ext _ _ fun _ _ =>
    (reindex_self (M := (embedding C).obj X) (N := (embedding C).obj Y) (Equiv.refl PUnit)
      (fun _ => f) PUnit.unit).symm

/-- The comparison of a tensor product of two one-summand sums with the one summand. -/
def embeddingTensorIso_o (X Y : C) :
    tensor ((embedding C).obj X) ((embedding C).obj Y) ≅ (embedding C).obj (X ⊗ Y) :=
  reindexIso (M := tensor ((embedding C).obj X) ((embedding C).obj Y))
    (N := (embedding C).obj (X ⊗ Y)) (Equiv.prodPUnit PUnit) fun _ => Iso.refl (X ⊗ Y)

/-- The comparison of tensor products commutes with the embedding. -/
theorem embeddingTensorIso_natural {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    kronecker ((embedding C).map f) ((embedding C).map g) ≫ (embeddingTensorIso_o X' Y').hom =
      (embeddingTensorIso_o X Y).hom ≫ (embedding C).map (f ⊗ₘ g) := by
  rw [embedding_map_eq_reindex, embedding_map_eq_reindex, embedding_map_eq_reindex,
]
  erw [kronecker_reindex]
  dsimp only [embeddingTensorIso_o, reindexIso]
  erw [reindex_trans, reindex_trans]
  exact reindex_congr (fun _ => rfl) fun _ => by
    exact (by simp : ((f ⊗ₘ g) ≫ 𝟙 (X' ⊗ Y')) ≫ 𝟙 _ = 𝟙 (X ⊗ Y) ≫ (f ⊗ₘ g))

/-- The one-summand embedding is monoidal; use it as a local instance. -/
@[instance_reducible]
def embeddingMonoidal_o : (embedding C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := embeddingTensorIso_o
      μIso_hom_natural_left := fun {X Y} f X' => by
        refine Eq.trans ?_ (((embeddingTensorIso_natural f (𝟙 X')).trans
          (congrArg (fun h => _ ≫ (embedding C).map h) (tensorHom_id f X'))))
        exact congrArg (fun h => kronecker _ h ≫ _) ((embedding C).map_id X').symm
      μIso_hom_natural_right := fun {X Y} X' f => by
        refine Eq.trans ?_ (((embeddingTensorIso_natural (𝟙 X') f).trans
          (congrArg (fun h => _ ≫ (embedding C).map h) (id_tensorHom X' f))))
        exact congrArg (fun h => kronecker h _ ≫ _) ((embedding C).map_id X').symm
      associativity := fun X Y Z => by
        change kronecker (embeddingTensorIso_o X Y).hom (𝟙 _) ≫ (embeddingTensorIso_o (X ⊗ Y) Z).hom ≫
            (embedding C).map (α_ X Y Z).hom = (associatorIso _ _ _).hom ≫
              kronecker (𝟙 _) (embeddingTensorIso_o Y Z).hom ≫ (embeddingTensorIso_o X (Y ⊗ Z)).hom
        rw [embedding_map_eq_reindex]
        dsimp only [embeddingTensorIso_o, associatorIso, reindexIso]
        erw [kronecker_reindex_id, kronecker_id_reindex]
        erw [reindex_trans, reindex_trans, reindex_trans, reindex_trans]
        exact reindex_congr (fun _ => rfl) fun _ => by
          exact (by simp : ((𝟙 (X ⊗ Y) ⊗ₘ 𝟙 Z) ≫ 𝟙 _ ≫ (α_ X Y Z).hom) ≫ 𝟙 _ =
            (α_ X Y Z).hom ≫ (𝟙 X ⊗ₘ 𝟙 (Y ⊗ Z)) ≫ 𝟙 _)
      left_unitality := fun X => by
        change (leftUnitorIso _).hom = kronecker (𝟙 _) (𝟙 _) ≫ (embeddingTensorIso_o _ X).hom ≫
          (embedding C).map (λ_ X).hom
        rw [kronecker_id, Category.id_comp, embedding_map_eq_reindex]
        dsimp only [embeddingTensorIso_o, leftUnitorIso, reindexIso]
        erw [reindex_trans]
        exact reindex_congr (fun _ => rfl) fun _ => by
          simp
          exact Category.comp_id _ |>.trans (Category.id_comp _).symm
      right_unitality := fun X => by
        change (rightUnitorIso _).hom = kronecker (𝟙 _) (𝟙 _) ≫ (embeddingTensorIso_o X _).hom ≫
          (embedding C).map (ρ_ X).hom
        rw [kronecker_id, Category.id_comp, embedding_map_eq_reindex]
        dsimp only [embeddingTensorIso_o, rightUnitorIso, reindexIso]
        erw [reindex_trans]
        exact reindex_congr (fun _ => rfl) fun _ => by
          simp
          exact Category.comp_id _ |>.trans (Category.id_comp _).symm }


variable [BraidedCategory C]

/-- The braiding of formal direct sums: exchange of the index pairs and of the summands. -/
def braidingIso (M N : Mat_ C) : tensor M N ≅ tensor N M :=
  reindexIso (M := tensor M N) (N := tensor N M) (Equiv.prodComm M.ι N.ι)
    fun p => β_ (M.X p.1) (N.X p.2)

omit [MonoidalPreadditive C] in
/-- The exchange commutes with Kronecker products. -/
theorem braidingIso_naturality {M M' N N' : Mat_ C} (f : M ⟶ M') (g : N ⟶ N') :
    kronecker f g ≫ (braidingIso M' N').hom = (braidingIso M N).hom ≫ kronecker g f := by
  refine hom_ext _ _ fun p q => ?_
  obtain ⟨r, rfl⟩ := (Equiv.prodComm M'.ι N'.ι).surjective q
  refine (comp_reindex_apply (M := tensor M' N') (N := tensor N' M') (Equiv.prodComm M'.ι N'.ι) _
    (kronecker f g) p r).trans ?_
  refine Eq.trans ?_ (reindex_comp_apply (M := tensor M N) (N := tensor N M)
    (Equiv.prodComm M.ι N.ι) _ (kronecker g f) p (Equiv.prodComm M'.ι N'.ι r)).symm
  exact BraidedCategory.braiding_naturality _ _

/-- The first hexagon of formal direct sums. -/
theorem hexagon_forward' (X Y Z : Mat_ C) :
    (associatorIso X Y Z).hom ≫ (braidingIso X (tensor Y Z)).hom ≫ (associatorIso Y Z X).hom =
      kronecker (braidingIso X Y).hom (𝟙 Z) ≫ (associatorIso Y X Z).hom ≫
        kronecker (𝟙 Y) (braidingIso X Z).hom := by
  dsimp only [associatorIso, braidingIso, reindexIso]
  rw [kronecker_reindex_id, kronecker_id_reindex]
  erw [reindex_trans, reindex_trans, reindex_trans, reindex_trans]
  refine reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans ?_
  exact (by simp : (α_ (X.X p.1.1) (Y.X p.1.2) (Z.X p.2)).hom ≫ (β_ _ _).hom ≫ (α_ _ _ _).hom =
    ((β_ _ _).hom ⊗ₘ 𝟙 _) ≫ (α_ _ _ _).hom ≫ (𝟙 _ ⊗ₘ (β_ _ _).hom))

/-- The second hexagon of formal direct sums. -/
theorem hexagon_reverse' (X Y Z : Mat_ C) :
    (associatorIso X Y Z).inv ≫ (braidingIso (tensor X Y) Z).hom ≫ (associatorIso Z X Y).inv =
      kronecker (𝟙 X) (braidingIso Y Z).hom ≫ (associatorIso X Z Y).inv ≫
        kronecker (braidingIso X Z).hom (𝟙 Y) := by
  dsimp only [associatorIso, braidingIso, reindexIso]
  rw [kronecker_reindex_id, kronecker_id_reindex]
  erw [reindex_trans, reindex_trans, reindex_trans, reindex_trans]
  refine reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans ?_
  obtain ⟨x, y, z⟩ := p
  dsimp [Equiv.prodAssoc, Equiv.prodComm, Equiv.prodCongr]
  simp
  exact Category.id_comp _

/-- The braiding of the additive completion of a braided category; use it as a local instance. -/
@[instance_reducible]
def braided : BraidedCategory (Mat_ C) where
  braiding := braidingIso
  braiding_naturality_right X _ _ f := braidingIso_naturality (𝟙 X) f
  braiding_naturality_left f Z := braidingIso_naturality f (𝟙 Z)
  hexagon_forward := hexagon_forward'
  hexagon_reverse := hexagon_reverse'

/-- A twist on the summands that respects tensor products, put on the diagonal, respects tensor
products of formal direct sums. -/
theorem diagonal_balanced (θ : ∀ X : C, X ⟶ X)
    (hθ : ∀ X Y : C, θ (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫ (θ X ⊗ₘ θ Y)) (M N : Mat_ C) :
    (diagonal (fun p => θ ((tensor M N).X p)) : tensor M N ⟶ tensor M N) =
      (braidingIso M N).hom ≫ (braidingIso N M).hom ≫
        kronecker (diagonal fun i => θ (M.X i)) (diagonal fun j => θ (N.X j)) := by
  rw [← reindex_refl_eq_diagonal, ← reindex_refl_eq_diagonal, ← reindex_refl_eq_diagonal]
  dsimp only [braidingIso, reindexIso]
  erw [kronecker_reindex, reindex_trans, reindex_trans]
  exact reindex_congr (fun _ => rfl) fun p => (Category.comp_id _).trans (hθ _ _)

omit [MonoidalPreadditive C] in
/-- The embedding respects the braidings. -/
theorem embedding_braiding (X Y : C) :
    (embeddingTensorIso_o X Y).hom ≫ (embedding C).map (β_ X Y).hom =
      (braidingIso ((embedding C).obj X) ((embedding C).obj Y)).hom ≫
        (embeddingTensorIso_o Y X).hom := by
  rw [embedding_map_eq_reindex]
  dsimp only [embeddingTensorIso_o, braidingIso, reindexIso]
  erw [reindex_trans, reindex_trans]
  exact reindex_congr (fun _ => rfl) fun _ =>
    (by simp : (𝟙 (X ⊗ Y) ≫ (β_ X Y).hom) ≫ 𝟙 _ = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X))

end CategoryTheory.Mat_

end
