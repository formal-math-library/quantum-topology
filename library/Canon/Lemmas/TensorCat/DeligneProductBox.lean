/-
The functor from the product of two linear categories to their constructed Deligne product.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.Embedding
import Canon.Lemmas.TensorCat.MatCompletion
import Canon.TensorCat.Deligne
import Canon.TensorCat.DeligneProduct
import Canon.TensorCat.ProdBraided

/-!
# The universal functor of the constructed Deligne product

For `k`-linear categories `K` and `L` the constructed product `TensorCat.DeligneProduct k K L`
is the category of finite families of pairs `(X, Y)` with matrices of tensors of morphisms.

* `TensorCat.DeligneProduct.box k K L`: the functor `K × L ⥤ DeligneProduct k K L` that sends a
  pair to the one-member family of this pair.
* `TensorCat.DeligneProduct.isDeligneProduct_box`: it exhibits its target as the Deligne product
  of `K` and `L`.
* `TensorCat.DeligneProduct.boxMonoidal`: for monoidal `K` and `L` it is a monoidal functor, with
  tensorator the matrix whose only entry is an identity.
* `TensorCat.DeligneProduct.isProdBraided_box`: for braided `K` and `L` it is braided for the
  product braiding.
-/

namespace TensorCat

namespace DeligneProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂

section Box

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]

/-- The functor from the product category `K × L` to the constructed Deligne product: a pair
`(X, Y)` goes to the one-member family of `(X, Y)`, and a pair of morphisms `(f, g)` to the
one-by-one matrix of the tensor `f ⊗ g`. -/
abbrev box : K × L ⥤ DeligneProduct k K L where
  obj Z := ⟨PUnit, fun _ => Z⟩
  map {Z Z'} f := fun _ _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2
  map_id Z := (Mat_.embedding (LinearProduct k K L)).map_id Z
  map_comp {Z₁ Z₂ Z₃} f g :=
    (Mat_.embedding (LinearProduct k K L)).map_comp
      (LinearProduct.homMk (p := Z₁) (q := Z₂) f.1 f.2)
      (LinearProduct.homMk (p := Z₂) (q := Z₃) g.1 g.2)

variable {k K L}

/-- The image of a pair of morphisms is the matrix with the single entry `f ⊗ g`, along the
identity of the index. -/
theorem box_map_eq_mono {Z Z' : K × L} (f : Z ⟶ Z') :
    (box k K L).map f = Mat_.mono (M := (box k K L).obj Z) (N := (box k K L).obj Z') id
      fun _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2 := by
  ext ⟨⟩ ⟨⟩
  exact (Mat_.mono_apply_self (M := (box k K L).obj Z) (N := (box k K L).obj Z') id
    (fun _ => LinearProduct.homMk (p := Z) (q := Z') f.1 f.2) PUnit.unit).symm

attribute [local instance] matCompletionLinear

variable (k K L) in
/-- The constructed product has the universal property of `TensorCat.IsDeligneProduct`: the
functor `box` induces isomorphisms on the tensor products of morphism spaces, the target has
finite direct sums, and every object of the target is a finite direct sum of pairs. -/
theorem isDeligneProduct_box : IsDeligneProduct k (box k K L) where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' :=
    ⟨embeddingHomLinearEquiv k (LinearProduct k K L) (X, Y) (X', Y'), fun _ _ => rfl⟩
  exists_biproduct M := by
    obtain ⟨n, a, b, hb, hM⟩ := exists_bicone_embedding M
    exact ⟨n, fun i => (a i).1, fun i => (a i).2, b, hb, hM⟩

end Box

section Monoidal

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L]

/-- The tensor product of the one-member families of two pairs is the one-member family of
their factorwise tensor product: the isomorphism whose only entry is the identity. -/
noncomputable def boxTensorIso (Z Z' : K × L) :
    (box k K L).obj Z ⊗ (box k K L).obj Z' ≅ (box k K L).obj (Z ⊗ Z') :=
  Mat_.monoIso (M := (box k K L).obj Z ⊗ (box k K L).obj Z') (N := (box k K L).obj (Z ⊗ Z'))
    (fun _ => PUnit.unit) (fun _ => (PUnit.unit, PUnit.unit))
    (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z'))
    (fun _ => 𝟙 (LinearProduct.tensorObj (k := k) Z Z'))
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)
    (fun _ => ⟨rfl, (Category.comp_id _).trans (Category.comp_id _)⟩)

/-- The functor `box` is monoidal for the factorwise tensor product of `K × L`, with the
isomorphisms `boxTensorIso` and the identity of the unit. -/
noncomputable def boxCoreMonoidal : (box k K L).CoreMonoidal where
  εIso := Iso.refl _
  μIso := boxTensorIso k K L
  μIso_hom_natural_left {Z₁ Z₂} f Z' := by
    rw [box_map_eq_mono, box_map_eq_mono, Mat_.whiskerRight_def, Mat_.id_eq_mono,
      Mat_.tensorHom_mono]
    change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
    rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    refine ((Category.comp_id _).trans (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ (LinearProduct.homMk (p := LinearProduct.tensorObj (k := k) Z₁ Z')
      (q := LinearProduct.tensorObj (k := k) Z₂ Z'))
      (MonoidalCategory.tensorHom_id f.1 Z'.1) (MonoidalCategory.tensorHom_id f.2 Z'.2)
  μIso_hom_natural_right {Z₁ Z₂} Z' f := by
    rw [box_map_eq_mono, box_map_eq_mono, Mat_.whiskerLeft_def, Mat_.id_eq_mono,
      Mat_.tensorHom_mono]
    change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
    rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    refine ((Category.comp_id _).trans (Category.comp_id _)).trans
      (Eq.trans ?_ (Category.id_comp _).symm)
    exact congrArg₂ (LinearProduct.homMk (p := LinearProduct.tensorObj (k := k) Z' Z₁)
      (q := LinearProduct.tensorObj (k := k) Z' Z₂))
      (MonoidalCategory.id_tensorHom Z'.1 f.1) (MonoidalCategory.id_tensorHom Z'.2 f.2)
  associativity Z₁ Z₂ Z₃ := by
    rw [box_map_eq_mono, Mat_.whiskerRight_def, Mat_.whiskerLeft_def, Mat_.id_eq_mono,
      Mat_.id_eq_mono, Mat_.associator_hom_def]
    change Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫ Mat_.mono _ _ =
      Mat_.mono _ _ ≫ Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono,
      Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp,
      Category.id_comp, Category.comp_id, Category.comp_id, Category.comp_id]
    rfl
  left_unitality Z := by
    rw [box_map_eq_mono, Mat_.whiskerRight_def, Mat_.leftUnitor_hom_def, Iso.refl_hom,
      Mat_.id_eq_mono, Mat_.id_eq_mono]
    change Mat_.mono _ _ = Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫
      Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  right_unitality Z := by
    rw [box_map_eq_mono, Mat_.whiskerLeft_def, Mat_.rightUnitor_hom_def, Iso.refl_hom,
      Mat_.id_eq_mono, Mat_.id_eq_mono]
    change Mat_.mono _ _ = Mat_.tensorHom (Mat_.mono _ _) (Mat_.mono _ _) ≫ Mat_.mono _ _ ≫
      Mat_.mono _ _
    rw [Mat_.tensorHom_mono, Mat_.mono_comp_mono, Mat_.mono_comp_mono]
    refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
    erw [MonoidalCategory.id_tensorHom_id, Category.id_comp, Category.id_comp, Category.comp_id]
    rfl

/-- The monoidal structure of the functor `box`. -/
noncomputable instance boxMonoidal : (box k K L).Monoidal :=
  (boxCoreMonoidal k K L).toMonoidal

end Monoidal

section Braided

variable (k : Type w) [Field k]
  (K : Type u₁) [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K] [BraidedCategory K]
  (L : Type u₂) [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalCategory L] [MonoidalPreadditive L] [MonoidalLinear k L] [BraidedCategory L]

/-- With its monoidal structure the functor `box` is braided for the product braiding of
`K × L`: the image of the pair `(c_{X, X'}, c_{Y, Y'})` is the braiding of the images of
`(X, Y)` and `(X', Y')`. -/
theorem isProdBraided_box : IsProdBraided (box k K L) := by
  intro X X' Y Y'
  change (boxTensorIso k K L (X, Y) (X', Y')).hom ≫ _ =
    _ ≫ (boxTensorIso k K L (X', Y') (X, Y)).hom
  rw [box_map_eq_mono, Mat_.braiding_def, Mat_.braiding_hom_def]
  change Mat_.mono _ _ ≫ Mat_.mono _ _ = Mat_.mono _ _ ≫ Mat_.mono _ _
  rw [Mat_.mono_comp_mono, Mat_.mono_comp_mono]
  refine Mat_.mono_congr fun p => ⟨rfl, ?_⟩
  erw [Category.id_comp, Category.comp_id]

end Braided

end DeligneProduct

end TensorCat
