import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensors of morphisms and the completion under finite direct sums

This file is stated over Mathlib alone.  It has two parts.

* Composition of tensors of morphisms.  For `k`-linear categories `C` and `D`, composition
  in each of them extends to a bilinear composition on the tensor products
  `Hom(X, X') ⊗ₖ Hom(Y, Y')`, given by `TensorProduct.map₂`.  It is unital and associative,
  and a functor `T : C × D ⥤ E` that is linear on these tensor products respects it.

* The completion under finite direct sums.  Mathlib's `Mat_ A` is the completion of a
  preadditive category `A` under finite direct sums.  It is `k`-linear when `A` is
  (`TensorCat.matCompletionLinear`), and a fully faithful additive functor from `A` to a category with
  finite biproducts, each of whose objects is a finite direct sum of values of the functor,
  extends to an equivalence from `Mat_ A` (`TensorCat.matLift`).  Hence two such functors
  from `A` have linearly equivalent targets (`TensorCat.exists_equivalence_of_fullyFaithful`).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits TensorProduct

universe w v u₁ u₂ u₃ u₄

section TensorComp

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]

/-- The tensor of two identities is a left unit for the composition of tensors of
morphisms. -/
theorem map₂_comp_id_left {X X' : C} {Y Y' : D} (t : (X ⟶ X') ⊗[k] (Y ⟶ Y')) :
    TensorProduct.map₂ (Linear.comp X X X') (Linear.comp Y Y Y') (𝟙 X ⊗ₜ[k] 𝟙 Y) t = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp
  | add s t hs ht => rw [map_add, hs, ht]

/-- The tensor of two identities is a right unit for the composition of tensors of
morphisms. -/
theorem map₂_comp_id_right {X X' : C} {Y Y' : D} (t : (X ⟶ X') ⊗[k] (Y ⟶ Y')) :
    TensorProduct.map₂ (Linear.comp X X' X') (Linear.comp Y Y' Y') t (𝟙 X' ⊗ₜ[k] 𝟙 Y') = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f g => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]

/-- The composition of tensors of morphisms is associative. -/
theorem map₂_comp_assoc {X₀ X₁ X₂ X₃ : C} {Y₀ Y₁ Y₂ Y₃ : D}
    (s : (X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) (t : (X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂))
    (u : (X₂ ⟶ X₃) ⊗[k] (Y₂ ⟶ Y₃)) :
    TensorProduct.map₂ (Linear.comp X₀ X₂ X₃) (Linear.comp Y₀ Y₂ Y₃)
        (TensorProduct.map₂ (Linear.comp X₀ X₁ X₂) (Linear.comp Y₀ Y₁ Y₂) s t) u =
      TensorProduct.map₂ (Linear.comp X₀ X₁ X₃) (Linear.comp Y₀ Y₁ Y₃) s
        (TensorProduct.map₂ (Linear.comp X₁ X₂ X₃) (Linear.comp Y₁ Y₂ Y₃) t u) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' => simp only [map_add, LinearMap.add_apply, hs, hs']
  | tmul f g =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, LinearMap.add_apply, ht, ht']
    | tmul f' g' =>
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' hu hu' => simp only [map_add, hu, hu']
      | tmul f'' g'' => simp

/-- A functor of two variables that is linear on the tensor products of morphism spaces
sends the composition of tensors of morphisms to the composition of the target. -/
theorem map_map₂_comp_of_tmul {T : C × D ⥤ E} {X₀ X₁ X₂ : C} {Y₀ Y₁ Y₂ : D}
    (e₀₁ : ((X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) →ₗ[k] (T.obj (X₀, Y₀) ⟶ T.obj (X₁, Y₁)))
    (h₀₁ : ∀ (f : X₀ ⟶ X₁) (g : Y₀ ⟶ Y₁), e₀₁ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (e₁₂ : ((X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)) →ₗ[k] (T.obj (X₁, Y₁) ⟶ T.obj (X₂, Y₂)))
    (h₁₂ : ∀ (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂), e₁₂ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (e₀₂ : ((X₀ ⟶ X₂) ⊗[k] (Y₀ ⟶ Y₂)) →ₗ[k] (T.obj (X₀, Y₀) ⟶ T.obj (X₂, Y₂)))
    (h₀₂ : ∀ (f : X₀ ⟶ X₂) (g : Y₀ ⟶ Y₂), e₀₂ (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g))
    (s : (X₀ ⟶ X₁) ⊗[k] (Y₀ ⟶ Y₁)) (t : (X₁ ⟶ X₂) ⊗[k] (Y₁ ⟶ Y₂)) :
    e₀₂ (TensorProduct.map₂ (Linear.comp X₀ X₁ X₂) (Linear.comp Y₀ Y₁ Y₂) s t) =
      e₀₁ s ≫ e₁₂ t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s s' hs hs' =>
    simp only [map_add, LinearMap.add_apply, hs, hs', Preadditive.add_comp]
  | tmul f g =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t t' ht ht' => simp only [map_add, ht, ht', Preadditive.comp_add]
    | tmul f' g' =>
      rw [TensorProduct.map₂_apply_tmul, TensorProduct.map_tmul, h₀₁, h₁₂, h₀₂, ← T.map_comp]
      rfl

end TensorComp

section MatLinear

variable (k : Type w) [CommRing k] (A : Type u₁) [Category.{v} A] [Preadditive A] [Linear k A]

/-- The completion under finite direct sums of a `k`-linear category is `k`-linear: the
scalars act on each entry of a matrix of morphisms. -/
@[instance_reducible]
def matCompletionLinear : Linear k (Mat_ A) where
  homModule M N := inferInstanceAs (Module k (∀ (i : M.ι) (j : N.ι), M.X i ⟶ N.X j))
  smul_comp M N K r f g := by
    ext i j
    change ∑ l : N.ι, (r • f i l) ≫ g l j = r • ∑ l : N.ι, f i l ≫ g l j
    simp [Finset.smul_sum]
  comp_smul M N K f r g := by
    ext i j
    change ∑ l : N.ι, f i l ≫ (r • g l j) = r • ∑ l : N.ι, f i l ≫ g l j
    simp [Finset.smul_sum]

attribute [local instance] matCompletionLinear

/-- The morphisms between two objects of a linear category are the one-by-one matrices
between their images in the completion under finite direct sums. -/
def embeddingHomLinearEquiv (p q : A) :
    (p ⟶ q) ≃ₗ[k] ((Mat_.embedding A).obj p ⟶ (Mat_.embedding A).obj q) where
  toFun f := (Mat_.embedding A).map f
  invFun m := m PUnit.unit PUnit.unit
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv m := by
    ext ⟨⟩ ⟨⟩
    rfl

variable {A}

/-- Every object of the completion under finite direct sums is the direct sum of a family,
indexed by an initial segment of the natural numbers, of objects of the original
category. -/
theorem exists_bicone_embedding (M : Mat_ A) :
    ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => (Mat_.embedding A).obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ M) := by
  classical
  let eqv : Fin (Fintype.card M.ι) ≃ M.ι := (Fintype.equivFin M.ι).symm
  refine ⟨Fintype.card M.ι, fun i => M.X (eqv i),
    (biproduct.bicone fun j => (Mat_.embedding A).obj (M.X j)).whisker eqv, ⟨?_⟩, ⟨?_⟩⟩
  · exact (Bicone.whiskerIsBilimitIff _ eqv).symm (biproduct.isBilimit _)
  · exact (Mat_.isoBiproductEmbedding M).symm

end MatLinear

section MatLift

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v} A] [Preadditive A]
  {E : Type u₂} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]

/-- The extension of an additive functor to the completion under finite direct sums: Mathlib's
`Mat_.lift`, for a target whose objects may live in another universe than those of the
source. -/
@[simps]
noncomputable def matLift (F : A ⥤ E) [F.Additive] : Mat_ A ⥤ E where
  obj M := ⨁ fun i => F.obj (M.X i)
  map f := biproduct.matrix fun i j => F.map (f i j)
  map_id M := by
    ext i j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]
  map_comp f g := by
    ext i j
    simp [biproduct.lift_desc, Mat_.comp_apply, Functor.map_sum]

/-- For a target in the universe of the source, `matLift` is Mathlib's `Mat_.lift`. -/
theorem matLift_eq_lift {E' : Type u₁} [Category.{v} E'] [Preadditive E']
    [HasFiniteBiproducts E'] (F : A ⥤ E') [F.Additive] : matLift F = Mat_.lift F :=
  rfl

instance matLift_additive (F : A ⥤ E) [F.Additive] : (matLift F).Additive where
  map_add {M N f g} := by
    change biproduct.matrix (fun i j => F.map ((f + g) i j)) =
      biproduct.matrix (fun i j => F.map (f i j)) + biproduct.matrix fun i j => F.map (g i j)
    ext i j
    simp [Mat_.add_apply]

instance matLift_faithful (F : A ⥤ E) [F.Additive] [F.Faithful] : (matLift F).Faithful where
  map_injective {M N f g} h := by
    ext i j
    apply F.map_injective
    have h1 : biproduct.matrix (fun i j => F.map (f i j)) =
        biproduct.matrix fun i j => F.map (g i j) := h
    have h2 := congrArg (fun φ => biproduct.ι _ i ≫ φ ≫ biproduct.π _ j) h1
    simpa using h2

instance matLift_full (F : A ⥤ E) [F.Additive] [F.Full] : (matLift F).Full where
  map_surjective {M N} φ := by
    let ψ : (⨁ fun i => F.obj (M.X i)) ⟶ ⨁ fun j => F.obj (N.X j) := φ
    refine ⟨fun i j => F.preimage (biproduct.components ψ i j), ?_⟩
    change biproduct.matrix (fun i j => F.map (F.preimage (biproduct.components ψ i j))) = ψ
    simp

/-- If every object of the target is a finite direct sum of values of `F`, then the
extension of `F` to the completion under finite direct sums is essentially surjective. -/
theorem matLift_essSurj (F : A ⥤ E) [F.Additive]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => F.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : (matLift F).EssSurj where
  mem_essImage Z := by
    obtain ⟨n, a, b, ⟨hb⟩, ⟨i⟩⟩ := hgen Z
    exact ⟨⟨Fin n, a⟩, ⟨(biproduct.uniqueUpToIso _ hb).symm ≪≫ i⟩⟩

/-- An additive functor is the restriction of its extension to the completion under finite
direct sums. -/
noncomputable def embeddingMatLiftIso (F : A ⥤ E) [F.Additive] :
    Mat_.embedding A ⋙ matLift F ≅ F :=
  NatIso.ofComponents
    (fun X =>
      { hom := biproduct.desc fun _ => 𝟙 (F.obj X)
        inv := biproduct.lift fun _ => 𝟙 (F.obj X)
        hom_inv_id := by
          change (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) ≫
            (biproduct.lift fun _ : PUnit => 𝟙 (F.obj X)) = 𝟙 (⨁ fun _ : PUnit => F.obj X)
          ext ⟨⟩ ⟨⟩
          simp
        inv_hom_id := by
          change (biproduct.lift fun _ : PUnit => 𝟙 (F.obj X)) ≫
            (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) = 𝟙 (F.obj X)
          simp [biproduct.lift_desc] })
    (fun {X Y} f => by
      change biproduct.matrix (fun _ _ : PUnit => F.map f) ≫
          (biproduct.desc fun _ : PUnit => 𝟙 (F.obj Y)) =
        (biproduct.desc fun _ : PUnit => 𝟙 (F.obj X)) ≫ F.map f
      ext ⟨⟩
      simp [biproduct.lift_desc])

attribute [local instance] matCompletionLinear

/-- The extension of a linear functor to the completion under finite direct sums is
linear. -/
instance matLift_linear [Linear k A] [Linear k E] (F : A ⥤ E) [F.Additive] [F.Linear k] :
    (matLift F).Linear k where
  map_smul {M N} f r := by
    change biproduct.matrix (fun i j => F.map (r • f i j)) =
      r • biproduct.matrix fun i j => F.map (f i j)
    ext i j
    simp

/-- A fully faithful additive functor to a category with finite biproducts, each of whose
objects is a finite direct sum of values of the functor, extends to an equivalence from the
completion under finite direct sums of its source. -/
theorem matLift_isEquivalence (F : A ⥤ E) [F.Additive] [F.Full] [F.Faithful]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => F.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : (matLift F).IsEquivalence :=
  have := matLift_essSurj F hgen
  {}

/-- Two fully faithful linear functors from the same category, to categories with finite
biproducts each of whose objects is a finite direct sum of values of the functor, have
linearly equivalent targets, by an equivalence that carries the first functor to the
second. -/
theorem exists_equivalence_of_fullyFaithful [Linear k A] [Linear k E]
    {E' : Type u₃} [Category.{v} E'] [Preadditive E'] [HasFiniteBiproducts E'] [Linear k E']
    (G : A ⥤ E) [G.Additive] [G.Linear k] [G.Full] [G.Faithful]
    (G' : A ⥤ E') [G'.Additive] [G'.Linear k] [G'.Full] [G'.Faithful]
    (hgen : ∀ Z : E, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => G.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z))
    (hgen' : ∀ Z : E', ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => G'.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    ∃ (F : E ≌ E') (_ : F.functor.Additive) (_ : F.functor.Linear k),
      Nonempty (G ⋙ F.functor ≅ G') := by
  have := matLift_isEquivalence G hgen
  have := matLift_isEquivalence G' hgen'
  let e : Mat_ A ≌ E := (matLift G).asEquivalence
  let e' : Mat_ A ≌ E' := (matLift G').asEquivalence
  have : e.functor.Additive := inferInstanceAs (matLift G).Additive
  have : e.functor.Linear k := inferInstanceAs ((matLift G).Linear k)
  have : e.inverse.Additive := e.inverse_additive
  have : (e.inverse ⋙ matLift G').Additive := inferInstance
  refine ⟨e.symm.trans e', inferInstanceAs (e.inverse ⋙ matLift G').Additive,
    inferInstanceAs ((e.inverse ⋙ matLift G').Linear k), ⟨?_⟩⟩
  exact Functor.isoWhiskerRight (embeddingMatLiftIso G).symm (e.inverse ⋙ matLift G') ≪≫
    Functor.isoWhiskerLeft (Mat_.embedding A)
      (Functor.isoWhiskerRight e.unitIso.symm (matLift G')) ≪≫
    embeddingMatLiftIso G'

end MatLift

section Equivalence

variable {k : Type w} [CommRing k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E']

/-- Finite biproducts pass along an equivalence of preadditive categories. -/
theorem hasFiniteBiproducts_of_equivalence (F : E ≌ E') [HasFiniteBiproducts E] :
    HasFiniteBiproducts E' :=
  have : HasFiniteProducts E' := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence F.inverse⟩
  HasFiniteBiproducts.of_hasFiniteProducts

/-- Isomorphisms on tensor products of morphism spaces pass along a linear equivalence of
the target. -/
theorem exists_homEquiv_comp_equivalence (T : C × D ⥤ E) (F : E ≌ E') [F.functor.Additive]
    [F.functor.Linear k] {X X' : C} {Y Y' : D}
    (e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (T.obj (X, Y) ⟶ T.obj (X', Y')))
    (he : ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = T.map (Prod.mkHom f g)) :
    ∃ e' : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k]
        ((T ⋙ F.functor).obj (X, Y) ⟶ (T ⋙ F.functor).obj (X', Y')),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'),
        e' (f ⊗ₜ[k] g) = (T ⋙ F.functor).map (Prod.mkHom f g) :=
  ⟨e.trans (LinearEquiv.ofBijective (F.functor.mapLinearMap k)
    ⟨F.functor.map_injective, F.functor.map_surjective⟩),
    fun f g => congrArg F.functor.map (he f g)⟩

omit [Preadditive C] [Preadditive D] in
/-- Decompositions of the objects of the target into finite direct sums of values of a
functor of two variables pass along an additive equivalence of the target. -/
theorem exists_biproduct_comp_equivalence (T : C × D ⥤ E) (F : E ≌ E') [F.functor.Additive]
    (h : ∀ Z : E, ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D)
      (b : Bicone fun i => T.obj (X i, Y i)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z))
    (Z' : E') :
    ∃ (n : ℕ) (X : Fin n → C) (Y : Fin n → D)
      (b : Bicone fun i => (T ⋙ F.functor).obj (X i, Y i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z') := by
  obtain ⟨n, X, Y, b, ⟨hb⟩, ⟨i⟩⟩ := h (F.inverse.obj Z')
  refine ⟨n, X, Y, F.functor.mapBicone b, ⟨isBilimitOfTotal _ ?_⟩,
    ⟨F.functor.mapIso i ≪≫ F.counitIso.app Z'⟩⟩
  change ∑ j, F.functor.map (b.π j) ≫ F.functor.map (b.ι j) = 𝟙 (F.functor.obj b.pt)
  simp only [← CategoryTheory.Functor.map_comp]
  rw [← Functor.map_sum, IsBilimit.total hb, CategoryTheory.Functor.map_id]

end Equivalence

end TensorCat
