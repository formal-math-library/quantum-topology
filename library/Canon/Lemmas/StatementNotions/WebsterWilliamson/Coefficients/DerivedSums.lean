import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Mathlib.Algebra.Homology.DerivedCategory.Linear
import Mathlib.Algebra.Homology.Linear

/-!
# Adjoint functors and sums of copies of an object

Let `U ⊣ T` be an adjunction, where `T` has values in a category that is linear over a ring `O`. If
`U (T X)` is a sum of copies of `X` that belong to the elements of a basis of `O`, then every map
from `T X` to `T Y` is a unique combination of values of `T` with coefficients in the basis. This
passes to derived categories.

## Main results

* `WebsterWilliamson.Adjunction.IsSum.existsUnique`: maps between values of the right adjoint.
* `WebsterWilliamson.Adjunction.isSum_mapDerived`: the sum decomposition on derived categories.
* `WebsterWilliamson.Adjunction.exists_comp_eq_smul_mapDerived`: summands up to a scalar.
-/

open CategoryTheory Limits

namespace WebsterWilliamson.Adjunction

section

variable {C D O ι : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D] [CommRing O]
  [Linear O D] {U : D ⥤ C} {T : C ⥤ D} [U.Additive] [T.Additive] (adj : U ⊣ T) (b : ι → O)
  {X Y : C}

/-- The map from `U (T X)` to `X` that belongs to a scalar. -/
def scalarCounit (X : C) (x : O) : U.obj (T.obj X) ⟶ X :=
  U.map (x • 𝟙 _) ≫ adj.counit.app X

variable [Fintype ι] [DecidableEq ι]

/-- The object `U (T X)` is a sum of copies of `X`, one for each element of a basis. -/
def IsSum (X : C) : Prop :=
  ∃ σ : ι → (X ⟶ U.obj (T.obj X)),
    (∀ i j, σ i ≫ scalarCounit adj X (b j) = if i = j then 𝟙 X else 0) ∧
      ∑ i, scalarCounit adj X (b i) ≫ σ i = 𝟙 _

variable {b}

omit [T.Additive] in
/-- A map between values of the right adjoint is a unique combination of values with coefficients in
the basis. -/
theorem IsSum.existsUnique (h : IsSum adj b X) (g : T.obj X ⟶ T.obj Y) :
    ∃! f : ι → (X ⟶ Y), ∑ i, b i • T.map (f i) = g := by
  obtain ⟨σ, h₁, h₂⟩ := h
  have key (f : ι → (X ⟶ Y)) : (adj.homEquiv _ _).symm (∑ i, b i • T.map (f i)) =
      ∑ i, scalarCounit adj X (b i) ≫ f i := by
    rw [adj.homEquiv_counit, Functor.map_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Category.id_comp (T.map (f i)), ← Linear.smul_comp, Functor.map_comp, scalarCounit,
      Category.assoc, Category.assoc, adj.counit_naturality]
  refine ⟨fun i ↦ σ i ≫ (adj.homEquiv _ _).symm g, ?_, fun f hf ↦ funext fun i ↦ ?_⟩
  · refine (adj.homEquiv _ _).symm.injective ((key _).trans ?_)
    have h₃ := congr($h₂ ≫ (adj.homEquiv _ _).symm g)
    simpa only [Preadditive.sum_comp, Category.assoc, Category.id_comp] using h₃
  · rw [← hf, key, Preadditive.comp_sum]
    have h₃ (j : ι) : σ i ≫ scalarCounit adj X (b j) ≫ f j = if i = j then f j else 0 := by
      rw [reassoc_of% (h₁ i j)]
      split_ifs <;> simp
    simp [h₃]

omit [U.Additive] [T.Additive] in
theorem IsSum.of_iso (h : IsSum adj b X) (e : X ≅ Y) : IsSum adj b Y := by
  obtain ⟨σ, h₁, h₂⟩ := h
  have key (x : O) : (scalarCounit adj Y x) =
      U.map (T.map e.inv) ≫ scalarCounit adj X x ≫ e.hom := by
    rw [scalarCounit, scalarCounit, Category.assoc, ← adj.counit_naturality, ← Category.assoc,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    simp
  refine ⟨fun i ↦ e.inv ≫ σ i ≫ U.map (T.map e.hom), fun i j ↦ ?_, ?_⟩
  · rw [key]
    have : U.map (T.map e.hom) ≫ U.map (T.map e.inv) = 𝟙 _ := by
      rw [← Functor.map_comp, ← Functor.map_comp, e.hom_inv_id, T.map_id, U.map_id]
    simp only [Category.assoc, reassoc_of% this]
    rw [reassoc_of% (h₁ i j)]
    split_ifs <;> simp
  · simp only [key, Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Preadditive.comp_sum]
    simp only [← Category.assoc (scalarCounit adj X _), ← Preadditive.sum_comp]
    rw [h₂, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, e.inv_hom_id, T.map_id,
      U.map_id]

end

section Derived

variable {A B O ι : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [CommRing O] [Linear O B] {U : B ⥤ A} {T : A ⥤ B}
  [U.Additive] [T.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [PreservesFiniteLimits T] [PreservesFiniteColimits T] (adj : U ⊣ T) {b : ι → O}

/-- The counit on derived categories, on the class of a complex. -/
theorem mapDerived_counit_app (K : CochainComplex A ℤ) :
    adj.mapDerived.counit.app (DerivedCategory.Q.obj K) =
      U.mapDerivedCategory.map (T.mapDerivedCategoryFactors.hom.app K) ≫
        U.mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map (adj.mapComplexes.counit.app K) :=
  letI : CatCommSq (T.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q T.mapDerivedCategory := ⟨T.mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq (U.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q
      DerivedCategory.Q U.mapDerivedCategory := ⟨U.mapDerivedCategoryFactors.symm⟩
  Adjunction.localization_counit_app ..

variable [Fintype ι] [DecidableEq ι]

theorem isSum_mapDerived (σ : ι → (𝟭 A ⟶ T ⋙ U))
    (h₁ : ∀ X i j, (σ i).app X ≫ scalarCounit adj X (b j) = if i = j then 𝟙 X else 0)
    (h₂ : ∀ X, ∑ i, scalarCounit adj X (b i) ≫ (σ i).app X = 𝟙 _) (X : DerivedCategory A) :
    IsSum adj.mapDerived b X := by
  let K := DerivedCategory.Q.objPreimage X
  refine IsSum.of_iso _ ?_ (DerivedCategory.Q.objObjPreimageIso X)
  let s (i : ι) : K ⟶ (U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    { f n := (σ i).app (K.X n)
      comm' m n _ := ((σ i).naturality (K.d m n)).symm }
  let θ : U.mapDerivedCategory.obj (T.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≅
      DerivedCategory.Q.obj ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    U.mapDerivedCategory.mapIso (T.mapDerivedCategoryFactors.app K) ≪≫
      U.mapDerivedCategoryFactors.app _
  have key (x : O) : scalarCounit adj.mapDerived (DerivedCategory.Q.obj K) x =
      θ.hom ≫ DerivedCategory.Q.map (scalarCounit adj.mapComplexes K x) := by
    have h : (x • 𝟙 (T.mapDerivedCategory.obj (DerivedCategory.Q.obj K))) ≫
        T.mapDerivedCategoryFactors.hom.app K =
          T.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map (x • 𝟙 _) := by
      rw [Functor.map_smul, DerivedCategory.Q.map_id, Linear.smul_comp, Linear.comp_smul,
        Category.id_comp]
      exact congrArg (x • ·) (Category.comp_id _).symm
    have h' := U.mapDerivedCategoryFactors.hom.naturality
      (x • 𝟙 ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))
    dsimp at h'
    rw [scalarCounit, mapDerived_counit_app, ← Functor.map_comp_assoc, h, Functor.map_comp,
      Category.assoc, reassoc_of% h', scalarCounit, Functor.map_comp]
    simp [θ]
  refine ⟨fun i ↦ DerivedCategory.Q.map (s i) ≫ θ.inv, fun i j ↦ ?_, ?_⟩
  · have h : s i ≫ scalarCounit adj.mapComplexes K (b j) = if i = j then 𝟙 K else 0 := by
      ext n
      refine (h₁ (K.X n) i j).trans ?_
      split_ifs <;> rfl
    rw [key, Category.assoc, θ.inv_hom_id_assoc, ← Functor.map_comp, h]
    split_ifs
    · exact CategoryTheory.Functor.map_id _ _
    · exact Functor.map_zero _ _ _
  · have h : ∑ i, scalarCounit adj.mapComplexes K (b i) ≫ s i = 𝟙 _ := by
      ext n
      exact ((HomologicalComplex.eval A (ComplexShape.up ℤ) n).map_sum _ _).trans (h₂ (K.X n))
    have h' := congr(θ.hom ≫ DerivedCategory.Q.map $h ≫ θ.inv)
    rw [DerivedCategory.Q.map_id, Category.id_comp, θ.hom_inv_id, Functor.map_sum,
      Preadditive.sum_comp, Preadditive.comp_sum] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h'
    rw [key, Functor.map_comp, Category.assoc, Category.assoc]

omit [Fintype ι] [DecidableEq ι] in
/-- Every object of the derived category is a summand of an object in the image, up to a scalar, if
this holds naturally before. -/
theorem exists_comp_eq_smul_mapDerived (i : 𝟭 B ⟶ U ⋙ T) (r : U ⋙ T ⟶ 𝟭 B) {d : O}
    (h : ∀ Y, i.app Y ≫ r.app Y = d • 𝟙 Y) (Y : DerivedCategory B) :
    ∃ (i' : Y ⟶ T.mapDerivedCategory.obj (U.mapDerivedCategory.obj Y))
      (r' : T.mapDerivedCategory.obj (U.mapDerivedCategory.obj Y) ⟶ Y), i' ≫ r' = d • 𝟙 Y := by
  let K := DerivedCategory.Q.objPreimage Y
  let e : DerivedCategory.Q.obj K ≅ Y := DerivedCategory.Q.objObjPreimageIso Y
  let i₀ : K ⟶ (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) :=
    { f n := i.app (K.X n)
      comm' m n _ := (i.naturality (K.d m n)).symm }
  let r₀ : (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ⟶ K :=
    { f n := r.app (K.X n)
      comm' m n _ := (r.naturality (K.d m n)).symm }
  have h₀ : i₀ ≫ r₀ = d • 𝟙 K := HomologicalComplex.hom_ext _ _ fun n ↦ h (K.X n)
  let θ : T.mapDerivedCategory.obj (U.mapDerivedCategory.obj Y) ≅
      DerivedCategory.Q.obj ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((U.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)) :=
    T.mapDerivedCategory.mapIso (U.mapDerivedCategory.mapIso e.symm ≪≫
      U.mapDerivedCategoryFactors.app K) ≪≫ T.mapDerivedCategoryFactors.app _
  refine ⟨e.inv ≫ DerivedCategory.Q.map i₀ ≫ θ.inv, θ.hom ≫ DerivedCategory.Q.map r₀ ≫ e.hom, ?_⟩
  have h₁ := congr(e.inv ≫ DerivedCategory.Q.map $h₀ ≫ e.hom)
  rw [Functor.map_comp, Functor.map_smul, DerivedCategory.Q.map_id] at h₁
  simpa using h₁

end Derived

end WebsterWilliamson.Adjunction
