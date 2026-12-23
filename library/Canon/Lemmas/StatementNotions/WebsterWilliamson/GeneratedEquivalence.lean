import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.DerivedSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ScalarExtensionEquivalence
import Mathlib.CategoryTheory.Triangulated.Generators

/-!
# Generated complexes after a change of coefficients

Let `O` be an algebra over `A` that is free of finite rank as a module, and let `U ⊣ T` be adjoint
exact functors between an abelian category over `O` and one over `A`, such as the restriction and
the extension of scalars. Two classes of objects that `U` and `T` exchange generate triangulated
categories of complexes. These become equivalent after an extension of scalars to a common algebra,
up to direct summands.

## Main results

* `WebsterWilliamson.mapDerivedCategory_map_smul`: functors that are linear over different rings.
* `WebsterWilliamson.isEquivalence_generatedFunctor`: the equivalence.
-/

open CategoryTheory Limits DerivedCategory Idempotents

noncomputable section

namespace WebsterWilliamson

section

variable {A B R O : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [CommRing R] [CommRing O] [Linear R A] [Linear O B]
  {T : A ⥤ B} [T.Additive] [PreservesFiniteLimits T] [PreservesFiniteColimits T]

/-- An exact functor between categories that are linear over different rings, on derived categories.
-/
theorem mapDerivedCategory_map_smul {r : R} {x : O} (h : ∀ X, T.map (r • 𝟙 X) = x • 𝟙 _)
    {X Y : DerivedCategory A} (f : X ⟶ Y) :
    T.mapDerivedCategory.map (r • f) = x • T.mapDerivedCategory.map f := by
  suffices h' : T.mapDerivedCategory.map (r • 𝟙 X) = x • 𝟙 _ by
    rw [← Category.id_comp f, ← Linear.smul_comp, Functor.map_comp, h', Linear.smul_comp,
      Category.id_comp, Category.id_comp]
  let K := DerivedCategory.Q.objPreimage X
  let e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have h₀ : (T.mapHomologicalComplex (ComplexShape.up ℤ)).map (r • 𝟙 K) = x • 𝟙 _ :=
    HomologicalComplex.hom_ext _ _ fun n ↦ h (K.X n)
  have h₁ := T.mapDerivedCategoryFactors.hom.naturality (r • 𝟙 K)
  have h₂ : DerivedCategory.Q.map (r • 𝟙 K) = r • 𝟙 _ := by rw [Functor.map_smul, Q.map_id]
  have h₃ (L : CochainComplex B ℤ) : DerivedCategory.Q.map (x • 𝟙 L) = x • 𝟙 _ := by
    rw [Functor.map_smul, Q.map_id]
  dsimp at h₁
  rw [h₀, h₂, h₃, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp (T.mapDerivedCategoryFactors.hom.app K), ← Linear.smul_comp,
    ← Category.assoc, cancel_mono] at h₁
  have h₄ : T.mapDerivedCategory.map (r • 𝟙 (DerivedCategory.Q.obj K)) = x • 𝟙 _ :=
    (Category.comp_id _).symm.trans h₁
  have h₅ : r • 𝟙 X = e.inv ≫ (r • 𝟙 _) ≫ e.hom := by simp
  rw [h₅, Functor.map_comp, Functor.map_comp, h₄]
  simp [← Functor.map_comp]

end

variable {𝓐 𝓑 : Type*} [Category* 𝓐] [Category* 𝓑] [Abelian 𝓐] [Abelian 𝓑] [HasDerivedCategory 𝓐]
  [HasDerivedCategory 𝓑] {T : 𝓐 ⥤ 𝓑} [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T]

/-- The complexes that the objects with a property generate. It is reducible, but no abbreviation, so
that the kernel compares the categories before it unfolds the definition. -/
@[reducible] def generatedComplex (P : ObjectProperty 𝓐) : ObjectProperty (Plus 𝓐) :=
  (P.map (Plus.singleFunctor _ 0)).triangEnvelope

/-- An exact functor that preserves a class of objects preserves the complexes that they generate.
-/
theorem generatedComplex_mapDerivedPlus {P : ObjectProperty 𝓐} {Q : ObjectProperty 𝓑} [Q.Nonempty]
    (h : ∀ M, P M → Q (T.obj M)) {X : Plus 𝓐} (hX : generatedComplex P X) :
    generatedComplex Q (T.mapDerivedPlus.obj X) := by
  have : ((generatedComplex Q).inverseImage T.mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (generatedComplex Q).prop_of_retract (r.map _) h⟩
  suffices h : generatedComplex P ≤ (generatedComplex Q).inverseImage T.mapDerivedPlus from h _ hX
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨M, hM, ⟨e⟩⟩
  exact (generatedComplex Q).prop_of_iso
    ((StatementNotions.WebsterWilliamson.singlePlusIso T).symm.app M ≪≫ T.mapDerivedPlus.mapIso e)
      (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ (h M hM)))

/-- An exact functor on the complexes that two classes of objects generate, if it takes one class to
the other. -/
def generatedFunctor {P : ObjectProperty 𝓐} {Q : ObjectProperty 𝓑} [Q.Nonempty]
    (h : ∀ M, P M → Q (T.obj M)) :
    (generatedComplex P).FullSubcategory ⥤ (generatedComplex Q).FullSubcategory :=
  (generatedComplex Q).lift ((generatedComplex P).ι ⋙ T.mapDerivedPlus) fun X ↦
    generatedComplex_mapDerivedPlus h X.property

variable {A O K ι : Type*} [CommRing A] [CommRing O] [CommRing K] [Algebra A O] [Algebra O K]
  [Algebra A K] [IsScalarTower A O K] [Linear A 𝓐] [Linear O 𝓑] {P : ObjectProperty 𝓐}
  {Q : ObjectProperty 𝓑} [Q.Nonempty] (hPQ : ∀ M, P M → Q (T.obj M))
  (hT : ∀ (X : 𝓐) (r : A), T.map (r • 𝟙 X) = algebraMap A O r • 𝟙 _)

instance : (generatedFunctor hPQ).Additive where
  map_add := ObjectProperty.hom_ext _ T.mapDerivedPlus.map_add

include hT in
theorem generatedFunctor_map_smul {X Y : (generatedComplex P).FullSubcategory} (r : A)
    (f : X ⟶ Y) :
    (generatedFunctor hPQ).map (r • f) = algebraMap A O r • (generatedFunctor hPQ).map f :=
  ((generatedComplex Q).ι ⋙ Plus.ι).map_injective
    (mapDerivedCategory_map_smul (fun M ↦ hT M r) (((generatedComplex P).ι ⋙ Plus.ι).map f))

variable {U : 𝓑 ⥤ 𝓐} [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
  [Fintype ι] [DecidableEq ι]

open ScalarExtension in
/-- Let `U (T X)` be the sum of copies of `X` for the elements of a basis of `O`, and let every
object be a direct summand of a value of `T`, up to the scalar `d`. If `T` and `U` exchange two
classes of objects, then `T` gives an equivalence between the complexes that these generate, where
`d` is invertible. -/
theorem isEquivalence_generatedFunctor [P.Nonempty] (adj : U ⊣ T) (b : Module.Basis ι A O)
    (σ : ι → (𝟭 𝓐 ⟶ T ⋙ U))
    (h₁ : ∀ X i j, (σ i).app X ≫ Adjunction.scalarCounit adj X (b j) = if i = j then 𝟙 X else 0)
    (h₂ : ∀ X, ∑ i, Adjunction.scalarCounit adj X (b i) ≫ (σ i).app X = 𝟙 _)
    (r : U ⋙ T ⟶ 𝟭 𝓑) {d : O} (hd : IsUnit (algebraMap O K d))
    (h : ∀ Y, adj.unit.app Y ≫ r.app Y = d • 𝟙 Y) (hQP : ∀ M, Q M → P (U.obj M)) :
    ((functorExtension₂ _ _).obj (baseChange K (generatedFunctor hPQ)
      (generatedFunctor_map_smul hPQ hT))).IsEquivalence := by
  let G := (generatedComplex Q).ι ⋙ Plus.ι
  let H := (generatedComplex P).ι ⋙ Plus.ι
  refine isEquivalence_baseChange _ _ b (fun {X Y} g ↦ ?_) hd fun Y ↦ ?_
  · obtain ⟨f, hf, hf'⟩ := (Adjunction.isSum_mapDerived adj σ h₁ h₂ (H.obj X)).existsUnique _
      (Y := H.obj Y) (G.map g)
    have key (f : ι → (X ⟶ Y)) : G.map (∑ i, b i • (generatedFunctor hPQ).map (f i)) =
        ∑ i, b i • T.mapDerivedCategory.map (H.map (f i)) := by
      rw [Functor.map_sum]
      rfl
    refine ⟨fun i ↦ H.preimage (f i), G.map_injective ((key _).trans ?_), fun f' h ↦ ?_⟩
    · simp only [H.map_preimage]
      exact hf
    · have h' := hf' (fun i ↦ H.map (f' i)) ((key f').symm.trans congr(G.map $h))
      exact funext fun i ↦ H.map_injective (by simp [← h'])
  · obtain ⟨i, r, hir⟩ := Adjunction.exists_comp_eq_smul_mapDerived adj.unit r h (G.obj Y)
    let X : (generatedComplex P).FullSubcategory :=
      ⟨U.mapDerivedPlus.obj Y.obj, generatedComplex_mapDerivedPlus hQP Y.property⟩
    obtain ⟨i, rfl⟩ := G.map_surjective (X := Y) (Y := (generatedFunctor hPQ).obj X) i
    obtain ⟨r, rfl⟩ := G.map_surjective (X := (generatedFunctor hPQ).obj X) (Y := Y) r
    exact ⟨X, i, r, G.map_injective ((G.map_comp _ _).trans hir)⟩

end WebsterWilliamson
