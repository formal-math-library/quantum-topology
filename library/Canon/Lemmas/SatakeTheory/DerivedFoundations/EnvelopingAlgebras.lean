import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorDesc
import Canon.Lemmas.DerivedGeometry.AnimatedDG.TensorSemifree

/-!
# Enveloping algebras of semifree algebras

Bimodules over a commutative dg algebra `R` are modules over `R ⊗ R`.  Sending `R` to `R ⊗ R` is a
simplicial functor on semifree algebras.

* `SatakeTheory.envelopingAlgebra k`: the functor.
-/

universe u

open CategoryTheory Opposite Simplicial DerivedGeometry CommDGAlgCat

namespace SatakeTheory

variable {k : Type u} [CommRing k] {R S T : CommDGAlgCat.{u} k} {n n' : SimplexCategoryᵒᵖ}

variable (n) in
/-- A map of algebras, with the forms on a simplex as coefficients. -/
noncomputable def withForms (j : R ⟶ S) : (tensorForms R).obj n ⟶ (tensorForms S).obj n :=
  descForms (j ≫ constants S n) ((formsIncl S).app n)

/-- With forms as coefficients a map of algebras has the same values on constants. -/
theorem constants_withForms (j : R ⟶ S) : constants R n ≫ withForms n j = j ≫ constants S n :=
  constants_descForms _ _

/-- With forms as coefficients a map of algebras fixes the forms. -/
theorem formsIncl_withForms (j : R ⟶ S) :
    (formsIncl R).app n ≫ withForms n j = (formsIncl S).app n :=
  formsIncl_descForms _ _

/-- The maps with forms as coefficients are natural in the simplices. -/
theorem withForms_naturality (j : R ⟶ S) (f : n ⟶ n') :
    (tensorForms R).map f ≫ withForms n' j = withForms n j ≫ (tensorForms S).map f := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [constants_map_assoc, constants_withForms, ← Category.assoc, constants_withForms,
      Category.assoc, constants_map]
  · rw [← Category.assoc, ← Category.assoc, formsIncl_withForms]
    have h := (formsIncl R).naturality f
    have h' := (formsIncl S).naturality f
    rw [← h, ← h', Category.assoc, formsIncl_withForms]

/-- The map on `R ⊗ R`, with forms as coefficients, of a map on `R`. -/
noncomputable def envelopingMap (ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n) :
    (tensorForms (tensor R R)).obj n ⟶ (tensorForms (tensor S S)).obj n :=
  descForms (tensorDesc (constants R n ≫ ψ ≫ withForms n (tensorLeft S S))
    (constants R n ≫ ψ ≫ withForms n (tensorRight S S))) ((formsIncl (tensor S S)).app n)

/-- The map on `R ⊗ R` fixes the forms. -/
theorem formsIncl_envelopingMap (ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n) :
    (formsIncl (tensor R R)).app n ≫ envelopingMap ψ = (formsIncl (tensor S S)).app n :=
  formsIncl_descForms _ _

/-- A map out of `R ⊗ R`, with forms as coefficients, is known on both factors and the forms. -/
theorem enveloping_hom_ext {X : CommDGAlgCat.{u} k} {f g : (tensorForms (tensor R R)).obj n ⟶ X}
    (h : (formsIncl (tensor R R)).app n ≫ f = (formsIncl (tensor R R)).app n ≫ g)
    (h₁ : withForms n (tensorLeft R R) ≫ f = withForms n (tensorLeft R R) ≫ g)
    (h₂ : withForms n (tensorRight R R) ≫ f = withForms n (tensorRight R R) ≫ g) : f = g := by
  refine tensorForms_hom_ext (tensor_hom_ext ?_ ?_) h
  · rw [← Category.assoc, ← Category.assoc, ← constants_withForms, Category.assoc, h₁,
      Category.assoc]
  · rw [← Category.assoc, ← Category.assoc, ← constants_withForms, Category.assoc, h₂,
      Category.assoc]

/-- On the first factor the map on `R ⊗ R` is the given one. -/
theorem left_envelopingMap {ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n}
    (hψ : (formsIncl R).app n ≫ ψ = (formsIncl S).app n) :
    withForms n (tensorLeft R R) ≫ envelopingMap ψ = ψ ≫ withForms n (tensorLeft S S) := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [← Category.assoc, constants_withForms, Category.assoc, envelopingMap, constants_descForms,
      tensorLeft_tensorDesc]
  · rw [← Category.assoc, formsIncl_withForms, formsIncl_envelopingMap, ← Category.assoc, hψ,
      formsIncl_withForms]

/-- On the second factor the map on `R ⊗ R` is the given one. -/
theorem right_envelopingMap {ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n}
    (hψ : (formsIncl R).app n ≫ ψ = (formsIncl S).app n) :
    withForms n (tensorRight R R) ≫ envelopingMap ψ = ψ ≫ withForms n (tensorRight S S) := by
  refine tensorForms_hom_ext ?_ ?_
  · rw [← Category.assoc, constants_withForms, Category.assoc, envelopingMap, constants_descForms,
      tensorRight_tensorDesc]
  · rw [← Category.assoc, formsIncl_withForms, formsIncl_envelopingMap, ← Category.assoc, hψ,
      formsIncl_withForms]

/-- The identity of `R` gives the identity of `R ⊗ R`. -/
theorem envelopingMap_id : envelopingMap (𝟙 ((tensorForms R).obj n)) = 𝟙 _ := by
  have h : (formsIncl R).app n ≫ 𝟙 ((tensorForms R).obj n) = (formsIncl R).app n :=
    Category.comp_id _
  refine enveloping_hom_ext ?_ ?_ ?_
  · rw [formsIncl_envelopingMap, Category.comp_id]
  · rw [left_envelopingMap h, Category.id_comp, Category.comp_id]
  · rw [right_envelopingMap h, Category.id_comp, Category.comp_id]

/-- Composites of maps that fix the forms give composites. -/
theorem envelopingMap_comp {ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n}
    {φ : (tensorForms S).obj n ⟶ (tensorForms T).obj n}
    (hψ : (formsIncl R).app n ≫ ψ = (formsIncl S).app n)
    (hφ : (formsIncl S).app n ≫ φ = (formsIncl T).app n) :
    envelopingMap (ψ ≫ φ) = envelopingMap ψ ≫ envelopingMap φ := by
  have h : (formsIncl R).app n ≫ ψ ≫ φ = (formsIncl T).app n := by
    rw [← Category.assoc, hψ, hφ]
  refine enveloping_hom_ext ?_ ?_ ?_
  · rw [formsIncl_envelopingMap, ← Category.assoc, formsIncl_envelopingMap,
      formsIncl_envelopingMap]
  · rw [left_envelopingMap h, Category.assoc, ← left_envelopingMap hφ, ← Category.assoc,
      ← left_envelopingMap hψ, Category.assoc]
  · rw [right_envelopingMap h, Category.assoc, ← right_envelopingMap hφ, ← Category.assoc,
      ← right_envelopingMap hψ, Category.assoc]

/-- The maps on `R ⊗ R` are natural in the simplices, as the given ones are. -/
theorem envelopingMap_naturality (f : n ⟶ n') {ψ : (tensorForms R).obj n ⟶ (tensorForms S).obj n}
    {ψ' : (tensorForms R).obj n' ⟶ (tensorForms S).obj n'}
    (hψ : (formsIncl R).app n ≫ ψ = (formsIncl S).app n)
    (hψ' : (formsIncl R).app n' ≫ ψ' = (formsIncl S).app n')
    (h : (tensorForms R).map f ≫ ψ' = ψ ≫ (tensorForms S).map f) :
    (tensorForms (tensor R R)).map f ≫ envelopingMap ψ' =
      envelopingMap ψ ≫ (tensorForms (tensor S S)).map f := by
  refine enveloping_hom_ext ?_ ?_ ?_
  · have h₁ := (formsIncl (tensor R R)).naturality f
    have h₂ := (formsIncl (tensor S S)).naturality f
    rw [← Category.assoc, ← Category.assoc, formsIncl_envelopingMap, ← h₁, ← h₂, Category.assoc,
      formsIncl_envelopingMap]
  · rw [← Category.assoc, ← withForms_naturality, Category.assoc, left_envelopingMap hψ',
      ← Category.assoc, h, ← Category.assoc, left_envelopingMap hψ, Category.assoc, Category.assoc,
      withForms_naturality]
  · rw [← Category.assoc, ← withForms_naturality, Category.assoc, right_envelopingMap hψ',
      ← Category.assoc, h, ← Category.assoc, right_envelopingMap hψ, Category.assoc, Category.assoc,
      withForms_naturality]

variable (k)

/-- Sending a semifree algebra `R` to `R ⊗ R`, as a simplicial functor. -/
noncomputable def envelopingAlgebra :
    EnrichedFunctor SSet.{u} (semifreeAlgebras k).Obj (semifreeAlgebras k).Obj where
  obj R := ⟨tensor R.1 R.1, isSemifree_tensor R.2 R.2⟩
  map R S :=
    { app := fun d => ↾fun F =>
        ⟨{ app := fun n θ => envelopingMap (F.1.app n θ)
           naturality := fun {n n'} f θ => envelopingMap_naturality f (F.2 n θ) (F.2 n' _)
            (F.1.naturality f θ) },
          fun n θ => formsIncl_envelopingMap _⟩
      naturality := fun _ _ _ => rfl }
  map_id R := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    exact Functor.functorHom_ext fun n θ => envelopingMap_id
  map_comp R S T := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_)
    exact Functor.functorHom_ext fun n θ => envelopingMap_comp (x.1.2 n θ) (x.2.2 n θ)

end SatakeTheory
