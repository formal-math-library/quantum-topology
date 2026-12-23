import Canon.Lemmas.MainEquivalence.Reducible.Proofs.FunctionImages
import Canon.Lemmas.MainEquivalence.Reducible.VectorProducts

/-!
# Functions on local systems and products of vectors

Let `f : Z ⟶ W` be a map of prestacks and `𝓜` the functions on the local systems with values in `Z`
over those with values in `W`.  The value at a point `x` of the curve of a vector over `Z` is a
vector with values in a multiple of `𝓜`.  These values multiply as the vectors do.

## Main results

* `MainEquivalence.existsUnique_functionsMap_eq`: values at `x` as functions.
* `MainEquivalence.value_comp_whiskerRight`: products with the value of a vector.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack MonoidalCategory
  Functor.LaxMonoidal Functor.OplaxMonoidal LanglandsStatement LanglandsSpectral.RankOne SatakeTheory
  SatakeTheory.CoarseFunctor

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : InfinityCat.IsCoCartesianFamily (moduleFamilyProj k)} {Z W : Prestack k}
  {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X} {f : Z ⟶ W}
  (hf : Tori.HasPerfectFibres (localSystemsMap X f))
  {𝓜 : ColoursQCoh hm (localSystems X W)}
  {α : (pullbackColourMap hm (localSystemsMap X f)).obj 𝓜 ⟶ 𝟙_ _}
  (hα : ∀ N, Function.Bijective fun φ : N ⟶ 𝓜 =>
    (pullbackColourMap hm (localSystemsMap X f)).map φ ≫ α)

include hf hα

/-- The value at `x` of a vector over `Z`, in terms of the functions. -/
theorem existsUnique_functionsMap_eq {O : ColoursQCoh hm W}
    (κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O) :
    ∃! j : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x W)).obj O,
      (pullbackColourMap hm (localSystemsMap X f)).map j ≫ functionsMap α _ =
        η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x κ :=
  (bijective_functionsMap hf hα _ _).existsUnique _

/-- **Values at `x` multiply as the vectors do**: the multiplication `u` by the value of `κ` takes
the value of `κ'` to that of the product of `κ` and `κ'`. -/
theorem value_comp_whiskerRight {O O' O'' : ColoursQCoh hm W}
    {κ : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O} {κ' : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O'}
    {κ'' : 𝟙_ _ ⟶ (pullbackColourMap hm f).obj O''} {m : O ⊗ O' ⟶ O''}
    (hm' : κ'' = ((λ_ _).inv ≫ (κ ⊗ₘ κ') ≫ μ (pullbackColourMap hm f) O O') ≫
      (pullbackColourMap hm f).map m)
    {u : 𝓜 ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x W)).obj O}
    (hu : (pullbackColourMap hm (localSystemsMap X f)).map u ≫ functionsMap α _ =
      α ≫ valueVector x κ)
    {j' : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x W)).obj O'}
    (hj' : (pullbackColourMap hm (localSystemsMap X f)).map j' ≫ functionsMap α _ =
      η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x κ')
    {j'' : 𝟙_ _ ⟶ 𝓜 ⊗ (pullbackColourMap hm (evaluationAt x W)).obj O''}
    (hj'' : (pullbackColourMap hm (localSystemsMap X f)).map j'' ≫ functionsMap α _ =
      η (pullbackColourMap hm (localSystemsMap X f)) ≫ valueVector x κ'') :
    j' ≫ u ▷ _ ≫ (α_ _ _ _).hom ≫ 𝓜 ◁ (μ (pullbackColourMap hm (evaluationAt x W)) O O' ≫
      (pullbackColourMap hm (evaluationAt x W)).map m) = j'' :=
  comp_whiskerRight_eq (evaluationIso x f)
    (fun A N => (bijective_functionsMap hf hα A N).1) hm' hu hj' hj''

end MainEquivalence

end
