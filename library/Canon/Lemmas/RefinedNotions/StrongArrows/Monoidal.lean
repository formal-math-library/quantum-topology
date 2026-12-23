import Canon.Lemmas.ChainFactorization.Powers.Segal
import Canon.Lemmas.RefinedNotions.StrongArrows.CoCartesian

/-!
# The strong arrows are symmetric monoidal

If the rows are symmetric monoidal infinity-categories, then so are the strong arrows.

## Main results

* `RefinedNotions.isSymmetricMonoidal_strongProj`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite HigherCat InfinityCat Limits
open ComparisonTheorems.TCPresentation.StrongArrows FieldTheoryResults.DefectTriple

namespace RefinedNotions

variable {m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {K : SSet.{u}} {l : Fin m → SimplexCategory}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l : 𝒱.obj l ⟶ NFin.{u}))
  (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
    IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
      IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
  (v₀ : K _⦋0⦌)

include hπ hdeg

/-- **The strong arrows are a symmetric monoidal infinity-category.** -/
theorem isSymmetricMonoidal_strongProj : InfinityCat.IsSymmetricMonoidal (strongProj π K l v₀) := by
  have hc := fun l => (hπ l).isCoCartesianFibration
  refine isSymmetricMonoidal_of_isStablyExtendable
    (isCoCartesianFibration_strongProj hc hdeg v₀) fun n T T' f hf hfM => ?_
  have h (l : (Fin m → SimplexCategory)ᵒᵖ) : IsStablyExtendable (π.app l : 𝒱.obj l ⟶ NFin.{u})
      (Star.points Star.leaf) Set.univ (Star.rhoMap.{u} n) :=
    isStablyExtendable_star_map (Φ := 𝟭 _) (hπ l) preservesPartitions_id n
  obtain ⟨F, hF, hFw, hFM⟩ := exists_strongHom_extension hdeg (h _) (h (op l)) f hf
    fun x hx => (isCoCartesianEdge_strongProj_iff hc hdeg v₀).1 (hfM x hx)
  exact ⟨F, hF, hFw, fun x hx => isCoCartesianEdge_strongProj hc hdeg v₀ (hFM x hx)⟩

end RefinedNotions
