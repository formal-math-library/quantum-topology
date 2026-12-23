import Canon.Lemmas.HigherCat.Proofs.CompletionZigzag
import Canon.Lemmas.PointedMorita.CoverCollapse
import Canon.Lemmas.PointedMorita.Proofs.FactorizationCategories

/-!
# The Morita category of factorization algebras is unique

A diagram on multi-indices is determined by its restriction to stratifications, up to natural weak
equivalence: the stratifications of disjoint covers suffice. So the Morita category of factorization
algebras with values in given rows is determined by the spaces of chains of maps between
constructible factorization algebras and the push-forwards along collapse maps.

## Main results

* `FactorizationHomology.IsFactorizationMorita.areWeaklyEquivalent`
-/

universe u v w

open CategoryTheory HigherCat CobordismProgram Opposite InfinityCat PointedMorita

namespace FactorizationHomology

variable {n m : ℕ}

/-- Two diagrams on multi-indices are weakly equivalent if their restrictions to stratifications
are. -/
theorem Stratification.areWeaklyEquivalent_of_toIndex {E : Type w} [Category.{v} E]
    {Z Z' : E × (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
    (h : AreWeaklyEquivalent ((𝟭 E).prod (toIndex n m) ⋙ Z) ((𝟭 E).prod (toIndex n m) ⋙ Z')) :
    AreWeaklyEquivalent Z Z' :=
  areWeaklyEquivalent_of_restrict.{u} Cover.hasContractibleLifts_toIndex
    (h.whiskerLeft ((𝟭 E).prod Cover.toStratification))

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}} {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- **The Morita category of factorization algebras is unique** up to natural weak equivalence. -/
theorem IsFactorizationMorita.areWeaklyEquivalent
    {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}
    {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hB : IsFactorizationMorita π h B) (hB' : IsFactorizationMorita π h B') :
    AreWeaklyEquivalent (Functor.uncurry.obj B) (Functor.uncurry.obj B') := by
  obtain ⟨Z, i, hZ, kZ, hi⟩ := hB
  obtain ⟨Z', i', hZ', kZ', hi'⟩ := hB'
  exact areWeaklyEquivalent_uncurry_of_underlyingSegal
    (Stratification.areWeaklyEquivalent_of_toIndex (hZ.trans _ _ _ (hZ'.symm _ _))) kZ kZ' i hi
    i' hi'

end FactorizationHomology
