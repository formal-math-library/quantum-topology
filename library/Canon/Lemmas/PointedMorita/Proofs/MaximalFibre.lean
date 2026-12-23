import Canon.Lemmas.HigherCat.HomotopyLanFibre
import Canon.Lemmas.PointedMorita.Proofs.MovingComparison
import Canon.Lemmas.PointedMorita.RestrictedCovers

/-!
# The space of covers and the cells over one cover

The covers of the axes of `ℝⁿ` by closed intervals with a given multi-index form a contractible
space.  The space of cells with moving hyperplanes is a total space over it.  The fibre over a cover
consists of the factorization algebras for the hyperplanes of this cover.  If the cover has no
overlaps, the fibre is weakly equivalent to the total space.

## Main results

* `FactorizationHomology.ClosedCover.isWeakEquivalence_nerve_fiber`
* `FactorizationHomology.isWeakEquivalence_fiberMap_movingSpaces`
* `FactorizationHomology.isWeakEquivalence_ι_movingSpaces`
-/

universe u

open CategoryTheory HigherCat CobordismProgram Opposite InfinityCat PointedMorita

noncomputable section

namespace FactorizationHomology

variable {n m : ℕ}

/-- The functor from covers to their multi-indices has co-Cartesian lifts, the restrictions. -/
theorem ClosedCover.exists_isCocartesian {K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ}
    {R : ClosedCover n m} (f : (toIndex n m).obj R ⟶ K) :
    ∃ (R' : ClosedCover n m) (φ : R ⟶ R'), (toIndex n m).IsCocartesian f φ :=
  ⟨R.restrict f.unop, R.toRestrict f.unop,
    @Functor.IsStronglyCocartesian.isCocartesian_of_isStronglyCocartesian _ _ _ _ _ _ _ _ _ f _
      (R.isStronglyCocartesian_toRestrict f.unop)⟩

/-- **The space of covers with a given multi-index is contractible.** -/
theorem ClosedCover.isWeakEquivalence_nerve_fiber (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from (nerve ((toIndex n m).Fiber K))) :=
  have h : HasContractibleFinalParts (toIndex n m) fun _ _ _ => True := fun K =>
    ⟨Stratification.Positions K.unop, inferInstance, Stratification.Positions.over K ⋙
      CostructuredArrow.pre Stratification.toClosedCover (toIndex n m) K, fun _ => trivial,
      Stratification.Positions.isWeakEquivalence_nerve K.unop,
      isWeakEquivalence_nerve_closedCover K⟩
  h.isWeakEquivalence_nerve_fiber exists_isCocartesian

variable {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {𝒯 : Set (Set (Fin n))}
  {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}

variable (π 𝒯 h) in
/-- The spaces of factorization algebras for the hyperplanes of covers. -/
def coverSpaces (k : SegalGamma) : ClosedCover n m ⥤ SSet.{u} :=
  (Functor.curry.obj ((𝟭 SegalGamma).prod (ClosedCover.toStratification n m) ⋙
    factorizationSpaces π 𝒯 h)).obj k

/-- The spaces of cells with moving hyperplanes are the total spaces over the covers with the given
index. -/
theorem isWeakEquivalence_fiberMap_movingSpaces (k : SegalGamma)
    (K : (Fin (n + 1 + m) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence
      (uliftHomotopyLan.fiberMap.{u} (ClosedCover.toIndex n m) K (coverSpaces π 𝒯 h k) :
        _ ⟶ ((movingSpaces π 𝒯 h).obj k).obj K) :=
  uliftHomotopyLan.isWeakEquivalence_fiberMap ClosedCover.exists_isCocartesian _

/-- **The fibre over a cover without overlaps is the whole space of cells with moving
hyperplanes.** -/
theorem isWeakEquivalence_ι_movingSpaces {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (hZ : AreWeaklyEquivalent ((𝟭 SegalGamma).prod (Stratification.toIndex n m) ⋙
      Functor.uncurry.obj Z) (factorizationSpaces π 𝒯 h)) (k : SegalGamma) {R : ClosedCover n m}
    (hR : ∀ d (j : Fin (R.index (Fin.castAdd m d.castSucc)).len),
      R.left d j.succ = R.right d j.castSucc) : IsWeakEquivalence
      (uliftHomotopyLan.ι.{u} (coverSpaces π 𝒯 h k) (𝟙 ((ClosedCover.toIndex n m).obj R)) :
        _ ⟶ ((movingSpaces π 𝒯 h).obj k).obj _) :=
  HasContractibleFinalParts.isWeakEquivalence_ι
    (AreWeaklyEquivalent.whiskerLeft ((𝟭 SegalGamma).prod (ClosedCover.toStratification n m))
      (hZ.symm _ _)) _ (ClosedCover.hasContractibleFinalParts_toIndex (Functor.uncurry.obj Z))
        (ClosedCover.isWeakEquivalence_actDegeneracy _ hR inferInstance k)

end FactorizationHomology
