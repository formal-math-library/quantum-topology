import Canon.Lemmas.HigherCat.Proofs.CompleteZigzag
import Canon.Lemmas.PointedMorita.Proofs.FactorizationUnique

/-!
# The Morita category of factorization algebras without completion

If the fold Segal spaces of constructible factorization algebras are complete, the Morita category
of factorization algebras consists of them: nothing has to be completed.

## Main results

* `FactorizationHomology.isFactorizationMorita_iff_of_isComplete`
-/

universe u

open CategoryTheory HigherCat CobordismProgram Opposite InfinityCat

namespace FactorizationHomology

open Stratification

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {h : IsSymmetricMonoidal (π.app (op (zeroIndex m)))}

/-- **Nothing is completed** in the Morita category of factorization algebras if the fold Segal
spaces underlying one presentation `Z₀` of the spaces of chains of maps are complete. -/
theorem isFactorizationMorita_iff_of_isComplete
    {Z₀ : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
    (h₀ : AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z₀)
      (factorizationSpaces π {T | IsLowerSet T} h))
    (k₀ : ∀ k K, SSet.KanComplex ((Z₀.obj k).obj K))
    (c₀ : ∀ k, IsCompleteNFoldSegal ((underlyingSegal (n + 1 + m)).obj (Z₀.obj k)))
    {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} :
    IsFactorizationMorita π h B ↔ (∀ k K, SSet.KanComplex ((B.obj k).obj K)) ∧
      ∃ (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m))
        (i : Z ⋙ underlyingSegal (n + 1 + m) ⟶ B),
        AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z)
          (factorizationSpaces π {T | IsLowerSet T} h) ∧
        (∀ k K, SSet.KanComplex ((Z.obj k).obj K)) ∧
          ∀ k K, IsWeakEquivalence ((i.app k).app K) := by
  have key {Z : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
      (hZ : AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z)
        (factorizationSpaces π {T | IsLowerSet T} h))
      (kZ : ∀ k K, SSet.KanComplex ((Z.obj k).obj K)) (k : SegalGamma) :
      IsCompleteNFoldSegal ((underlyingSegal (n + 1 + m)).obj (Z.obj k)) :=
    (isCompleteNFoldSegal_underlyingSegal_iff (Stratification.areWeaklyEquivalent_of_toIndex
      (hZ.trans _ _ _ (h₀.symm _ _))) kZ k₀ k).2 (c₀ k)
  constructor
  · rintro ⟨Z, i, hZ, kZ, hi⟩
    have hi' k := ((key hZ kZ k).isCompletion_iff (i.app k)).1 (hi k)
    exact ⟨fun k => (hi' k).1, Z, i, hZ, kZ, fun k => (hi' k).2⟩
  · rintro ⟨kB, Z, i, hZ, kZ, hi⟩
    exact ⟨Z, i, hZ, kZ, fun k => ((key hZ kZ k).isCompletion_iff (i.app k)).2 ⟨kB k, hi k⟩⟩

end FactorizationHomology
