import Canon.Lemmas.PointedMorita.Proofs.ConicalAlgebras
import Canon.Lemmas.PointedMorita.Proofs.FactorizationMorita

/-!
# The pointed Morita category in terms of constructible factorization algebras

The pointed Morita category is the Morita category of factorization algebras.  We write out what
this means: its spaces are those of chains of maps between constructible factorization algebras on
several copies of `ℝⁿ`, which is stratified by flags of hyperplanes.

## Main results

* `HigherCat.IsPointedMoritaGamma.exists_constructibleCategories`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat CobordismProgram
open FactorizationHomology FactorizationHomology.Stratification

noncomputable section

namespace HigherCat

variable {m n : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m)}

/-- **The pointed Morita category of `S` consists of constructible factorization algebras** with
values in `S`, for `n ≥ 1`, if `S` has small sifted colimits that are preserved by the tensor
product.  Let `E (r, X)` be the infinity-category of factorization algebras on `r` copies of `ℝⁿ`
that are constructible for the stratification `X` by hyperplanes.  Then `B` is the completion of a
functor `Z`, with Kan complexes as levels, whose spaces are those of chains of maps in `E (r, X)`,
naturally with respect to push-forwards. -/
theorem IsPointedMoritaGamma.exists_constructibleCategories (h : IsPointedMoritaGamma S n B)
    (hn : 1 ≤ n) (hS : h.presentation.HasSiftedColimits) :
    ∃ (E : SegalGamma × Stratification n m ⥤ SSet.{u + 1})
      (ι : E ⟶ ihomDiagram (opens n m) (rowIndex n m ⋙ h.presentation.rows))
      (Z : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1 + m))
      (i : Z ⋙ underlyingSegal (n + 1 + m) ⟶ B),
      (∀ r X, Mono (ι.app (r, X)) ∧ Subcomplex.range (ι.app (r, X)) =
        mapsOver (OpenFam.proj _) (h.presentation.proj.app _) {a | ∃ A,
          IsConstructibleFactorizationAlgebra (n + 1) (fun p : Copies.{u + 1} n r => X.stratum p.2)
            h.presentation.values A ∧ a = A ≫ h.presentation.rows.map (toZero _).op}) ∧
      AreWeaklyEquivalent ((𝟭 SegalGamma).prod (toIndex n m) ⋙ Functor.uncurry.obj Z) (chains E) ∧
      (∀ k K, SSet.KanComplex ((Z.obj k).obj K)) ∧ ∀ k, IsCompletion (i.app k) := by
  obtain ⟨Z, i, hZ, hi⟩ := h.isFactorizationMorita hn hS
  refine ⟨_, mapsOverFunctorι _ _ _ _, Z, i, fun r X => ⟨mono_mapsOverFunctorι (r, X), ?_⟩, hZ, hi⟩
  refine (Subfunctor.range_ι _).trans (congrArg (mapsOver _ _) (Set.ext fun a => ?_))
  exact exists_congr fun A => and_congr
    (isConstructible_iff_isConstructibleFactorizationAlgebra hS.isGood) eq_comm

end HigherCat
