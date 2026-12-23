import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Segal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LiftedComparison
import Canon.Lemmas.Links2.GrouplikeGamma.Invertible
import Canon.Lemmas.FurtherProofs.CatC.Proofs.FibrantCompletion

/-!
# The Morita category of algebras with points is symmetric monoidal

Algebras with points satisfy the Segal conditions, and those of a tuple are the tuples of algebras
with points.  So their completion is a symmetric monoidal (∞,n+1)-category.

## Main results

* `Supplements.isSymmetricMonoidalComplete_of_isSymmetricMonoidalUple`
* `Supplements.PointedMorita.isSymmetricMonoidalUple_pointed`
* `Supplements.PointedMorita.isSymmetricMonoidalComplete_source`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat
open Published2.SegalGamma (IsSymmetricMonoidalUple isSymmetricMonoidalUple_iff_of_levelwise)

namespace Supplements

variable {n : ℕ}

/-- The completion of a symmetric monoidal uple Segal space is a symmetric monoidal
(∞,n+1)-category. -/
theorem isSymmetricMonoidalComplete_of_isSymmetricMonoidalUple
    {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hY : IsSymmetricMonoidalUple Y)
    (i : Y ⋙ underlyingSegal (n + 1) ⟶ B) (hi : ∀ m, IsCompletion (i.app m)) :
    IsSymmetricMonoidalComplete B := by
  have kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K) := fun m K =>
    (hY.1 m).kanComplex_obj 0 K.unop
  have hs : ∀ m, IsNFoldSegal ((underlyingSegal (n + 1)).obj (Y.obj m)) := fun m => (hi m).1
  have kZ : ∀ m K, SSet.KanComplex (((underlyingSegal (n + 1)).obj (Y.obj m)).obj K) :=
    fun m K => (hs m).1.kanComplex_obj 0 K.unop
  exact FurtherProofs.CatC.isSymmetricMonoidalComplete_of_isCompletion
    ⟨hs, fun m => isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (kZ m)
      (kanComplex_pi_obj _ fun _ => kZ _)
      ((Bridge.forall_isWeakEquivalence_pi_lift_iff _ _).1
        (Bridge.isWeakEquivalence_pi_lift_underlyingSegal Y kY _ (hY.2 m)))⟩ kZ i hi

namespace PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

include h hn

/-- Algebras with points form a symmetric monoidal uple Segal space. -/
theorem isSymmetricMonoidalUple_pointed : IsSymmetricMonoidalUple P.pointed := by
  obtain ⟨a, -⟩ := P.exists_iso_liftedAlgebras h hn
  have hL := h.isMonoidalFibration.isNUpleSegal_liftedAlgebras hn
  exact (isSymmetricMonoidalUple_iff_of_levelwise a.inv
    (fun m K => (hL m).kanComplex_obj 0 K.unop)
    (fun m K => ((hL m).of_iso (a.symm.app m)).kanComplex_obj 0 K.unop)
    fun m K => isWeakEquivalence_of_isIso ((a.inv.app m).app K)).1
      ⟨hL, h.isMonoidalFibration.isWeakEquivalence_segal_liftedAlgebras hn⟩

/-- **The Morita category of algebras with points is symmetric monoidal.** -/
theorem isSymmetricMonoidalComplete_source : IsSymmetricMonoidalComplete P.source :=
  isSymmetricMonoidalComplete_of_isSymmetricMonoidalUple (P.isSymmetricMonoidalUple_pointed h hn)
    P.sourceCompletion P.isCompletion_source

end PointedMorita

end Supplements
