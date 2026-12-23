import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Existence
import Canon.Lemmas.AdditionalLemmas.SegalCompletion.Completion
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Segal
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LiftedComparison

/-!
# Morita categories of algebras with points exist

Algebras with and without points form uple Segal spaces.  A functor that completes all Segal spaces
completes both, together with the map that forgets the points.

## Main results

* `Supplements.nonempty_pointedMorita`
-/

universe u

open CategoryTheory HigherCat InfinityCat

namespace Supplements

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ}

/-- **Morita categories of algebras with points exist.** -/
theorem nonempty_pointedMorita (h : IsPointing q w) (hn : 1 ≤ n) :
    Nonempty (PointedMorita q w n) := by
  have hM := h.isMonoidalFibration
  obtain ⟨_, _, h₁⟩ := AdditionalLemmas.SegalCompletion.exists_completion.{u}
  obtain ⟨L, η, hη⟩ := AdditionalLemmas.Completion.exists_functor_isCompletion h₁ (n + 1)
  have hS : ∀ Y, IsNUpleSegal Y → IsCompletion (η.app ((underlyingSegal (n + 1)).obj Y)) :=
    fun _ hY => hη _ (isNFoldSegal_underlyingSegal _ _ (fun K => hY.kanComplex_obj 0 K.unop) hY)
  exact ⟨{
    plain := hM.algebras hn
    plainι := hM.algebrasIncl hn
    pointed := hM.liftedAlgebras hn
    pointedι := hM.liftedIncl hn
    forget := hM.forget hn
    source := (hM.liftedAlgebras hn ⋙ underlyingSegal (n + 1)) ⋙ L
    target := (hM.algebras hn ⋙ underlyingSegal (n + 1)) ⋙ L
    functor := Functor.whiskerRight (hM.forget hn) (underlyingSegal (n + 1) ⋙ L)
    sourceCompletion := Functor.whiskerLeft (hM.liftedAlgebras hn ⋙ underlyingSegal (n + 1)) η
    targetCompletion := Functor.whiskerLeft (hM.algebras hn ⋙ underlyingSegal (n + 1)) η
    isEmbedding_plainι := hM.isAlgGammaEmbedding_algebrasIncl hn
    forget_ι := hM.forget_comp_algebrasIncl hn
    isEmbedding_pointedι := fun k K => hM.isEmbedding_liftedIncl k hn h K
    comp_functor := NatTrans.ext (funext fun k =>
      (η.naturality ((underlyingSegal (n + 1)).map ((hM.forget hn).app k))).symm)
    isCompletion_source := fun k => hS _ (hM.isNUpleSegal_liftedAlgebras hn k)
    isCompletion_target := fun k => hS _ ((hM.isSymmetricMonoidalUple_algebras hn).1 k) }⟩

end Supplements
