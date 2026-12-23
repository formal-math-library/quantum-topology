import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.RightFibration
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RightAnodyne

/-!
# Kan complexes in a larger universe
-/

open CategoryTheory Simplicial Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace SSet

/-- A Kan complex stays one in a larger universe. -/
theorem kanComplex_uliftFunctor (X : SSet.{0}) [KanComplex X] :
    KanComplex (uliftFunctor.{u, 0}.obj X) := by
  refine kanComplex_of_isRightFibration fun n i _ ↦ ⟨fun {f g} _ ↦ ?_⟩
  let f₀ : (Λ[n + 1, i] : SSet.{0}) ⟶ X :=
    { app := fun m ↦ ↾fun x ↦ (f.app m ((hornUliftIso i).hom.app m ⟨x⟩)).down
      naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦
        congrArg ULift.down ((congrArg (f.app m')
          (NatTrans.naturality_apply (hornUliftIso i).hom a ⟨x⟩)).trans
            (NatTrans.naturality_apply f a _)) }
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : (Δ[n + 1] : SSet.{0}) ⟶ X, Λ[n + 1, i].ι ≫ g₀ = f₀ := by
    have h : anodyneExtensions (Λ[n + 1, i] : (Δ[n + 1] : SSet.{0}).Subcomplex).ι :=
      anodyneExtensions.horn_ι i
    have sq : CommSq f₀ Λ[n + 1, i].ι (Limits.terminal.from X) (Limits.terminal.from _) :=
      ⟨Limits.terminal.hom_ext _ _⟩
    have := h (Limits.terminal.from X)
      (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
    exact ⟨sq.lift, sq.fac_left⟩
  refine ⟨⟨⟨(stdSimplexUliftIso (n + 1)).inv ≫ uliftFunctor.{u, 0}.map g₀, ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  refine SSet.hom_ext fun m ↦ ?_
  ext x
  let y : (Λ[n + 1, i] : SSet.{0}).obj m := ((hornUliftIso.{u} i).inv.app m x).down
  have hy : g₀.app m y.1 = f₀.app m y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg₀ m) y
  exact ULift.ext _ _ hy

end SSet
