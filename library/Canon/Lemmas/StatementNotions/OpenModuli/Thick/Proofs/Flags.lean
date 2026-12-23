/-
Surfaces with filling systems and chains of filling systems have the same homology.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.FlagComparison
import Canon.Lemmas.StatementNotions.OpenModuli.Thick.Proofs.Forget

/-!
# Surfaces with filling systems without complex structures

In characteristic zero the moduli of surfaces with chains of filling systems do not change in
homology when the complex structures are forgotten.

## Main results

* `StatementNotions.OpenModuli.isQuasiFullyFaithful_flaggedSurfacesToFlags`
-/

open CategoryTheory Simplicial ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily OrientedSimplicialSet

variable {L : Type u}

theorem surjective_flaggedSurfacesToFlags (T : OrientationTheory L) {α β : OpenBoundary L} (n : ℕ) :
    Function.Surjective (((flaggedSurfacesToFlags T).map α β).toFun n) := fun σ => by
  obtain ⟨x, rfl⟩ := flagClass_surjective σ
  have key : ∀ θ : Fin (0 + 1) → Fin (0 + 1), ∃ φ, FlaggedFamily.IsIso (x.pull θ .id) x φ :=
    fun θ => by
      obtain rfl : θ = id := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
      exact x.exists_isIso_pull_id
  obtain ⟨_, h⟩ := x.exists_isIso_pull_comp (fun _ : Fin (n + 1) => 0) (fun _ => 0) .id .id
  obtain ⟨_, h⟩ := h.exists_symm
  exact ⟨_, (flaggedSurfacesToFlags_cls (x.pull (fun _ => 0) .id)).trans
    (flagClass_eq.2 (GluingSystem.joined_of_iso ⟨_, h.trans (key _).choose_spec⟩))⟩

/-- **Complex structures** do not change the homology of surfaces with filling systems. -/
theorem isQuasiFullyFaithful_flaggedSurfacesToFlags {K : Type u} [Field K] [CharZero K] (d : ℤ) :
    IsQuasiFullyFaithful ((flaggedSurfacesToFlags (orientationTheory L)).chainFunctor K d) :=
  fun α β => isHomologyIso_of_thickFlags (isSmooth_orientationTheory L) (flaggedSurfacesToFlags _)
    (surjective_flaggedSurfacesToFlags _) (j := .refl _) (fun _ => Function.injective_id)
    (f := thickToFlags _ α.1 β.1) (fun _ _ => rfl) (isHomologyIso_thickToFlags K d)

end StatementNotions.OpenModuli
