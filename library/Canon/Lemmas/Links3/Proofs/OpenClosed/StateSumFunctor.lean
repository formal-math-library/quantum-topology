import Canon.Lemmas.Links3.Proofs.OpenClosed.StateSumEval

/-!
# The state sum functor is the theory of a knowledgeable Frobenius algebra

The functor of the state sums of a knowledgeable Frobenius algebra is the official open-closed
theory of the algebra, as a monoidal functor.

## Main results

* `Published3.Links.StateSumFunctor.exists_iso`
-/

open CategoryTheory Published3.KnowledgeableFrobenius Published3.Links.StateSumEval

universe v u

namespace Published3.Links.StateSumFunctor

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (K : KnowledgeableFrobenius V)

/-- **The state sum functor** of a knowledgeable Frobenius algebra is the official theory of the
algebra: the two have the same state spaces, and the identity of these is a monoidal natural
isomorphism. -/
theorem exists_iso : ∃ θ : (theory K).toFunctor ≅ OpenClosedWord.stateSumFunctor K,
    NatTrans.IsMonoidal θ.hom ∧ ∀ l, θ.hom.app l = eqToHom (states_eq K l.seq) := by
  obtain ⟨θ, hA, hC⟩ := exists_iso_theory K
  exact ⟨⟨θ.hom.hom, θ.inv.hom, congrArg BraidedFunctor.Hom.hom θ.hom_inv_id,
    congrArg BraidedFunctor.Hom.hom θ.inv_hom_id⟩, θ.hom.isMonoidal,
    fun l => app_eq K hA hC l.seq⟩

end Published3.Links.StateSumFunctor
