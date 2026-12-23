import Canon.Other.Proofs.Lemmas.Category.EndomorphismMomentMap
import Canon.Other.Proofs.Lemmas.Category.InternalEnd.Algebra

/-!
# The moment map into the internal endomorphisms given by an adjunction

A right adjoint of acting on `N` represents the internal endomorphisms of `N` by composition, so the
coend algebra maps to them by the moment map of `N`.

See more: Ben-Zvi, Brochier, Jordan, *Quantum character varieties and braided module categories*,
Section 4.

## Main results

* `Canon.InternalEnd.exists_momentMap`
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction

noncomputable section

namespace Canon.InternalEnd

universe v u u'

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {M : Type u'} [Category.{v} M] [MonoidalLeftAction A M] {N : M} {U : M ⥤ A}
  (adj : actionRight A N ⊣ U)

/-- The right adjoint of acting on `N` represents maps of `c ⊙ N` to `N`. -/
def representableBy : ((actionRight A N).op ⋙ yoneda.obj N).RepresentableBy (alg adj).X where
  homEquiv {c} := (adj.homEquiv c N).symm
  homEquiv_comp f g := adj.homEquiv_naturality_left_symm f g

theorem internalEval_representableBy : internalEval (representableBy adj) = ev adj N := by
  change (adj.homEquiv (U.obj N) N).symm (𝟙 _) = _
  rw [Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id]
  exact Category.id_comp _

/-- This representation is one by composition. -/
theorem isCompositionRep_representableBy : IsCompositionRep (representableBy adj) := by
  refine ⟨?_, ?_⟩
  · rw [internalEval_representableBy]; exact one_ev adj
  · rw [internalEval_representableBy]; exact act_ev adj N

variable [BraidedCategory A] [BraidedModuleCategory A M]

/-- The coend algebra maps to the internal endomorphisms by the moment map of `N`. -/
theorem exists_momentMap (F : CoendAlgebra A) :
    ∃ ρ : F.toMon ⟶ alg adj, IsEndomorphismMomentMap N (alg adj) F ρ ∧
      ∀ (V : A) [HasRightDual V], (F.ι V ≫ ρ.hom) ⊵ₗ N ≫ ev adj N = loopContraction N V := by
  obtain ⟨ρ, h⟩ :=
    exists_momentMap_internalEval F (representableBy adj) (isCompositionRep_representableBy adj)
  rw [internalEval_representableBy] at h
  refine ⟨ρ, ⟨representableBy adj, isCompositionRep_representableBy adj, fun V _ => ?_⟩, h⟩
  rw [internalEval_representableBy]
  exact (h V).trans (by simp [loopContraction, whiskeredLoop])

end Canon.InternalEnd

end
