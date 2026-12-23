import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OfDim.TimeReversal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.OrdinaryFieldTheory.HomClasses

/-!
# Exchanging the ends of bordisms in one direction

Reversing the time exchanges the two ends of the edges of bordisms in one direction and keeps
products with the box. So deformations moving the last end of an edge give ones moving the first.

## Main definitions

* `Canon.Bordism.exchangeEnds`: moving the first end, from moving the last.
-/

open CategoryTheory Simplicial Opposite Set

noncomputable section

namespace Canon.Bordism

open SimplicialSpace (EndLifting)

variable {d : ℕ}

/-- Reversing the time exchanges the two ends of an edge. -/
theorem reverseMap_comp_vertexMap (i : Fin 2) :
    let P := (PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)
    (reverseMap (d + 1) _ : P _⦋1⦌ ⟶ P _⦋1⦌) ≫ P.vertexMap ⦋1⦌ i =
      P.vertexMap ⦋1⦌ i.rev ≫ reverseMap (d + 1) _ :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun v ↦
    (BordismFamilyOfDim.reverse_reindex v _ (fun j _ ↦ by
      obtain rfl : j = 0 := Subsingleton.elim j 0
      show i = i.rev.rev
      exact (Fin.rev_rev i).symm) _).symm)

/-- Moving the first end of an edge, obtained from moving the last by reversing the time. -/
def exchangeEnds (L : EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 1 0) :
    EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 0 1 :=
  L.conj (reverseMap_comp_self _ _) (reverseMap_comp_self _ _) (reverseMap_comp_vertexMap 1)

/-- The exchanged deformations keep the thickenings of two embeddings if the original keep those
with the ends exchanged. -/
theorem preserves_exchangeEnds {M N : ClosedManifold d} {e₀ : M.carrier → ℕ → ℝ}
    {e₁ : N.carrier → ℕ → ℝ}
    {L : EndLifting ((PBordOfDim (d + 1) 1).segalSpaces.obj (SegalGamma.mk 1)) 1 0}
    (hL : L.Preserves (endThickenings e₁ e₀)) :
    (exchangeEnds L).Preserves (endThickenings e₀ e₁) := by
  refine EndLifting.Preserves.conj _ _ _ hL rfl rfl fun k _ z hz ↦ ?_
  revert hz
  refine Fin.forall_fin_two (p := fun k ↦ z ∈ (endThickenings e₁ e₀ k).obj _ →
    (reverseMap (d + 1) _).app _ z ∈ (endThickenings e₁ e₀ k).obj _).2 ⟨?_, ?_⟩ k <;>
    exact reverseMap_mem_productSubcomplex

end Canon.Bordism
