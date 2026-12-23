import Canon.Lemmas.Soergel.Yified.TautologicalHomology
import Canon.Soergel.ReducedHomology

/-!
# The tautological operators on the homology at a base point

For a twisted action whose permutation is a single cycle, the operators that the corrected
homotopies induce on the homology at the base point commute with one another and have tridegree
`(2 l, 0, -2)`.

## Main results

* `Soergel.TwistedAction.basepointClass_comm`.
* `Soergel.TwistedAction.basepointClass_mem_basepointPiece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}
  (T : TwistedAction M σ) {r : Fin n} {S : Finset (Fin n)}

theorem basepointClass_comm (hS : Finset.univ.erase r ⊆ S) (hσ : ∀ i, σ.SameCycle r i) {l m : ℕ}
    (hl : 2 ≤ l) (hm : 2 ≤ m) :
    T.basepointClass r hS hσ l hl ∘ₗ T.basepointClass r hS hσ m hm =
      T.basepointClass r hS hσ m hm ∘ₗ T.basepointClass r hS hσ l hl := by
  refine (map_mul (subquotientEnd _ _) _ _).symm.trans
    ((congrArg (subquotientEnd _ _) (Subtype.ext ?_)).trans (map_mul (subquotientEnd _ _) _ _))
  refine (map_mul (centralizerQuotientEnd (hochschildX M S r)) _ _).symm.trans
    ((congrArg (centralizerQuotientEnd _) (Subtype.ext ?_)).trans
      (map_mul (centralizerQuotientEnd (hochschildX M S r)) _ _))
  exact ((T.isTwistedAction_hochschild S hS).commute_add_cycleCorrection l m).eq

theorem basepointClass_mem_basepointPiece (hS : Finset.univ.erase r ⊆ S)
    (hσ : ∀ i, σ.SameCycle r i) {l : ℕ} (hl : 2 ≤ l) {a j b : ℤ}
    {z : M.BasepointHomology S r} (hz : z ∈ M.basepointPiece S r a j b) :
    T.basepointClass r hS hσ l hl z ∈ M.basepointPiece S r (a + 2 * l) j (b - 2) := by
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨w, hw, hwv⟩ := hv
  have hker : T.basepointU hS l v.1 ∈ LinearMap.ker (basepointD M S r) := by
    rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← (T.commute_basepointU_basepointD hS hσ hl).eq,
      Module.End.mul_apply, LinearMap.mem_ker.mp v.2, map_zero]
  refine ⟨⟨_, hker⟩, ⟨T.hochschildClass S r l w,
    T.hochschildClass_mem_hochschildPiece S r l hw, ?_⟩, rfl⟩
  change _ = T.basepointU hS l v.1
  refine Eq.trans ?_ (congrArg (T.basepointU hS l) hwv)
  rfl

end TwistedAction

end Soergel
