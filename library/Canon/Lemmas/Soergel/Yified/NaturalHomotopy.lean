import Canon.Lemmas.Soergel.Yified.Strict

/-!
# Homotopies between operators on the homology for labelled strands

An endomorphism `h` of a complex with `d h + h d = a - b` that anticommutes with all the
homotopies `ξ` shows that `a` and `b` act alike on the homology for labelled strands.

## Main results

* `Soergel.TwistedAction.act_hochschildEnd_eq_of_homotopy`.
-/

open TensorProduct

noncomputable section

namespace Soergel

attribute [local instance] polyTensorAddCommGroup

variable {k : Type} [CommRing k] {n : ℕ} {ι : Type}

/-- The anticommutator of `d + ∑ y ξ` with an operator on the coefficients. -/
theorem extensionDifferential_add_anticomm {κ V : Type} [Fintype κ] [AddCommGroup V] [Module k V]
    (c : κ → ι) {d h g : Module.End k V} {ξ : κ → Module.End k V}
    (hd : g = d * h + h * d) (hξ : ∀ i, ξ i * h + h * ξ i = 0) :
    scalarEnd ι g = extensionDifferential c d ξ * scalarEnd ι h +
      scalarEnd ι h * extensionDifferential c d ξ := by
  have hc : ∀ i, coeffMulX V (c i) * scalarEnd ι (ξ i) * scalarEnd ι h +
      scalarEnd ι h * (coeffMulX V (c i) * scalarEnd ι (ξ i)) = 0 := fun i => by
    have hi : scalarEnd ι h * coeffMulX V (c i) = coeffMulX V (c i) * scalarEnd ι h :=
      (commute_coeffEnd_scalarEnd _ h).eq.symm
    rw [← mul_assoc (scalarEnd ι h), hi, mul_assoc, mul_assoc, ← mul_add, ← map_mul, ← map_mul,
      ← map_add, hξ, map_zero, mul_zero]
  rw [extensionDifferential, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, hd, map_add,
    map_mul, map_mul, add_add_add_comm, ← Finset.sum_add_distrib,
    Finset.sum_eq_zero fun i _ => hc i, add_zero]

namespace TwistedAction

open BimoduleComplex

variable {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- An endomorphism that anticommutes with every `ξ` and bounds `a - b` shows that `a` and `b`
act alike. -/
theorem act_hochschildEnd_eq_of_homotopy (T : TwistedAction M σ) (lab : Fin n → ι)
    {a b h : M.biCentralizer} (hd : a.1 - b.1 = (M.d : Module.End k M.carrier) * h.1 + h.1 * M.d)
    (hξ : ∀ i, T.ξ i * h.1 + h.1 * T.ξ i = 0)
    (ha : Commute (T.labelledD lab) (scalarEnd ι (M.hochschildEnd Finset.univ a)))
    (hb : Commute (T.labelledD lab) (scalarEnd ι (M.hochschildEnd Finset.univ b))) :
    OperatorHomology.act _ ha = OperatorHomology.act _ hb := by
  refine OperatorHomology.act_eq_of_homotopy ha hb
    (scalarEnd ι (M.hochschildEnd Finset.univ h)) (scalarEnd ι (M.hochschildEnd Finset.univ h))
    ?_
  refine (map_sub (scalarEnd ι) _ _).symm.trans (extensionDifferential_add_anticomm lab ?_ ?_)
  · rw [← map_sub, hochschildDifferential, ← map_mul, ← map_mul, ← map_add]
    exact congrArg _ (Subtype.ext hd)
  · intro i
    rw [hochschildXi, ← map_mul, ← map_mul, ← map_add]
    exact (congrArg _ (Subtype.ext (hξ i))).trans (map_zero _)

end TwistedAction

end Soergel
