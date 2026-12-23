/-
The determinant vector of the proofs is a multiple of the quantum determinant.
-/
import Canon.Lemmas.KazhdanWenzl.DetLine
import Canon.Lemmas.Links3.Proofs.QuantumGroup.WordComodule
import Canon.Published3.QuantumGroup.VectorComodule

/-!
# The determinant vector

`QuantumGroup.OqSL.detIn` maps the unit to the comodule of the words of length `n`, which is the
tensor power `V^{⊗n}` of the vector comodule.  It is the published quantum determinant, divided by
the value of the sign functional on it.

## Main results

* `Published3.Links.WordComodule.tensorPowIso_single`: the words are the basis of the tensor power.
* `Published3.Links.WordComodule.detIn_tensorPowIso`: the comparison.
-/

open CategoryTheory QuantumGroup QuantumGroup.OqSL

universe u

namespace Published3.Links.WordComodule

variable {k : Type u} [Field k] (q : kˣ) {n : ℕ}

/-- The isomorphism with the tensor power takes a word to the tensor product of the basis vectors of
its letters. -/
theorem tensorPowIso_single : ∀ (m : ℕ) (J : Fin m → Fin n),
    FDComod.Hom.toLinearMap (tensorPowIso q n m).hom (Finsupp.single J 1) =
      VectorRMatrix.word q m J
  | 0, J => by
    obtain rfl := Subsingleton.elim default J
    exact Finsupp.single_eq_same
  | m + 1, J => by
    rw [← Fin.cons_self_tail J, tensorPowIso_cons, tensorPowIso_single]
    rfl

/-- **The determinant vector** of the proofs is the quantum determinant, divided by the value of the
sign functional on it. -/
theorem detIn_tensorPowIso : detIn q n ≫ (tensorPowIso q n n).hom =
    (FRT.signFn q n (FRT.signVec q n))⁻¹ • VectorComodule.determinant q n := by
  have h : FRT.signVec q n = ∑ σ : Equiv.Perm (Fin n),
      (-((q⁻¹ : kˣ) : k)) ^ inversions σ • Finsupp.single (σ : Fin n → Fin n) (1 : k) := by
    rw [← Finsupp.univ_sum_single (FRT.signVec q n), ← sum_perm_eq_sum_fun]
    · simp [FRT.signVec_apply, FRT.signCoeff_perm]
    · intro I hI
      rw [FRT.signVec_apply, FRT.signCoeff_of_not_injective q hI, Finsupp.single_zero]
  refine FDComod.hom_ext (LinearMap.ext_ring ?_)
  rw [FDComod.toLinearMap_comp, LinearMap.comp_apply, toLinearMap_detIn, one_div, map_smul]
  refine congrArg (_ • ·) (Eq.trans ?_ (VectorComodule.toLinearMap_determinant q n).symm)
  simp only [h, map_sum, map_smul]
  exact Finset.sum_congr rfl fun σ _ => congrArg _ (tensorPowIso_single q n σ)

end Published3.Links.WordComodule
