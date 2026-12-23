import Canon.BraidRep.Basic
import Canon.Lemmas.KazhdanWenzl.WordComodule

/-!
# Word comodules are tensor powers

The comodule of the words of length `m` in `n` letters over the quantised coordinate ring of
`SL_n` is the `m`-th tensor power of the vector comodule. The word `J` goes to the tensor product of
the basis vectors of its letters.

## Main definitions and results

* `Published3.Links.WordComodule.tensorPowIso`: the isomorphism with the tensor power.
* `Published3.Links.WordComodule.tensorPowIso_cons`: its value on words.
* `Published3.Links.WordComodule.coact_tensorPow`: the coactions agree.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.OqSL
open scoped TensorProduct

universe u

namespace Published3.Links.WordComodule

variable {k : Type u} [Field k] (q : kˣ) (n m : ℕ)

/-- The first letter of a word split off. -/
def consEquiv : ((Fin (m + 1) → Fin n) →₀ k) ≃ₗ[k] (Fin n → k) ⊗[k] ((Fin m → Fin n) →₀ k) :=
  (Finsupp.domLCongr (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).symm).trans
    ((finsuppTensorFinsupp' k (Fin n) (Fin m → Fin n)).symm.trans
      (TensorProduct.congr (Finsupp.linearEquivFunOnFinite k k (Fin n)) (LinearEquiv.refl k _)))

variable {n m} in
/-- The word `iJ` goes to the product of the basis vector of `i` and the word `J`. -/
theorem consEquiv_single (i : Fin n) (J : Fin m → Fin n) :
    consEquiv n m (Finsupp.single (Fin.cons i J : Fin (m + 1) → Fin n) (1 : k)) =
      Pi.single i 1 ⊗ₜ[k] Finsupp.single J 1 := by
  classical
  simp [consEquiv, Fin.consEquiv, finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]

/-- The comodule of words of length `m + 1` is the product of the vector comodule and the comodule
of words of length `m`. -/
def consIso : wordComodule q n (m + 1) ≅ vectorComodule q n ⊗ wordComodule q n m :=
  FDComod.isoOfLinearEquiv (M := wordComodule q n (m + 1))
    (N := FDComod.tensorObj (vectorComodule q n) (wordComodule q n m)) (consEquiv n m) (by
    refine Finsupp.lhom_ext' fun L => LinearMap.ext_ring ?_
    obtain ⟨⟨l, L⟩, rfl⟩ := (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).surjective L
    have hL : (Fin.consEquiv fun _ : Fin (m + 1) => Fin n) (l, L) = Fin.cons l L := rfl
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearEquiv.coe_coe,
      wordCoact_single, map_sum, LinearMap.rTensor_tmul, hL, consEquiv_single]
    have h := FDComod.tensorCoact_tmul (vectorComodule q n) (wordComodule q n m)
      (Pi.single l 1) (Finsupp.single L 1)
    rw [h, wordComodule_coact, vectorComodule_coact, wordCoact_single, vectorCoact_single,
      TensorProduct.sum_tmul, map_sum]
    simp only [TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Fin n).sum_comp
      (fun x => consEquiv n m (Finsupp.single x 1) ⊗ₜ[k] mono q n x (Fin.cons l L)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun K _ => ?_
    have hK : (Fin.consEquiv fun _ : Fin (m + 1) => Fin n) (i, K) = Fin.cons i K := rfl
    rw [hK, consEquiv_single, mono_cons])

/-- **The comodule of words of length `m` is the `m`-th tensor power** of the vector comodule. -/
def tensorPowIso : ∀ m : ℕ, wordComodule q n m ≅ BraidRep.tensorPow (vectorComodule q n) m
  | 0 => wordZeroIso q n
  | m + 1 => consIso q n m ≪≫ whiskerLeftIso (vectorComodule q n) (tensorPowIso m)

variable {n m} in
/-- The isomorphism takes a word to the tensor product of the basis vectors of its letters. -/
theorem tensorPowIso_cons (i : Fin n) (J : Fin m → Fin n) :
    FDComod.Hom.toLinearMap (tensorPowIso q n (m + 1)).hom (Finsupp.single (Fin.cons i J) 1) =
      (Pi.single i 1 : Fin n → k) ⊗ₜ[k]
        FDComod.Hom.toLinearMap (tensorPowIso q n m).hom (Finsupp.single J 1) := by
  change TensorProduct.map LinearMap.id (FDComod.Hom.toLinearMap (tensorPowIso q n m).hom)
    (consEquiv n m (Finsupp.single (Fin.cons i J) 1)) = _
  rw [consEquiv_single, TensorProduct.map_tmul, LinearMap.id_apply]

/-- **The coactions agree**: the coaction on words is that of the tensor power. -/
theorem coact_tensorPow :
    (BraidRep.tensorPow (vectorComodule q n) m).coact ∘ₗ
        FDComod.Hom.toLinearMap (tensorPowIso q n m).hom =
      (FDComod.Hom.toLinearMap (tensorPowIso q n m).hom).rTensor _ ∘ₗ wordCoact q n m :=
  (FDComod.mem_homSubmodule _).1 (tensorPowIso q n m).hom.2

end Published3.Links.WordComodule
