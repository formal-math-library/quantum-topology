import Canon.Lemmas.Links3.QuantumGroup.WordCoordinates
import Canon.Lemmas.SLnSkein.VertexChain
import Canon.Published3.QuantumGroup.AntisymmetricTensors

/-!
# The `q`-antisymmetric tensors: two versions that agree

A proof in the library considers families of scalars, indexed by the words of length `k` in `n`
letters, on which the crossing of any two neighbours acts by `-v⁻² q⁻¹`, with `q = v ^ (2 n)`.  They
are the coordinates of the official `q`-antisymmetric tensors of degree `k`: the crossing is `v⁻²`
times Jimbo's R-matrix composed with the flip.
-/

open scoped TensorProduct

open Published3.WordCoordinates SLnSkein

namespace Published3.Links.AntisymmetricTensors

variable {R : Type*} [CommRing R] {n k : ℕ}

/-- The coordinates of a tensor that is written as a combination of the tensors of the words. -/
theorem repr_sum (φ : (Fin k → Fin n) → R) (w : Fin k → Fin n) :
    (wordBasis R n k).repr
      (∑ w, φ w • PiTensorProduct.tprod R fun j => (Pi.single (w j) 1 : Fin n → R)) w = φ w := by
  have h : (∑ w, φ w • PiTensorProduct.tprod R fun j => (Pi.single (w j) 1 : Fin n → R)) =
      (wordBasis R n k).equivFun.symm φ := by
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [wordBasis, Basis.piTensorProduct_apply]
    simp
  rw [h, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The two versions of the `q`-antisymmetric tensors agree. -/
theorem isEigenWord_iff (v : Rˣ) (φ : (Fin k → Fin n) → R) :
    IsEigenWord v φ ↔
      ∑ w, φ w • PiTensorProduct.tprod R (fun j => (Pi.single (w j) 1 : Fin n → R)) ∈
        qAntisymmetricTensors (qParam n v) n k := by
  have hφ := repr_sum φ
  set t := ∑ w, φ w • PiTensorProduct.tprod R fun j => (Pi.single (w j) 1 : Fin n → R)
  let T (i : Fin (k - 1)) : Module.End R (⨂[R]^k (Fin n → R)) :=
    TensorPower.adjacentOperator R (Fin n → R) k i (QuantumGroup.jimboRMatrix (qParam n v) n) +
      (((qParam n v)⁻¹ : Rˣ) : R) • LinearMap.id
  have key (i : Fin (k - 1)) (w : Fin k → Fin n) :
      posSwap v (w (left i)) (w (right i)) * φ (w ∘ Equiv.swap (left i) (right i)) +
          posStay v (w (left i)) (w (right i)) * φ w + ↑(v⁻¹ ^ 2) * ↑(qParam n v)⁻¹ * φ w =
        ↑(v⁻¹ ^ 2) * (wordBasis R n k).repr (T i t) w := by
    rw [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_adjacentOperator,
      LinearMap.smul_apply, map_smul, Finsupp.smul_apply, LinearMap.id_apply, hφ, hφ, posSwap,
      posStay, smul_eq_mul]
    by_cases h : w (left i) = w (right i)
    · have hw : w ∘ Equiv.swap (left i) (right i) = w := by
        funext j
        rw [Function.comp_apply, Equiv.swap_apply_def]
        split_ifs with h1 h2
        exacts [h1 ▸ h.symm, h2 ▸ h, rfl]
      rw [hw, if_pos h, if_pos h, if_neg h.not_gt]
      ring
    · rw [if_neg h, if_neg h]
      split_ifs <;> ring
  have hT (i : Fin (k - 1)) : T i t = 0 ↔ ∀ w,
      posSwap v (w (left i)) (w (right i)) * φ (w ∘ Equiv.swap (left i) (right i)) +
        posStay v (w (left i)) (w (right i)) * φ w + ↑(v⁻¹ ^ 2) * ↑(qParam n v)⁻¹ * φ w = 0 := by
    rw [← (wordBasis R n k).repr.map_eq_zero_iff, Finsupp.ext_iff]
    exact forall_congr' fun w => by rw [key, Units.mul_right_eq_zero, Finsupp.zero_apply]
  rw [qAntisymmetricTensors, Submodule.mem_iInf]
  refine ⟨fun h i => (hT i).2 fun w => ?_, fun h i j hij w => ?_⟩
  · linear_combination h (left i) (right i) rfl w
  · have hi : (i : ℕ) < k - 1 := by omega
    have h' := (hT ⟨i, hi⟩).1 (h ⟨i, hi⟩) w
    rw [show left ⟨i, hi⟩ = i from rfl, show right ⟨i, hi⟩ = j from Fin.ext hij.symm] at h'
    linear_combination h'

end Published3.Links.AntisymmetricTensors
