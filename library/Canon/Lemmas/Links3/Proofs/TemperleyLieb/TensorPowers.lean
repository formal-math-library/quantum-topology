import Canon.Lemmas.Links3.Proofs.TemperleyLieb.Algebra
import Canon.Lemmas.Links3.TemperleyLieb.TensorMap
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RobertsDouble.NaturalPowers

/-!
# The Temperley–Lieb category on tensor powers, twice

`Canon.NaturalPowers.powerHom` turns the morphisms of the Temperley–Lieb category into morphisms
between the tensor powers of the natural module of quantum `sl₂`.  In the bases of pure tensors
these have the official matrices `Published3.TemperleyLieb.tensorMatrix` of diagrams, for the form
with the matrix `0, 1; -ζ⁻¹, 0`.

## Main results

* `Published3.Links.TensorPowers.weightMatrix_toMatching`: the matrices of diagrams agree, for every
  nondegenerate form.
* `Published3.Links.TensorPowers.equivFun_linMap_powerHom`: the maps agree.
-/

noncomputable section

open CategoryTheory TemperleyLiebB Sum
open Canon.PlanarMatching (weightMatrix pointFactor arcWeight)
open Published3.TemperleyLieb

namespace Published3.Links.TensorPowers

section Matrices

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (E : GL ι R) {m n : ℕ}

/-- **The matrices of diagrams agree**: the matrix of a planar matching for the form `E` of the caps
and the form `E⁻¹` of the cups is the official one, transposed. -/
theorem weightMatrix_toMatching (D : Diagram m n) (s : Fin m → ι) (t : Fin n → ι) :
    weightMatrix (fun x y => E⁻¹ x y) (fun x y => E x y) (Diagram.toMatching D) s t =
      tensorMatrix E D t s := by
  rw [Canon.PlanarMatching.weightMatrix_apply, tensorMatrix]
  by_cases h : ∃ i j, D.1 (inl i) = inr j ∧ s i ≠ t j
  · obtain ⟨i, j, hD, hne⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ (inl i)),
      Finset.prod_eq_zero (Finset.mem_univ (inl i))]
    · rw [hD, arcFactor, if_neg hne]
    · rw [Diagram.toMatching_partner, hD, pointFactor, if_pos (by simp; omega)]
      exact if_neg hne
  push Not at h
  have hinv := D.2.1
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Diagram.toMatching_partner]
    rcases hD : D.1 (inl i) with i' | j
    · simp [pointFactor, arcWeight, arcFactor]
    · rw [arcFactor, if_pos (h i j hD), pointFactor, if_pos (by simp; omega)]
      exact if_pos (h i j hD)
  · let τ : Fin n → Fin n := fun j => Sum.elim (fun _ => j) id (D.1 (inr j))
    have hτ : Function.Involutive τ := fun j => by
      rcases hD : D.1 (inr j) with i | j'
      · simp [τ, hD]
      · have h' : D.1 (inr j') = inr j := hD ▸ hinv _
        simp [τ, hD, h']
    refine Fintype.prod_equiv (hτ.toPerm τ) _ _ fun j => ?_
    rw [Function.Involutive.coe_toPerm, Diagram.toMatching_partner]
    rcases hD : D.1 (inr j) with i | j'
    · have h' : D.1 (inl i) = inr j := hD ▸ hinv _
      have hj : τ j = j := by simp [τ, hD]
      rw [hj, hD, arcFactor, if_pos (h i j h'), pointFactor, if_neg (by simp; omega)]
    · have h' : D.1 (inr j') = inr j := hD ▸ hinv _
      have hj : τ j = j' := by simp [τ, hD]
      have hlt : m + (n - 1 - (j : ℕ)) < m + (n - 1 - (j' : ℕ)) ↔ j' < j := by
        rw [Fin.lt_def]
        omega
      rw [hj, h', arcFactor, pointFactor, Canon.PlanarMatching.boundaryPosition_inr,
        Canon.PlanarMatching.boundaryPosition_inr]
      exact if_congr hlt rfl rfl

/-- **The matrices of morphisms agree**, for the loop value of the form. -/
theorem weightMap_homEquiv (f : Diagram m n →₀ R) :
    Canon.TL.weightMap (fun x y => E⁻¹ x y) (fun x y => E x y) (TemperleyLieb.homEquiv _ m n f) =
      (LinearMap.toMatrix' (tensorMap E f)).transpose := by
  let L : (Diagram m n →₀ R) →ₗ[R] Matrix (Fin m → ι) (Fin n → ι) R :=
    Canon.TL.weightMap (fun x y => E⁻¹ x y) (fun x y => E x y) ∘ₗ
      (TemperleyLieb.homEquiv _ m n).toLinearMap
  let L' : (Diagram m n →₀ R) →ₗ[R] Matrix (Fin m → ι) (Fin n → ι) R :=
    (Matrix.transposeLinearEquiv _ _ R R).toLinearMap ∘ₗ LinearMap.toMatrix'.toLinearMap ∘ₗ
      tensorMap E
  suffices h : L = L' from LinearMap.congr_fun h f
  refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring (Matrix.ext fun s t => ?_)
  have h : L (Finsupp.single D 1) = weightMatrix (fun x y => E⁻¹ x y) (fun x y => E x y)
      (Diagram.toMatching D) :=
    (congrArg _ (TemperleyLieb.homEquiv_diagram _ D)).trans (Canon.TL.weightMap_diagram _ _ _)
  have h' : L' (Finsupp.single D 1) = (tensorMatrix E D).transpose := by
    simp [L', tensorMap_single]
  exact (congrFun₂ h s t).trans ((weightMatrix_toMatching E D s t).trans (congrFun₂ h' s t).symm)

end Matrices

section Powers

variable {k : Type} [Field k] [CharZero k] (ζ : kˣ)

open Canon.NaturalPowers

/-- The form of the cap on the natural module, with the form of the cup as its inverse. -/
def capUnit : GL (Fin 2) k where
  val := Matrix.of (capForm ζ)
  inv := Matrix.of (cupForm ζ)
  val_inv := by
    ext x y
    exact ((isSnakePair ζ).bottom x y).trans (Matrix.one_apply ..).symm
  inv_val := by
    ext x y
    exact ((isSnakePair ζ).top x y).trans (Matrix.one_apply ..).symm

omit [CharZero k] in
/-- The loop values agree. -/
theorem loopValue_capUnit : loopValue (capUnit ζ) = loop ζ :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **The maps agree.**  In the bases of pure tensors the morphism of tensor powers of the natural
module that the proofs attach to a Temperley–Lieb morphism is the combination of the maps with the
official matrices of diagrams. -/
theorem equivFun_linMap_powerHom {m n : ℕ} (f : TLCat.obj k (loop ζ) m ⟶ TLCat.obj k (loop ζ) n)
    (v : (power ζ m).obj) :
    (powerBasis ζ n).equivFun
        (linMap ζ (powerHom ζ (TemperleyLieb.homEquiv (loop ζ) m n f)) v) =
      tensorMap (m := m) (n := n) (capUnit ζ) f ((powerBasis ζ m).equivFun v) := by
  have h : LinearMap.toMatrix (powerBasis ζ m) (powerBasis ζ n)
      (linMap ζ (powerHom ζ (TemperleyLieb.homEquiv (loop ζ) m n f))) =
        LinearMap.toMatrix' (tensorMap (m := m) (n := n) (capUnit ζ) f) :=
    Matrix.transpose_injective ((powerMatrix_powerHom ζ _).trans (weightMap_homEquiv (capUnit ζ) f))
  refine (LinearMap.toMatrix_mulVec_repr (powerBasis ζ m) (powerBasis ζ n) _ v).symm.trans ?_
  rw [h]
  exact LinearMap.toMatrix'_mulVec _ _

end Powers

end Published3.Links.TensorPowers
