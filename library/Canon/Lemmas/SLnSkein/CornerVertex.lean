/-
Vertices at a wall move across a corner.
-/
import Canon.Lemmas.QuantumMatrix.DetCentral
import Canon.Lemmas.SLnSkein.CornerTransport
import Canon.Lemmas.SLnSkein.VertexMorphism

/-!
# Vertices move across a corner

If the values of the arcs of one direction at a corner form a quantum matrix of quantum
determinant `1`, a sink of strands of this direction moves across the corner.  The values with the
two directions exchanged are again the values at a corner.

## Main results

* `SLnSkein.IsCorner.not`: the directions may be exchanged.
* `SLnSkein.isEquivariant_vertexInMat`: a vertex moves across the corner.
-/

open CategoryTheory MonoidalCategory
open QuantumGroup (IsQMatrix qdet inversions)
open QuantumGroup.FRT (signCoeff)

noncomputable section

universe u w

namespace SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} {B : Type w} [Ring B] [Algebra R B] {v : Rˣ}
  {T : Bool → Fin n → Fin n → B}

/-- The values with the directions exchanged are the values at a corner. -/
theorem IsCorner.not (hT : IsCorner v T) (h : IsQMatrix (qParam n v)⁻¹ (T false)) :
    IsCorner v fun x => T !x where
  isQMatrix := h
  cup a b := by
    have e := (RMat.sum_tensorObj _).symm.trans
      ((hT.isEquivariant_cupMat false PUnit.unit (a, b)).trans (RMat.sum_unitObj _))
    simp only [cupMat, wordTransport, Bool.not_false, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at e
    refine Eq.trans ?_ (e.trans ?_)
    · rfl
    · split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
  cap a b := by
    have e := (RMat.sum_unitObj _).symm.trans
      ((hT.isEquivariant_capMat false (a, b) PUnit.unit).trans (RMat.sum_tensorObj _))
    simp only [capMat, wordTransport, Bool.not_false, ite_smul, zero_smul] at e
    rw [Finset.sum_comm] at e
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at e
    refine Eq.trans ?_ (e.symm.trans ?_)
    · rfl
    · split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]

omit [Algebra R B] in
/-- A word crosses the corner with the product of the entries, the last letter first. -/
theorem wordTransport_genPow (x : Bool) : ∀ (k : ℕ) (p q),
    wordTransport v T (genPow x k) p q = (List.ofFn fun i : Fin k =>
      T x (powStates (R := R) v x k p i.rev) (powStates (R := R) v x k q i.rev)).prod
  | 0, _, _ => rfl
  | k + 1, p, q => by
    rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton,
      wordTransport_tensor, wordTransport_genPow x k]
    simp only [Fin.rev_castSucc, Fin.rev_last, wordTransport]
    rfl

/-- A quantum matrix is alternating in the rows, the products taken in the reverse order. -/
theorem sum_signCoeff_prod_rev {q : Rˣ} {X : Fin n → Fin n → B} (h : IsQMatrix q⁻¹ X)
    (f : Fin n → Fin n) :
    ∑ g, (signCoeff q g : R) • (List.ofFn fun i => X (f i.rev) (g i.rev)).prod =
      (signCoeff q f : R) • qdet q⁻¹ X := by
  classical
  have hq : (-(↑q⁻¹ : R)) * (-(q : R)) = 1 := by simp
  have key : ∀ τ : Equiv.Perm (Fin n), (-(↑q⁻¹ : R)) ^ inversions τ =
      (-(↑q⁻¹ : R)) ^ inversions (Fin.rev : Fin n → Fin n) * (-(q : R)) ^ inversions (fun a => τ a.rev) := fun τ => by
    rw [← QuantumGroup.inversions_comp_rev_add τ, pow_add, mul_right_comm, ← mul_pow, hq,
      one_pow, one_mul]
  have hs := h.transpose.sum_perm_prod_col fun i => f i.rev
  rw [QuantumGroup.qdet_transpose h] at hs
  simp only [inv_inv] at hs
  calc _ = ∑ σ : Equiv.Perm (Fin n),
        (signCoeff q σ : R) • (List.ofFn fun i => X (f i.rev) (σ i.rev)).prod :=
      (QuantumGroup.sum_perm_eq_sum_fun _ fun g hg => by
        rw [QuantumGroup.FRT.signCoeff_of_not_injective q hg, zero_smul]).symm
    _ = (-(↑q⁻¹ : R)) ^ inversions (Fin.rev : Fin n → Fin n) • ∑ σ : Equiv.Perm (Fin n),
        (-(q : R)) ^ inversions σ • (List.ofFn fun i => X (f i.rev) (σ i)).prod := by
      rw [Finset.smul_sum]
      refine Fintype.sum_equiv (Equiv.mulRight (Fin.revPerm : Equiv.Perm (Fin n))) _ _ fun σ => ?_
      rw [QuantumGroup.FRT.signCoeff_perm, key, mul_smul]
      rfl
    _ = _ := by
      rw [hs]
      by_cases hf : Function.Injective f
      · rw [if_pos (show Function.Injective fun i : Fin n => f i.rev from hf.comp Fin.rev_injective), QuantumGroup.FRT.signCoeff_of_injective q hf,
          smul_smul]
        have e := key (Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf))
        rw [show (⇑(Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf))) = f from rfl] at e
        rw [e]
      · rw [if_neg fun h' => hf (by simpa [Function.comp_def] using h'.comp Fin.rev_injective),
          QuantumGroup.FRT.signCoeff_of_not_injective q hf, smul_zero, zero_smul]

/-- **A vertex moves across the corner.** -/
theorem isEquivariant_vertexInMat {x : Bool} (h : IsQMatrix (qParam n v)⁻¹ (T x))
    (hd : qdet (qParam n v)⁻¹ (T x) = 1) :
    IsEquivariant v T (u := genPow x n) (w := .unit) (vertexInMat v x) := by
  intro p q
  refine (RMat.sum_unitObj _).trans ?_
  simp only [vertexInMat, wordTransport_genPow]
  rw [sum_powStates v x fun g => (vertexIn v g : R) •
    (List.ofFn fun i : Fin n => T x (powStates v x n p i.rev) (g i.rev)).prod]
  simp only [vertexIn, vertexOut, mul_smul, ← Finset.smul_sum]
  rw [sum_signCoeff_prod_rev h, hd]
  rfl

end SLnSkein
