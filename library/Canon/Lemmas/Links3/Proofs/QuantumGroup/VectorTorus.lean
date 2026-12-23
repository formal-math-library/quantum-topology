/-
The weights and Cartan elements of the vector representations of the proofs as the official ones.
-/
import Canon.Lemmas.Hopf.FRT.VectorRep.Classical
import Canon.Lemmas.Hopf.FRT.VectorStepSymmetries
import Canon.Lemmas.Links3.Lie.RootVectorMatrix
import Canon.Published3.QuantumGroup.VectorTorus

/-!
# The torus of the vector representations of types B, C and D

The proofs number the basis vectors of the vector representation from the highest weight down, and
the official notions from the lowest weight up.  Read backwards, the weights, the matrices of the
torus and the Cartan elements of the proofs are the official ones.

## Main results

* `Published3.Links.VectorTorus.weight_eq`, `torus_eq`.
* `Published3.Links.VectorTorus.rootPair_eq`, `rootPair_sub`: the root vectors.
* `Published3.Links.VectorTorus.stepK_eq`, `shortK_eq`, `longK_eq`, `forkK_eq`: the Cartan elements
  at the simple roots.
-/

open Matrix BMW BMW.Ext3

namespace Published3.Links.VectorTorus

variable {k : Type*} [Field k] {S : ClassicalSeries} {n : ℕ}

/-- The weights of the vector representation of a series with a form are the official ones, read
backwards. -/
theorem weight_eq (hS : S ≠ .A) (x : Fin (S.dim n)) :
    QuantumGroup.VectorRep.weight n x = vectorWeight S n x.rev := by
  ext a
  have := x.isLt
  simp only [QuantumGroup.VectorRep.weight, vectorWeight, ClassicalSeries.vectorWeight, Fin.rev_rev,
    Fin.val_rev, ne_eq, hS, not_false_eq_true, true_and]
  congr 1 <;> split_ifs <;> first | rfl | omega

/-- The matrices of the torus are the official ones, read backwards. -/
theorem torus_eq (hS : S ≠ .A) (p : kˣ) (γ : Fin n → ℤ) :
    QuantumGroup.VectorRep.torus (N := S.dim n) p γ =
      (vectorTorus S n p γ).submatrix Fin.rev Fin.rev := by
  rw [vectorTorus, submatrix_diagonal _ _ Fin.rev_injective]
  refine congrArg diagonal (funext fun x => ?_)
  rw [Function.comp_apply, ← weight_eq hS]
  rfl

/-- The matrix `E a b + w E b' a'` is the official root vector, in the order of the basis by
weights, for the coefficient `w` of the Lie algebra: `-1` in the orthogonal series, and `-1`, `1` or
`0` in the symplectic one. -/
theorem rootPair_eq (hS : S ≠ .A) (a b : Fin (S.dim n)) :
    QuantumGroup.VectorRep.rootPair a b (if S = .C ∧ b = a.rev then 0 else
        if S = .C ∧ ¬ ((a : ℕ) < n ↔ (b : ℕ) < n) then 1 else -1 : k) =
      (rootVectorMatrix k S n (placeByWeight S n a) (placeByWeight S n b)).submatrix
        (placeByWeight S n) (placeByWeight S n) := by
  have h : ∀ x : Fin (S.dim n), (placeByWeight S n x : ℕ) < n ↔ (x : ℕ) < n := fun x => by
    simp only [placeByWeight]
    split_ifs <;> omega
  have hi : ∀ x y : Fin (S.dim n), (placeByWeight S n x : ℕ) = placeByWeight S n y ↔ x = y :=
    fun x y => Fin.ext_iff.symm.trans (placeByWeight_injective hS n).eq_iff
  have hs : ∀ (i j x y : Fin (S.dim n)) (c : k),
      single i j c x y = if x = i ∧ y = j then c else 0 := fun i j x y c =>
    (single_apply ..).trans (if_congr (and_congr eq_comm eq_comm) rfl rfl)
  ext x y
  rw [ClassicalSeries.rootPair_eq_single, submatrix_apply, rootVectorMatrix_apply,
    Matrix.add_apply, hs, hs]
  simp only [hS, false_or, h, ← coe_placeByWeight_rev hS, hi]
  split_ifs <;> simp

/-- The matrices `E a b + w E b' a'` with two coefficients differ by a matrix unit. -/
theorem rootPair_sub {N : ℕ} (a b : Fin N) (w w' : k) :
    QuantumGroup.VectorRep.rootPair a b w - QuantumGroup.VectorRep.rootPair a b w' =
      single b.rev a.rev (w - w') := by
  rw [ClassicalSeries.rootPair_eq_single, ClassicalSeries.rootPair_eq_single,
    add_sub_add_left_eq_sub, sub_eq_iff_eq_add, ← single_add, sub_add_cancel]

/-- The vector representation grows by four when the rank grows by two. -/
theorem dim_add_two (hS : S ≠ .A) : S.dim n + 2 + 2 = S.dim (n + 2) := by
  rcases S with _ | ⟨_ | _⟩ | _
  · exact absurd rfl hS
  all_goals simp only [ClassicalSeries.dim]; ring

variable {ι : Type} [DecidableEq ι]

/-- The places in the basis of rank `n + 2`, numbered from the lowest weight up, of the basis
vectors of rank `n` and of two more pairs around them. -/
def place (hS : S ≠ .A) (e : ι ≃ Fin (S.dim n)) : Ext3 (Ext3 ι) ≃ Fin (S.dim (n + 2)) :=
  ((congrEquiv ((congrEquiv e).trans (equivFin _))).trans (equivFin _)).trans
    ((finCongr (dim_add_two hS)).trans Fin.revPerm)

/-- The Cartan element of a step is the official one at the simple root `ε 0 - ε 1`. -/
theorem stepK_eq (hS : S ≠ .A) (e : ι ≃ Fin (S.dim n)) (p : kˣ) :
    diagonal (stepK (p : k)) =
      (vectorTorus S (n + 2) p (Pi.single 0 1 - Pi.single 1 1)).submatrix (place hS e)
        (place hS e) := by
  rw [vectorTorus, submatrix_diagonal _ _ (place hS e).injective]
  refine congrArg diagonal (funext fun x => ?_)
  have hN := dim_add_two (n := n) hS
  rw [Function.comp_apply, sub_dotProduct, single_one_dotProduct, single_one_dotProduct]
  simp only [vectorWeight, ClassicalSeries.vectorWeight, place, Equiv.trans_apply,
    Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev, finCongr_apply, Fin.val_cast, ne_eq, hS,
    not_false_eq_true, true_and]
  rcases x with _ | (_ | x | _) | _ <;>
    simp [stepK, congrEquiv, equivFin_lo, equivFin_mid, equivFin_hi, ← hN]
  have := (e x).isLt
  rw [if_neg (by omega), if_neg (by omega)]
  simp

/-- The Cartan element of the short root of type B is the official one at the simple root `ε 0` of
`so 3`. -/
theorem shortK_eq (p : kˣ) : vectorTorus .B 1 p ![1] =
    diagonal (![shortK (p : k) hi, shortK (p : k) (mid ()), shortK (p : k) lo] : Fin 3 → k) := by
  have h : (fun a : Fin 3 => ![1] ⬝ᵥ vectorWeight .B 1 a) = ![-1, 0, 1] := by decide
  refine congrArg diagonal (funext fun a : Fin 3 => ?_)
  rw [show ![1] ⬝ᵥ vectorWeight .B 1 a = _ from congrFun h a]
  fin_cases a <;> simp [shortK]

/-- The Cartan element of the long root of type C is the official one at the simple root `2 ε 0` of
`sp 2`. -/
theorem longK_eq (p : kˣ) : vectorTorus .C 1 p ![2] =
    diagonal (![longK (p : k) hi, longK (p : k) lo] : Fin 2 → k) := by
  have h : (fun a : Fin 2 => ![2] ⬝ᵥ vectorWeight .C 1 a) = ![-2, 2] := by decide
  refine congrArg diagonal (funext fun a : Fin 2 => ?_)
  rw [show ![2] ⬝ᵥ vectorWeight .C 1 a = _ from congrFun h a]
  fin_cases a <;> simp [longK]

/-- The Cartan element of the fork of type D is the official one at the simple root `ε 0 + ε 1` of
`so 4`. -/
theorem forkK_eq (p : kˣ) : vectorTorus .D 2 p ![1, 1] =
    diagonal (![forkK (p : k) hi, forkK (p : k) (mid hi), forkK (p : k) (mid lo),
      forkK (p : k) lo] : Fin 4 → k) := by
  have h : (fun a : Fin 4 => ![1, 1] ⬝ᵥ vectorWeight .D 2 a) = ![-1, -1, 1, 1] := by decide
  refine congrArg diagonal (funext fun a : Fin 4 => ?_)
  rw [show ![1, 1] ⬝ᵥ vectorWeight .D 2 a = _ from congrFun h a]
  fin_cases a <;> simp [forkK]

end Published3.Links.VectorTorus
