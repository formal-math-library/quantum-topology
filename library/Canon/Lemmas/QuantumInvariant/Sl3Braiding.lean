/-
The braiding of the vector module of quantum `sl₃`, reduced to the R-matrix of its matrix data.
-/
import Canon.QuantumInvariant.RMatrixBraiding
import Canon.Lemmas.QuantumInvariant.Sl2Braiding
import Canon.Lemmas.QuantumInvariant.Sl3Module
import Canon.Lemmas.QuantumGroup.WeightData
import Canon.Lemmas.QuantumGroup.DividedPower

/-!
# The braiding of the vector module of quantum `sl₃`

The vector module `QuantumInvariant.vectorRep s hs` of the quantum group of the Cartan datum `A₂`
is given by matrices in a basis of weight vectors.  When `v = s ^ 3` is not a root of unity,

* its weight projections are the coordinate projections `QuantumGroup.WeightData.nat3W`
  (`QuantumGroup.weightProj_vectorRep`);
* the divided powers of its generators are the matrices `nat3E`, `nat3F`
  (`QuantumGroup.vectorRep_dividedPower_E`, `QuantumGroup.vectorRep_dividedPower_F`);
* so its braiding along a longest reduced word is the R-matrix of these data, after the flip
  (`QuantumGroup.braiding_vectorRep_eq`).

Two lemmas on products with a matrix of the tensor square that is a diagonal matrix plus a
multiple of the flip (`QuantumGroup.diagSwap_mul_apply`, `QuantumGroup.mul_diagSwap_apply`) serve
to check that such a matrix commutes with the action of the generators.
-/

namespace QuantumGroup

open QuantumInvariant CartanDatum WeightData

section DiagSwap

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Left multiplication by a matrix on the tensor square that is the sum of a diagonal matrix
and of a multiple of the flip off the diagonal `p.1 = p.2`. -/
theorem diagSwap_mul_apply (D : ι × ι → K) (t : K) (M : Matrix (ι × ι) (ι × ι) K)
    (p q : ι × ι) :
    ((Matrix.of fun p q : ι × ι =>
        if p = q then D p else if p.1 = q.2 ∧ p.2 = q.1 then t else 0) * M) p q =
      D p * M p q + if p.1 = p.2 then 0 else t * M p.swap q := by
  rw [Matrix.mul_apply]
  by_cases h : p.1 = p.2
  · rw [if_pos h, add_zero, Finset.sum_eq_single p]
    · simp
    · intro x _ hx
      have h' : ¬ (p.1 = x.2 ∧ p.2 = x.1) := fun h' =>
        hx (Prod.ext (by rw [← h'.2, ← h]) (by rw [← h'.1, h]))
      simp [Ne.symm hx, h']
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  · rw [if_neg h, Finset.sum_eq_add p p.swap]
    · have hne : p ≠ p.swap := fun h' => h (congrArg Prod.fst h')
      simp [hne]
    · exact fun h' => h (congrArg Prod.fst h')
    · intro x _ hx
      have h1 : p ≠ x := Ne.symm hx.1
      have h2 : ¬ (p.1 = x.2 ∧ p.2 = x.1) := fun h' => hx.2 (Prod.ext h'.2.symm h'.1.symm)
      simp [h1, h2]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
    · intro hp
      exact absurd (Finset.mem_univ _) hp

/-- Right multiplication by a matrix on the tensor square that is the sum of a diagonal matrix
and of a multiple of the flip off the diagonal `q.1 = q.2`. -/
theorem mul_diagSwap_apply (D : ι × ι → K) (t : K) (M : Matrix (ι × ι) (ι × ι) K)
    (p q : ι × ι) :
    (M * Matrix.of fun p q : ι × ι =>
        if p = q then D p else if p.1 = q.2 ∧ p.2 = q.1 then t else 0) p q =
      M p q * D q + if q.1 = q.2 then 0 else M p q.swap * t := by
  rw [Matrix.mul_apply]
  by_cases h : q.1 = q.2
  · rw [if_pos h, add_zero, Finset.sum_eq_single q]
    · simp
    · intro x _ hx
      have h' : ¬ (x.1 = q.2 ∧ x.2 = q.1) := fun h' =>
        hx (Prod.ext (by rw [h'.1, h]) (by rw [h'.2, ← h]))
      simp [hx, h']
    · intro hp
      exact absurd (Finset.mem_univ q) hp
  · rw [if_neg h, Finset.sum_eq_add q q.swap]
    · have hne : q.swap ≠ q := fun h' => h (congrArg Prod.snd h')
      simp [hne]
    · exact fun h' => h (congrArg Prod.fst h')
    · intro x _ hx
      have h2 : ¬ (x.1 = q.2 ∧ x.2 = q.1) := fun h' => hx.2 (Prod.ext h'.1 h'.2)
      simp [hx.1, h2]
    · intro hp
      exact absurd (Finset.mem_univ q) hp
    · intro hp
      exact absurd (Finset.mem_univ _) hp

end DiagSwap

section Sl3

variable {K : Type*} [Field K] (s : Kˣ)

/-- The weight projections of the vector module of quantum `sl₃` are the coordinate projections
onto the basis vectors, of weights `(1, 0)`, `(-1, 1)`, `(0, -1)`. -/
theorem weightProj_vectorRep (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) :
    weightProj (typeA 2) s (vectorRep s hs) = nat3W K := by
  funext μ
  rw [weightProj_eq_diagonal hq (isWeightVector_single_vectorRep s hs) μ, nat3W]
  have h01 : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 1] := by decide
  have h02 : (![1, 0] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
  have h12 : (![-1, 1] : Fin 2 → ℤ) ≠ ![0, -1] := by decide
  by_cases h0 : μ = ![1, 0]
  · subst h0
    rw [if_pos rfl]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Sl3Vector.weightCoord, h01.symm, h02.symm]
  · by_cases h1 : μ = ![-1, 1]
    · subst h1
      rw [if_neg h0, if_pos rfl]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Sl3Vector.weightCoord, h01, h12.symm]
    · by_cases h2 : μ = ![0, -1]
      · subst h2
        rw [if_neg h0, if_neg h1, if_pos rfl]
        ext a b
        fin_cases a <;> fin_cases b <;> simp [Sl3Vector.weightCoord, h02, h12]
      · rw [if_neg h0, if_neg h1, if_neg h2]
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Sl3Vector.weightCoord, Ne.symm h0, Ne.symm h1, Ne.symm h2]

/-- The divided powers of `E_i` act on the vector module of quantum `sl₃` by `1`, the matrix
unit `e_(i, i + 1)` and `0` from the second on. -/
theorem vectorRep_dividedPower_E (hs : (s : K) ^ 6 ≠ 1) (v : Kˣ) (i : Fin 2) (t : ℕ) :
    vectorRep s hs (dividedPowerB v
      (Uq.E K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) t) = nat3E K i t := by
  rcases t with _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, vectorRep_E]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.E, nat3E]
  · have h2 : (Sl3Vector.E i : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0 := by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [Sl3Vector.E, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    unfold dividedPowerB
    rw [map_smul, map_pow, vectorRep_E, pow_eq_zero_of_le (by omega) h2, smul_zero]
    rfl

/-- The divided powers of `F_i` act on the vector module of quantum `sl₃` by `1`, the matrix
unit `e_(i + 1, i)` and `0` from the second on. -/
theorem vectorRep_dividedPower_F (hs : (s : K) ^ 6 ≠ 1) (v : Kˣ) (i : Fin 2) (t : ℕ) :
    vectorRep s hs (dividedPowerB v
      (Uq.F K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) t) = nat3F K i t := by
  rcases t with _ | _ | t
  · rw [dividedPower_zero, map_one]
    rfl
  · rw [dividedPower_one, vectorRep_F]
    fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [Sl3Vector.F, nat3F]
  · have h2 : (Sl3Vector.F i : Matrix (Fin 3) (Fin 3) K) ^ 2 = 0 := by
      fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
        simp [Sl3Vector.F, pow_two, Matrix.mul_apply, Fin.sum_univ_three]
    unfold dividedPowerB
    rw [map_smul, map_pow, vectorRep_F, pow_eq_zero_of_le (by omega) h2, smul_zero]
    rfl

/-- The braiding of the vector module of quantum `sl₃` along a reduced word of the longest
element is the R-matrix of the matrix data `nat3E`, `nat3F`, `nat3W` of the natural module, with
the parameter `v = s ^ 3` for both indices, after the flip. -/
theorem braiding_vectorRep_eq (hs : (s : K) ^ 6 ≠ 1)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 2).index) ^ n ≠ 1) {w : List (Fin 2)}
    (hw : (typeA 2).IsLongestWord w) :
    braiding (typeA 2) s (vectorRep s hs) (vectorRep s hs) w =
      (Matrix.kroneckerAlgEquiv (Fin 3) (Fin 3) K
        (rMatrixFormula (fun μ ν => ((s ^ (typeA 2).scaledWeightForm μ ν : Kˣ) : K)) (fun _ => s ^ 3)
          (nat3E K) (nat3F K) (nat3W K) (nat3E K) (nat3F K) (nat3W K) w)).submatrix
        id Prod.swap := by
  have hv : (fun i : Fin 2 => (s ^ (typeA 2).index) ^ (typeA 2).d i) = fun _ => s ^ 3 := by
    funext i
    have hd : (typeA 2).d i = 1 := rfl
    rw [index_typeA_two, hd, pow_one]
    rfl
  have hE : (fun (i : Fin 2) (t : ℕ) => vectorRep s hs
      (dividedPowerB ((s ^ (typeA 2).index) ^ (typeA 2).d i)
        (Uq.E K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) t)) = nat3E K := by
    funext i t
    exact vectorRep_dividedPower_E s hs _ i t
  have hF : (fun (i : Fin 2) (t : ℕ) => vectorRep s hs
      (dividedPowerB ((s ^ (typeA 2).index) ^ (typeA 2).d i)
        (Uq.F K (s ^ (typeA 2).index) (RootDatum.rootLattice (typeA 2)) i) t)) = nat3F K := by
    funext i t
    exact vectorRep_dividedPower_F s hs _ i t
  rw [braiding_of_isLongestWord hw, hv, hE, hF, weightProj_vectorRep s hs hq]

end Sl3

end QuantumGroup
