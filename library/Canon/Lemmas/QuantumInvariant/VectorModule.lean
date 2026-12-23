/-
The vector module of the quantum group of type `A_n` is the irreducible module of highest weight
the first fundamental weight.
-/
import Canon.Lemmas.QuantumInvariant.WordTrace
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.QuantumInvariant.LinkValue

/-!
# The vector module of the quantum group of type `A_n`

Let `ρ` be a module of the quantum group of type `A_n` on the column vectors `k ^ (n + 1)` on
which `E_i` acts by the matrix unit `e_(i, i + 1)`, `F_i` by the matrix unit `e_(i + 1, i)` and
`K_i` by the diagonal matrix with entries `v` at `i`, `v⁻¹` at `i + 1` and `1` elsewhere.  The
matrix units next to the diagonal generate the algebra of all matrices, so the module is
irreducible; the first basis vector is singular, of weight the first fundamental weight; and when
`v` is not a root of unity no other weight is the weight of a singular vector.

## Main results

* `QuantumInvariant.subalgebra_eq_top_of_single_mem`: a subalgebra of the matrix algebra that
  contains the matrix units next to the diagonal is the whole algebra.
* `QuantumInvariant.exists_mulVec_eq_of_chain_generators`: the module `ρ` is irreducible.
* `QuantumInvariant.isHighestWeightSum_of_chain_generators`: the module `ρ` is the irreducible
  module of highest weight the first fundamental weight.
* `QuantumInvariant.eq_of_isHighestWeightSum_of_chain_generators`: the first fundamental weight
  is the only highest weight of `ρ`.
-/

namespace QuantumInvariant

open QuantumGroup

variable {k : Type*} [Field k] {n : ℕ}

/-- A subalgebra of the algebra of square matrices of size `n + 1` that contains the matrix units
`e_(i, i + 1)` and `e_(i + 1, i)` next to the diagonal is the whole algebra. -/
theorem subalgebra_eq_top_of_single_mem
    (S : Subalgebra k (Matrix (Fin (n + 1)) (Fin (n + 1)) k))
    (hE : ∀ i : Fin n, Matrix.single i.castSucc i.succ (1 : k) ∈ S)
    (hF : ∀ i : Fin n, Matrix.single i.succ i.castSucc (1 : k) ∈ S) : S = ⊤ := by
  have hmul : ∀ a b c : Fin (n + 1), Matrix.single a b (1 : k) ∈ S →
      Matrix.single b c (1 : k) ∈ S → Matrix.single a c (1 : k) ∈ S := by
    intro a b c h1 h2
    have h := S.mul_mem h1 h2
    rwa [Matrix.single_mul_single_same, mul_one] at h
  have h0 : ∀ b : Fin (n + 1),
      Matrix.single 0 b (1 : k) ∈ S ∧ Matrix.single b 0 (1 : k) ∈ S := by
    intro b
    induction b using Fin.induction with
    | zero =>
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn
        have h1 : (Matrix.single 0 0 1 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) k) = 1 := by
          have h2 : ∀ c : Fin (0 + 1), c = 0 := fun c => Fin.ext (by omega)
          ext a b
          rw [h2 a, h2 b]
          simp
        rw [h1]
        exact ⟨S.one_mem, S.one_mem⟩
      · have h := hmul _ _ _ (hE ⟨0, hn⟩) (hF ⟨0, hn⟩)
        have hc : Fin.castSucc (⟨0, hn⟩ : Fin n) = 0 := Fin.ext (by simp)
        rw [hc] at h
        exact ⟨h, h⟩
    | succ i ih => exact ⟨hmul _ _ _ ih.1 (hE i), hmul _ _ _ (hF i) ih.2⟩
  refine eq_top_iff.2 fun M _ => ?_
  rw [Matrix.matrix_eq_sum_single M]
  refine S.sum_mem fun a _ => S.sum_mem fun b _ => ?_
  have h := S.smul_mem (hmul _ _ _ (h0 a).2 (h0 b).1) (M a b)
  rwa [Matrix.smul_single, smul_eq_mul, mul_one] at h

/-- The parameter `v = s ^ D` of the quantum group of a Cartan datum of finite type is not a root
of unity when `s` is not one. -/
theorem not_isOfFinOrder_pow_index {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (s : kˣ) (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) : ¬ IsOfFinOrder (s ^ C.index) :=
  fun h => by
    obtain ⟨m, hm, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    exact pow_index_pow_ne_one C s hC hs m hm.ne' h1

/-- For `s` not a root of unity and a Cartan datum of finite type, the parameter `v = s ^ D` of
the quantum group has `v - v⁻¹ ≠ 0`. -/
theorem pow_index_sub_inv_ne_zero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (s : kˣ) (hC : C.IsFiniteType) (hs : ¬ IsOfFinOrder s) :
    ((s ^ C.index : kˣ) : k) - (((s ^ C.index)⁻¹ : kˣ) : k) ≠ 0 := by
  intro h
  have h2 : s ^ C.index = (s ^ C.index)⁻¹ := Units.ext (sub_eq_zero.1 h)
  refine pow_index_pow_ne_one C s hC hs 2 two_ne_zero ?_
  rw [pow_two]
  nth_rewrite 2 [h2]
  exact mul_inv_cancel _

/-- A module of the quantum group of type `A_n` on `k ^ (n + 1)` on which `E_i` and `F_i` act by
the matrix units `e_(i, i + 1)` and `e_(i + 1, i)` maps the quantum group onto the algebra of all
matrices. -/
theorem surjective_of_chain_generators {q : kˣ}
    (ρ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
      Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (hE : ∀ i, ρ (Uq.E k _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F k _ _ i) = Matrix.single i.succ i.castSucc 1) :
    Function.Surjective ρ := by
  have h := subalgebra_eq_top_of_single_mem ρ.range (fun i => ⟨_, hE i⟩) (fun i => ⟨_, hF i⟩)
  intro M
  have hM : M ∈ ρ.range := h ▸ Algebra.mem_top
  exact hM

/-- A module of the quantum group of type `A_n` on `k ^ (n + 1)` on which `E_i` and `F_i` act by
the matrix units `e_(i, i + 1)` and `e_(i + 1, i)` is irreducible: every vector that is not zero
is sent to every vector by some element of the quantum group. -/
theorem exists_mulVec_eq_of_chain_generators {q : kˣ}
    (ρ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
      Matrix (Fin (n + 1)) (Fin (n + 1)) k)
    (hE : ∀ i, ρ (Uq.E k _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F k _ _ i) = Matrix.single i.succ i.castSucc 1)
    {y : Fin (n + 1) → k} (hy : y ≠ 0) (t : Fin (n + 1) → k) : ∃ u, (ρ u).mulVec y = t := by
  obtain ⟨c, hc⟩ : ∃ c, y c ≠ 0 := by
    by_contra h
    exact hy (funext fun c => by_contra fun hc => h ⟨c, hc⟩)
  obtain ⟨u, hu⟩ := surjective_of_chain_generators ρ hE hF
    (Matrix.of fun a b => if b = c then t a / y c else 0)
  refine ⟨u, ?_⟩
  rw [hu]
  funext a
  simp [Matrix.mulVec, dotProduct, hc]

variable (s : kˣ)
  (ρ : Uq k (s ^ (CartanDatum.typeA n).index) (RootDatum.rootLattice (CartanDatum.typeA n)) →ₐ[k]
    Matrix (Fin (n + 1)) (Fin (n + 1)) k)

/-- **The vector module is the irreducible module of highest weight `ϖ₁`.**  A module of the
quantum group of type `A_n` on `k ^ (n + 1)` on which `E_i` and `F_i` act by the matrix units
`e_(i, i + 1)` and `e_(i + 1, i)` and `K_i` by the diagonal matrix with entries `v` at `i`,
`v⁻¹` at `i + 1` and `1` elsewhere is irreducible, and its first basis vector is a singular
vector of weight the first fundamental weight. -/
theorem isHighestWeightSum_of_chain_generators
    (hE : ∀ i, ρ (Uq.E k _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hF : ∀ i, ρ (Uq.F k _ _ i) = Matrix.single i.succ i.castSucc 1)
    (hK : ∀ i, ρ (Uq.K k _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((s ^ (CartanDatum.typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : kˣ) : k)) :
    IsLinkValue.IsHighestWeightSum (CartanDatum.typeA n) s ρ
      (fun _ i => if i.val = 0 then 1 else 0) := by
  refine ⟨fun u a b h => absurd rfl h,
    fun a => ⟨⟨Pi.single 0 1, ?_, fun b h => absurd rfl h, ?_, ?_⟩, ?_⟩⟩
  · intro h
    have h1 := congrFun h 0
    simp at h1
  · intro i
    funext j
    rw [hK, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hj : j = 0
    · subst hj
      have hd : ((CartanDatum.typeA n).d i : ℤ) = 1 := rfl
      have h1 : ((0 : Fin (n + 1)) = i.castSucc) ↔ i.val = 0 := by
        rw [Fin.ext_iff]
        simp [eq_comm]
      have h2 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simp only [hd, one_mul, h1, if_neg h2]
    · simp [Pi.single_eq_of_ne hj]
  · intro i
    rw [hE, Matrix.single_mulVec, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero]
    exact Function.update_eq_self i.castSucc (0 : Fin (n + 1) → k)
  · intro y hy _ t _
    exact exists_mulVec_eq_of_chain_generators ρ hE hF hy t

/-- **The highest weight of the vector module is `ϖ₁`.**  When `s` is not a root of unity, a
module of the quantum group of type `A_n` on `k ^ (n + 1)` on which `E_i` acts by the matrix
unit `e_(i, i + 1)` and `K_i` by the diagonal matrix with entries `v` at `i`, `v⁻¹` at `i + 1`
and `1` elsewhere has no highest weight other than the first fundamental weight. -/
theorem eq_of_isHighestWeightSum_of_chain_generators (hs : ¬ IsOfFinOrder s)
    (hE : ∀ i, ρ (Uq.E k _ _ i) = Matrix.single i.castSucc i.succ 1)
    (hK : ∀ i, ρ (Uq.K k _ _ (Finsupp.single i 1)) = Matrix.diagonal fun j =>
      (((s ^ (CartanDatum.typeA n).index) ^
        (if j = i.castSucc then (1 : ℤ) else if j = i.succ then -1 else 0) : kˣ) : k))
    {wt : Fin n → ℤ}
    (h : IsLinkValue.IsHighestWeightSum (CartanDatum.typeA n) s ρ fun _ => wt) :
    wt = fun i => if i.val = 0 then 1 else 0 := by
  obtain ⟨⟨z, hz, -, hw, hsing⟩, -⟩ := h.2 0
  have hz1 : ∀ i : Fin n, z i.succ = 0 := by
    intro i
    have h1 := congrFun (hsing i) i.castSucc
    rw [hE, Matrix.single_mulVec, Function.update_self, one_mul] at h1
    exact h1
  have hz0 : z 0 ≠ 0 := fun h0 => hz (funext fun j => Fin.cases h0 hz1 j)
  funext i
  have h1 := congrFun (hw i) 0
  rw [hK, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := Units.ext (mul_right_cancel₀ hz0 h1)
  have h3 := injective_zpow_iff_not_isOfFinOrder.2
    (not_isOfFinOrder_pow_index (CartanDatum.typeA n) s (CartanDatum.isFiniteType_typeA n) hs) h2
  have hd : ((CartanDatum.typeA n).d i : ℤ) = 1 := rfl
  have h4 : ((0 : Fin (n + 1)) = i.castSucc) ↔ i.val = 0 := by
    rw [Fin.ext_iff]
    simp [eq_comm]
  have h5 : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  simp only [hd, one_mul, h4, if_neg h5] at h3
  exact h3.symm

end QuantumInvariant
