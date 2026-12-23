/-
The quasi-R-matrix over a field in finite type: existence and uniqueness.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Basic

/-!
# Existence and uniqueness of the quasi-R-matrix in finite type

For a Cartan datum of finite type and `q` not a root of unity:

* `Uq.IsQuasiRMatrix.eq`: two families that are quasi-R-matrices are equal;
* `Uq.isQuasiRMatrix_quasiFamily`: the family `Uq.quasiFamily q C` of the canonical elements of the
  form on words is a quasi-R-matrix.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

section height

variable {I : Type*}

/-- The height of a nonnegative element of the root lattice is not negative. -/
theorem height_nonneg {ν : I →₀ ℤ} (hν : 0 ≤ ν) : 0 ≤ height ν := by
  unfold height
  rw [Finsupp.liftAddHom_apply]
  exact Finset.sum_nonneg fun i _ => hν i

/-- A nonnegative element of the root lattice of height zero is zero. -/
theorem eq_zero_of_height_eq_zero {ν : I →₀ ℤ} (hν : 0 ≤ ν) (h : height ν = 0) : ν = 0 := by
  unfold height at h
  rw [Finsupp.liftAddHom_apply] at h
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hν i).mp h
  ext i
  by_cases hi : i ∈ ν.support
  · exact h1 i hi
  · exact Finsupp.notMem_support_iff.mp hi

end height

section unique

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

omit [Fintype I] [DecidableEq I] in
/-- The component of degree `ν` of a quasi-R-matrix is a combination of tensors whose second
factor is a word in the `E i` of length the height of `ν`. -/
theorem IsQuasiRMatrix.mem_tensorSpan {Θ : (I →₀ ℤ) →
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) {ν : I →₀ ℤ} {n : ℕ} (hn : height ν = n) :
    Θ ν ∈ Words.tensorSpan (Uq k q (RootDatum.rootLattice C))
      (Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n) :=
  mem_tensorSpan_of_mem_span hn (h.mem_span ν)

omit [Fintype I] [DecidableEq I] in
/-- Two families that are quasi-R-matrices are equal, if an element of positive degree of the
positive part that commutes with all `F_j` is zero. -/
theorem IsQuasiRMatrix.eq_of_wordSpan_E
    (hE : ∀ {n : ℕ}, n ≠ 0 → ∀ u ∈ Words.wordSpan (k := k) (E k q (RootDatum.rootLattice C)) n,
      (∀ j, F k q (RootDatum.rootLattice C) j * u = u * F k q (RootDatum.rootLattice C) j) → u = 0)
    {Θ Θ' : (I →₀ ℤ) →
      Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) (h' : IsQuasiRMatrix k q C Θ') : Θ = Θ' := by
  have key : ∀ n : ℕ, ∀ ν : I →₀ ℤ, height ν = n → Θ ν = Θ' ν := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hν
      by_cases h0 : 0 ≤ ν
      · rcases Nat.eq_zero_or_pos n with rfl | hpos
        · rw [eq_zero_of_height_eq_zero h0 (by exact_mod_cast hν), h.zero, h'.zero]
        · have hprev : ∀ i, Θ (ν - (RootDatum.rootLattice C).root i) =
              Θ' (ν - (RootDatum.rootLattice C).root i) := by
            intro i
            by_cases h1 : 0 ≤ ν - (RootDatum.rootLattice C).root i
            · refine ih (n - 1) (by omega) _ ?_
              rw [map_sub, hν, height_root]
              omega
            · rw [h.eq_zero h1, h'.eq_zero h1]
          have hcomm : ∀ i, ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
                F k q (RootDatum.rootLattice C) i) * (Θ ν - Θ' ν) =
              (Θ ν - Θ' ν) * ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
                F k q (RootDatum.rootLattice C) i) := by
            intro i
            have e1 := h.comul_F_mul ν i
            have e2 := h'.comul_F_mul ν i
            rw [hprev i] at e1
            rw [mul_sub, sub_mul]
            exact sub_eq_sub_iff_add_eq_add.mpr (by
              rw [← sub_eq_iff_eq_add] at e1 e2
              rw [← e1, ← e2]
              abel)
          have hz := Words.eq_zero_of_mem_tensorSpan_of_commute
            (fun u hu hc => hE hpos.ne' u hu hc)
            (Submodule.sub_mem _ (h.mem_tensorSpan hν) (h'.mem_tensorSpan hν)) hcomm
          exact sub_eq_zero.mp hz
      · rw [h.eq_zero h0, h'.eq_zero h0]
  funext ν
  by_cases h0 : 0 ≤ ν
  · exact key (height ν).toNat ν (Int.toNat_of_nonneg (height_nonneg h0)).symm
  · rw [h.eq_zero h0, h'.eq_zero h0]

/-- **Uniqueness of the quasi-R-matrix**, for a Cartan datum of finite type and `q` not a root
of unity. -/
theorem IsQuasiRMatrix.eq (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {Θ Θ' : (I →₀ ℤ) →
      Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)}
    (h : IsQuasiRMatrix k q C Θ) (h' : IsQuasiRMatrix k q C Θ') : Θ = Θ' :=
  h.eq_of_wordSpan_E (fun hn _ hu hc => eq_zero_of_mem_wordSpan_E hC hq hn hu hc) h'

end unique

section existence

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- The family of the canonical elements of the form on words is a quasi-R-matrix, if the radical
of the form acts by zero through the `E_i` and through the `F_i`. -/
theorem isQuasiRMatrix_quasiFamily_of_radical (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hE : ∀ y ∈ Words.radical q C, Words.evalRev (E k q (RootDatum.rootLattice C)) y = 0)
    (hF : ∀ y ∈ Words.radical q C, Words.evalRev (F k q (RootDatum.rootLattice C)) y = 0) :
    IsQuasiRMatrix k q C (quasiFamily q C) :=
  quasiFamily_relations_of_radical hq hE hF

/-- **Existence of the quasi-R-matrix**, for a Cartan datum of finite type and `q` not a root
of unity: the family of the canonical elements of the form on words is one. -/
theorem isQuasiRMatrix_quasiFamily [Fintype I] (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) : IsQuasiRMatrix k q C (quasiFamily q C) :=
  isQuasiRMatrix_quasiFamily_of_radical hq
    (fun _ hy => evalRev_E_eq_zero_of_mem_radical hC hq hy)
    (fun _ hy => evalRev_F_eq_zero_of_mem_radical hC hq hy)

end existence

end Uq

end QuantumGroup
