/-
The raising action of the negative part on an integrable module: weights and local finiteness.
-/
import Canon.Lemmas.QuantumGroup.RaiseAction
import Canon.Lemmas.QuantumGroup.IntegrableModule
import Mathlib.Data.Finsupp.Interval

/-!
# Weights of the raising action of `f` on `V(λ)`

The algebra `f` acts on `V(λ) = QuantumGroup.IntegrableModule.RootForm C n` through the operators `E_i`
(`QuantumGroup.IntegrableModule.RootForm.raiseHom`).  An element of `f` of weight `ν` maps the vectors of
weight `λ - μ` to vectors of weight `λ - μ + ν`, and so kills them unless `ν ≤ μ`
(`raiseHom_eq_zero_of_not_le`).  So each vector of `V(λ)` is killed by the elements of `f` of
all but finitely many weights (`finite_setOf_raiseHom_ne_zero`): sums over all weights, such as
the quasi-R-matrix, make sense on `V(λ)`.
-/

namespace QuantumGroup

namespace IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- A monomial `E_{i₁} ⋯ E_{iᵣ}` of weight `ν` maps the vectors of weight `λ - μ` to vectors of
weight `λ - μ + ν`, and to zero unless `ν ≤ μ`. -/
theorem raiseHom_word (w : List I) {μ : I →₀ ℕ} {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n μ) :
    raiseHom C n (LusztigAlgebraB.mk C (LusztigFree.word w)) y ∈
        weightSpace C n (μ - LusztigFree.weight w) ∧
      (¬ LusztigFree.weight w ≤ μ → raiseHom C n (LusztigAlgebraB.mk C (LusztigFree.word w)) y = 0) := by
  induction w with
  | nil =>
    rw [LusztigFree.word_nil, map_one, map_one, LusztigFree.weight_nil, tsub_zero]
    exact ⟨hy, fun h => (h zero_le).elim⟩
  | cons i w ih =>
    obtain ⟨h1, h2⟩ := ih
    have hE : raiseHom C n (LusztigAlgebraB.mk C (LusztigFree.word (i :: w))) y =
        opE C n i (raiseHom C n (LusztigAlgebraB.mk C (LusztigFree.word w)) y) := by
      rw [LusztigFree.word_cons, map_mul, map_mul, LusztigAlgebraB.mk_ι, raiseHom_theta,
        Module.End.mul_apply]
    have hzero : ¬ LusztigFree.weight (i :: w) ≤ μ →
        raiseHom C n (LusztigAlgebraB.mk C (LusztigFree.word (i :: w))) y = 0 := by
      intro hle
      rw [hE]
      by_cases hw : LusztigFree.weight w ≤ μ
      · refine opE_eq_zero_of_mem_weightSpace C n i h1 ?_
        by_contra hne
        refine hle ?_
        rw [LusztigFree.weight_cons]
        intro j
        have hj := hw j
        by_cases hji : j = i
        · subst hji
          have h3 : (μ - LusztigFree.weight w) j ≠ 0 := hne
          rw [Finsupp.tsub_apply] at h3
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same]
          omega
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hji, zero_add]
          exact hj
      · rw [h2 hw, map_zero]
    refine ⟨?_, hzero⟩
    by_cases hle : LusztigFree.weight (i :: w) ≤ μ
    · rw [hE]
      refine opE_mem_weightSpace C n i ?_
      have h3 : μ - LusztigFree.weight (i :: w) + Finsupp.single i 1 =
          μ - LusztigFree.weight w := by
        rw [LusztigFree.weight_cons] at hle ⊢
        ext j
        have hj := hle j
        by_cases hji : j = i
        · subst hji
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
            at hj ⊢
          omega
        · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hji, zero_add,
            add_zero, Finsupp.tsub_apply] at hj ⊢
      rw [h3]
      exact h1
    · rw [hzero hle]
      exact Submodule.zero_mem _

/-- An element of `f` of weight `ν` kills, through the operators `E_i`, the vectors of `V(λ)` of
weight `λ - μ` unless `ν ≤ μ`. -/
theorem raiseHom_eq_zero_of_not_le {ν μ : I →₀ ℕ} (h : ¬ ν ≤ μ) {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.weightSpace C ν) {y : IntegrableModule.RootForm C n}
    (hy : y ∈ weightSpace C n μ) : raiseHom C n x y = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact (raiseHom_word C n w hy).2 (hw ▸ h)
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x z _ _ hx hz => rw [map_add, LinearMap.add_apply, hx, hz, add_zero]
  | smul c x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_zero]

/-- Each vector of `V(λ)` is killed, through the operators `E_i`, by the elements of `f` of all
but finitely many weights. -/
theorem finite_setOf_raiseHom_ne_zero (y : IntegrableModule.RootForm C n) :
    {ν : I →₀ ℕ | ∃ x ∈ LusztigAlgebraB.weightSpace C ν, raiseHom C n x y ≠ 0}.Finite := by
  classical
  have hy : y ∈ ⨆ μ : I →₀ ℕ, weightSpace C n μ := by
    rw [iSup_weightSpace]
    trivial
  induction hy using Submodule.iSup_induction' with
  | mem μ y hy =>
    refine (Set.finite_Icc 0 μ).subset ?_
    rintro ν ⟨x, hx, hne⟩
    refine ⟨zero_le, ?_⟩
    by_contra hle
    exact hne (raiseHom_eq_zero_of_not_le C n hle hx hy)
  | zero =>
    refine Set.finite_empty.subset ?_
    rintro ν ⟨x, -, hne⟩
    exact hne (map_zero _)
  | add y z _ _ hy hz =>
    refine (hy.union hz).subset ?_
    rintro ν ⟨x, hx, hne⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    refine hne ?_
    have h1 : raiseHom C n x y = 0 := by
      by_contra h
      exact hnot.1 ⟨x, hx, h⟩
    have h2 : raiseHom C n x z = 0 := by
      by_contra h
      exact hnot.2 ⟨x, hx, h⟩
    rw [map_add, h1, h2, add_zero]

end IntegrableModule.RootForm

end QuantumGroup
