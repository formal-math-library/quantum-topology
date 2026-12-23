/-
The quasi-R-matrix of the pairs of generators of the node 0.
-/
import Canon.Lemmas.QuantumAffine.Borel.RMatrix

/-!
# The quasi-R-matrix is one family

All pairs of generators of the node `0` have the same R-matrix family, so `quasiRMatrix` is the
family of every pair.

## Main statements

* `QuantumGroup.QuantumAffine.IsRaisingIntertwiner.of_isNodeZeroPair`: a family serves every pair.
* `QuantumGroup.QuantumAffine.IsRaisingIntertwiner.isQuasiRMatrix`: a family is a quasi-R-matrix.
* `QuantumGroup.QuantumAffine.existsUnique_quasiRMatrix`: one family in all.
* `QuantumGroup.QuantumAffine.quasiRMatrix_eq`: it is the value of `quasiRMatrix`.
-/

open TensorProduct

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- An R-matrix family of one pair is one of every pair. -/
theorem IsRaisingIntertwiner.of_isNodeZeroPair {e₀ e₀' : borel C q} {f₀ f₀' : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q}
    (h : IsRaisingIntertwiner C q e₀ f₀ Θ) (h' : IsNodeZeroPair C q e₀' f₀') :
    IsRaisingIntertwiner C q e₀' f₀' Θ := by
  obtain ⟨c, he, hf⟩ := h.1.exists_eq_smul hC hind hq h'
  have he' : e₀' = (c : ℂ) • e₀ := Subtype.ext he
  have hE : ∀ l : List (Option I), (l.map (nodeE C q e₀')).prod =
      ((c : ℂ) ^ l.count none) • (l.map (nodeE C q e₀)).prod := fun l => by
    induction l with
    | nil => simp
    | cons o l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      rcases o with _ | i <;>
        simp [nodeE, he', pow_succ, smul_smul, mul_comm]
  have hF : ∀ l : List (Option I), (l.map (nodeF C q f₀')).prod =
      (((c⁻¹ : ℂˣ) : ℂ) ^ l.count none) • (l.map (nodeF C q f₀)).prod := fun l => by
    induction l with
    | nil => simp
    | cons o l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons]
      rcases o with _ | i <;>
        simp [nodeF, hf, pow_succ, smul_smul, mul_comm]
  refine ⟨h', h.2.1, fun β => ?_, fun β o => ?_⟩
  · refine Submodule.span_le.2 ?_ (h.2.2.1 β)
    rintro _ ⟨l, l', hl, hl', rfl⟩
    refine Submodule.subset_span ⟨l, l', hl, hl', ?_⟩
    rw [hE, hF, hl none, hl' none, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul,
      ← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow, one_smul]
  · have e := h.2.2.2 β o
    rcases o with _ | i
    · rw [IntertwinesCoproduct] at e ⊢
      simp only [nodeE, nodeK, he', SetLike.val_smul, TensorProduct.tmul_smul,
        ← TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc] at e ⊢
      rw [← smul_add, ← smul_add, e]
    · exact e

/-- An R-matrix family is a quasi-R-matrix: it intertwines the coproducts of the `f_o` too. -/
theorem IsRaisingIntertwiner.isQuasiRMatrix {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (h : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    IsQuasiRMatrix C q Θ :=
  ⟨e₀, f₀, h.1, h.2.1, h.2.2.1, fun β o =>
    ⟨h.2.2.2 β o, Loop.intertwinesCoproductLowering hC hind hq h.1 h β o⟩⟩

/-- **There is exactly one quasi-R-matrix.** -/
theorem existsUnique_quasiRMatrix : ∃! Θ, IsQuasiRMatrix C q Θ := by
  obtain ⟨e₀, f₀, hp, Θ, hΘ, -⟩ := Loop.existsUnique_isRaisingIntertwiner hC hind hq
  refine ⟨Θ, hΘ.isQuasiRMatrix hC hind hq, ?_⟩
  rintro Θ' ⟨e₀', f₀', hp', h0, hmem, hrel⟩
  have hΘ' : IsRaisingIntertwiner C q e₀' f₀' Θ' := ⟨hp', h0, hmem, fun β o => (hrel β o).1⟩
  exact Loop.isRaisingIntertwiner_unique hC hind hq hp (hΘ'.of_isNodeZeroPair hC hind hq hp) hΘ

omit hC hind hq in
/-- The chosen quasi-R-matrix is one whenever there is one. -/
theorem exists_isRaisingIntertwiner_quasiRMatrix (h : ∃ Θ, IsQuasiRMatrix C q Θ) :
    ∃ e₀ f₀, IsRaisingIntertwiner C q e₀ f₀ (quasiRMatrix C q) := by
  rw [quasiRMatrix, dif_pos h]
  obtain ⟨e₀, f₀, hp, h0, hmem, hrel⟩ := h.choose_spec
  exact ⟨e₀, f₀, hp, h0, hmem, fun β o => (hrel β o).1⟩

/-- **Every family is the chosen one.** -/
theorem quasiRMatrix_eq {e₀ : borel C q} {f₀ : QuantumLoop C q}
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (h : IsRaisingIntertwiner C q e₀ f₀ Θ) :
    quasiRMatrix C q = Θ := by
  obtain ⟨e₀', f₀', h'⟩ :=
    exists_isRaisingIntertwiner_quasiRMatrix ⟨Θ, h.isQuasiRMatrix hC hind hq⟩
  exact (existsUnique_quasiRMatrix hC hind hq).unique (h'.isQuasiRMatrix hC hind hq)
    (h.isQuasiRMatrix hC hind hq)

end QuantumGroup.QuantumAffine
