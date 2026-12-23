import Canon.Lemmas.Quantum.NLTS.BinaryExpansion
import Canon.Lemmas.Quantum.NLTS.Tanner.Family

/-!
# Good binary CSS codes with clustering of approximate code words

The clustered quantum Tanner codes over a finite field of characteristic two, expanded in
trace-dual bases, give binary CSS codes of unbounded length with bounded weights, at most three
checks for four qubits and clustering of both sides.

## Main results

* `Quantum.NLTS.exists_clustered_css`: the binary family.
-/

open Matrix

namespace Quantum.NLTS

/-- **A clustered family of binary CSS codes.** For some `w`, `c₁`, `c₂ > 0` there are orthogonal
pairs of binary check matrices of unbounded length with rows and columns of weight at most `w`, at
most three checks for four qubits and both sides clustering with constants `c₁`, `c₂`. -/
theorem exists_clustered_css :
    ∃ (w : ℕ) (c₁ c₂ : ℝ), 1 ≤ w ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ N : ℕ, ∃ (n mX mZ : ℕ) (HX : Matrix (Fin mX) (Fin n) (ZMod 2))
        (HZ : Matrix (Fin mZ) (Fin n) (ZMod 2)), N ≤ n ∧ HX * HZᵀ = 0 ∧
          (∀ a, hammingNorm (HX a) ≤ w) ∧ (∀ b, hammingNorm (HZ b) ≤ w) ∧
          (∀ q, hammingNorm (HX.col q) ≤ w) ∧ (∀ q, hammingNorm (HZ.col q) ≤ w) ∧
          4 * (mX + mZ) ≤ 3 * n ∧ IsClustering HX HZ c₁ c₂ ∧ IsClustering HZ HX c₁ c₂ := by
  obtain ⟨F, _, _, _, _, w, c₁, c₂, hc₁, hc₂, h⟩ := exists_clustered_tanner_codes
  let : Algebra (ZMod 2) F := ZMod.algebra F 2
  obtain ⟨m, hm⟩ : ∃ m, Module.finrank (ZMod 2) F = m := ⟨_, rfl⟩
  have hm0 : 0 < m := hm ▸ Module.finrank_pos
  refine ⟨m * w + 1, m * c₁, c₂ / m, by omega, by positivity, by positivity, fun N => ?_⟩
  obtain ⟨Q, R, R', _, _, _, HX, HZ, hN, horth, hrX, hrZ, hcX, hcZ, hcount, hclX, hclZ⟩ := h N
  obtain ⟨BX, BZ, horth', hrX', hrZ', hcX', hcZ', hcl⟩ := exists_binary_expansion horth hm
  classical
  let eQ := Fintype.equivFin (Q × Fin m)
  let eR := Fintype.equivFin (R × Fin m)
  let eR' := Fintype.equivFin (R' × Fin m)
  have hrow : ∀ {κ : Type} {k : ℕ} (e : κ ≃ Fin k) (B : Matrix κ (Q × Fin m) (ZMod 2))
      (a : Fin k), hammingNorm (Matrix.reindex e eQ B a) = hammingNorm (B (e.symm a)) :=
    fun e B a => hammingNorm_comp_equiv eQ.symm (B (e.symm a))
  have hcol : ∀ {κ : Type} [Fintype κ] {k : ℕ} (e : κ ≃ Fin k)
      (B : Matrix κ (Q × Fin m) (ZMod 2)) (q : Fin (Fintype.card (Q × Fin m))),
      hammingNorm ((Matrix.reindex e eQ B).col q) = hammingNorm (B.col (eQ.symm q)) :=
    fun e B q => hammingNorm_comp_equiv e.symm (B.col (eQ.symm q))
  have hw : ∀ {x y : ℕ}, x ≤ m * y → y ≤ w → x ≤ m * w + 1 := fun hx hy =>
    (hx.trans (Nat.mul_le_mul_left m hy)).trans (Nat.le_succ _)
  refine ⟨_, _, _, Matrix.reindex eR eQ BX, Matrix.reindex eR' eQ BZ, ?_, ?_,
    fun a => (hrow eR BX a).trans_le (hw (hrX' _) (hrX _)),
    fun a => (hrow eR' BZ a).trans_le (hw (hrZ' _) (hrZ _)),
    fun q => (hcol eR BX q).trans_le (hw (hcX' _) (hcX _)),
    fun q => (hcol eR' BZ q).trans_le (hw (hcZ' _) (hcZ _)), ?_,
    ((hcl c₁ c₂ hc₁.le).1 hclX).reindex eR eR' eQ,
    ((hcl c₁ c₂ hc₁.le).2 hclZ).reindex eR' eR eQ⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
    exact hN.trans (Nat.le_mul_of_pos_right _ hm0)
  · rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.transpose_submatrix,
      Matrix.submatrix_mul_equiv, horth', Matrix.submatrix_zero]
    rfl
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith

end Quantum.NLTS
