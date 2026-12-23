/-
The twisted torsion of a triangulation for a diagonal representation of rank two and under a
homomorphism of fields.
-/
import Canon.Triangulation.Torsion
import Canon.Lemmas.Torsion.BlockDiagonal
import Canon.Lemmas.Torsion.FieldMap

/-!
# Twisted torsion: diagonal representations and homomorphisms of fields

Let `T` be a triangulation of a space `X` with base point `x₀` and lifts `γ`.

* `TriangulationB.twistedTorsion_of_diagonal`: for a representation `ρ` of rank two all of whose
  matrices are diagonal, with diagonal entries given by two representations `ρ₀` and `ρ₁` of
  rank one, the twisted chain complex of `ρ` is the direct sum of those of `ρ₀` and `ρ₁`: it is
  acyclic exactly when both are, and its torsion is, up to the sign, the product of the two
  torsions.
* `TriangulationB.twistedTorsion_map`: a homomorphism of fields `σ` carries the torsion of a
  representation `ρ` with acyclic twisted chain complex to the torsion of the representation
  with the entries `σ (ρ g i j)`.
-/

namespace TriangulationB

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) {x₀ : X}

/-- The twisted boundary matrices of the representation with the entries `σ (ρ g i j)`, for a
homomorphism of fields `σ`, are the images under `σ` of the twisted boundary matrices of
`ρ`. -/
theorem twistedBoundary_eq_map {F F' : Type} [Field F] [Field F'] (σ : F →+* F') {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F')
    (hρ : ∀ g i j, (ρ' g : Matrix (Fin k) (Fin k) F') i j =
      σ ((ρ g : Matrix (Fin k) (Fin k) F) i j))
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    T.twistedBoundary ρ' γ n = (T.twistedBoundary ρ γ n).map σ := by
  ext p q
  rw [Matrix.map_apply]
  unfold twistedBoundary
  rw [map_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · rw [map_mul, map_pow, map_neg, map_one, hρ]
  · rw [map_zero]

/-- The pairs of a simplex and an index below `2`, as the disjoint union of two copies of the
pairs of a simplex and an index below `1`: the first copy has the index `0`, the second the
index `1`. -/
def pairSumEquiv (n : ℕ) : (T.Simplex n × Fin 1) ⊕ (T.Simplex n × Fin 1) ≃ T.Simplex n × Fin 2 where
  toFun := Sum.elim (fun p => (p.1, 0)) (fun p => (p.1, 1))
  invFun p := if p.2 = 0 then Sum.inl (p.1, 0) else Sum.inr (p.1, 0)
  left_inv := by
    rintro (⟨s, i⟩ | ⟨s, i⟩)
    · simp [Subsingleton.elim i 0]
    · simp [Subsingleton.elim i 0]
  right_inv := by
    rintro ⟨s, i⟩
    fin_cases i
    · simp
    · simp

/-- For a diagonal representation of rank two with the diagonal entries `ρ₀` and `ρ₁`, the
twisted boundary matrices are, after splitting the pairs of a simplex and an index according to
the index, block diagonal with the twisted boundary matrices of `ρ₀` and of `ρ₁` as blocks. -/
theorem twistedBoundary_submatrix_pairSumEquiv {F : Type} [Field F]
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ₀ ρ₁ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![(ρ₀ g : Matrix (Fin 1) (Fin 1) F) 0 0,
        (ρ₁ g : Matrix (Fin 1) (Fin 1) F) 0 0])
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (n : ℕ) :
    (T.twistedBoundary ρ γ n).submatrix (T.pairSumEquiv n) (T.pairSumEquiv (n + 1)) =
      Matrix.fromBlocks (T.twistedBoundary ρ₀ γ n) 0 0 (T.twistedBoundary ρ₁ γ n) := by
  ext (⟨s, i⟩ | ⟨s, i⟩) (⟨t, j⟩ | ⟨t, j⟩)
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [twistedBoundary, pairSumEquiv, hρ]
  · simp [twistedBoundary, pairSumEquiv, hρ]
  · simp [twistedBoundary, pairSumEquiv, hρ]
  · obtain rfl : i = 0 := Subsingleton.elim i 0
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp [twistedBoundary, pairSumEquiv, hρ]

/-- **The torsion of a diagonal representation of rank two.**  If `ρ g` is the diagonal matrix
with the entries `ρ₀ g` and `ρ₁ g` for two representations of rank one, then the twisted chain
complex of `ρ` is acyclic exactly when those of `ρ₀` and `ρ₁` are, and its torsion, for any
order of the basis, is the product of the torsions of `ρ₀` and `ρ₁`, for any orders, up to the
sign. -/
theorem twistedTorsion_of_diagonal {F : Type} [Field F]
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 2) F)
    (ρ₀ ρ₁ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin 1) F)
    (hρ : ∀ g, (ρ g : Matrix (Fin 2) (Fin 2) F) =
      Matrix.diagonal ![(ρ₀ g : Matrix (Fin 1) (Fin 1) F) 0 0,
        (ρ₁ g : Matrix (Fin 1) (Fin 1) F) 0 0])
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ((T.twistedChainComplex ρ γ).Acyclic ↔
        (T.twistedChainComplex ρ₀ γ).Acyclic ∧ (T.twistedChainComplex ρ₁ γ).Acyclic) ∧
      ∀ {N N₀ N₁ : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 2 ≃ Fin (N n))
        (e₀ : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N₀ n)) (e₁ : ∀ n, T.Simplex n × Fin 1 ≃ Fin (N₁ n)),
        T.twistedTorsion ρ γ e = T.twistedTorsion ρ₀ γ e₀ * T.twistedTorsion ρ₁ γ e₁ ∨
          T.twistedTorsion ρ γ e = -(T.twistedTorsion ρ₀ γ e₀ * T.twistedTorsion ρ₁ γ e₁) := by
  have hM := T.twistedBoundary_mul_twistedBoundary ρ γ
  have hA := T.twistedBoundary_mul_twistedBoundary ρ₀ γ
  have hB := T.twistedBoundary_mul_twistedBoundary ρ₁ γ
  have hfun : (fun n => (T.twistedBoundary ρ γ n).submatrix (T.pairSumEquiv n)
      (T.pairSumEquiv (n + 1))) = fun n =>
      Matrix.fromBlocks (T.twistedBoundary ρ₀ γ n) 0 0 (T.twistedBoundary ρ₁ γ n) :=
    funext fun n => T.twistedBoundary_submatrix_pairSumEquiv ρ ρ₀ ρ₁ hρ γ n
  have hAB : ∀ n, Matrix.fromBlocks (T.twistedBoundary ρ₀ γ n) 0 0 (T.twistedBoundary ρ₁ γ n) *
      Matrix.fromBlocks (T.twistedBoundary ρ₀ γ (n + 1)) 0 0
        (T.twistedBoundary ρ₁ γ (n + 1)) = 0 := by
    intro n
    rw [Matrix.fromBlocks_multiply, hA n, hB n]
    simp
  have hS : ∀ n, (T.twistedBoundary ρ γ n).submatrix (T.pairSumEquiv n)
      (T.pairSumEquiv (n + 1)) * (T.twistedBoundary ρ γ (n + 1)).submatrix
        (T.pairSumEquiv (n + 1)) (T.pairSumEquiv (n + 1 + 1)) = 0 := by
    intro n
    rw [congrFun hfun n, congrFun hfun (n + 1)]
    exact hAB n
  -- the order of the pairs of rank two, carried to the disjoint unions
  have key : ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin 2 ≃ Fin (N n)),
      ((Torsion.matrixComplex (fun n => Matrix.fromBlocks (T.twistedBoundary ρ₀ γ n) 0 0
          (T.twistedBoundary ρ₁ γ n)) hAB).Acyclic ↔ (T.twistedChainComplex ρ γ).Acyclic) ∧
        Torsion.acyclicTorsion (Torsion.matrixComplex (fun n => Matrix.fromBlocks
            (T.twistedBoundary ρ₀ γ n) 0 0 (T.twistedBoundary ρ₁ γ n)) hAB)
            (Torsion.matrixBasis _ _ fun n => (T.pairSumEquiv n).trans (e n)) =
          T.twistedTorsion ρ γ e := by
    intro N e
    have h1 := Torsion.acyclicTorsion_matrixComplex_of_eq hfun hS hAB
      fun n => (T.pairSumEquiv n).trans (e n)
    have h2 := Torsion.acyclicTorsion_matrixComplex_submatrix (T.twistedBoundary ρ γ) hM
      T.pairSumEquiv hS (fun n => (T.pairSumEquiv n).trans (e n)) T.numVertices
      (T.eq_zero_of_numVertices_lt e)
    have he : (fun n => (T.pairSumEquiv n).symm.trans ((T.pairSumEquiv n).trans (e n))) = e := by
      funext n
      ext p
      simp
    rw [he] at h2
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  refine ⟨?_, fun {N N₀ N₁} e e₀ e₁ => ?_⟩
  · exact (key fun n => Fintype.equivFin _).1.symm.trans
      (Torsion.acyclicTorsion_matrixComplex_fromBlocks (T.twistedBoundary ρ₀ γ) hA
        (T.twistedBoundary ρ₁ γ) hB hAB
        (fun n => (T.pairSumEquiv n).trans (Fintype.equivFin _))
        (fun n => Fintype.equivFin _) (fun n => Fintype.equivFin _) T.numVertices
        (T.eq_zero_of_numVertices_lt fun n => Fintype.equivFin _)).1
  · rw [← (key e).2]
    exact (Torsion.acyclicTorsion_matrixComplex_fromBlocks (T.twistedBoundary ρ₀ γ) hA
      (T.twistedBoundary ρ₁ γ) hB hAB (fun n => (T.pairSumEquiv n).trans (e n)) e₀ e₁
      T.numVertices (T.eq_zero_of_numVertices_lt e)).2

/-- **The twisted torsion commutes with homomorphisms of fields.**  Let `σ : F → F'` be a
homomorphism of fields and `ρ`, `ρ'` representations over `F` and `F'` with
`ρ' g i j = σ (ρ g i j)`.  If the twisted chain complex of `ρ` is acyclic, so is that of `ρ'`,
and its torsion is the image under `σ` of the torsion of `ρ`, for the same lifts and the same
order of the basis. -/
theorem twistedTorsion_map {F F' : Type} [Field F] [Field F'] (σ : F →+* F') {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F)
    (ρ' : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F')
    (hρ : ∀ g i j, (ρ' g : Matrix (Fin k) (Fin k) F') i j =
      σ ((ρ g : Matrix (Fin k) (Fin k) F) i j))
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (hC : (T.twistedChainComplex ρ γ).Acyclic) :
    (T.twistedChainComplex ρ' γ).Acyclic ∧
      ∀ {N : ℕ → ℕ} (e : ∀ n, T.Simplex n × Fin k ≃ Fin (N n)),
        T.twistedTorsion ρ' γ e = σ (T.twistedTorsion ρ γ e) := by
  have hfun : T.twistedBoundary ρ' γ = fun n => (T.twistedBoundary ρ γ n).map σ :=
    funext fun n => T.twistedBoundary_eq_map σ ρ ρ' hρ γ n
  have hM := T.twistedBoundary_mul_twistedBoundary ρ γ
  have hM' := T.twistedBoundary_mul_twistedBoundary ρ' γ
  refine ⟨?_, fun {N} e => ?_⟩
  · exact ((Torsion.acyclicTorsion_matrixComplex_of_eq hfun hM'
      (Torsion.map_mul_map_eq_zero σ hM) fun n => Fintype.equivFin _).1).2
      (Torsion.acyclicTorsion_matrixComplex_map σ (T.twistedBoundary ρ γ) hM
        (fun n => Fintype.equivFin _) T.numVertices
        (T.eq_zero_of_numVertices_lt (fun n => Fintype.equivFin _)) hC).1
  · exact ((Torsion.acyclicTorsion_matrixComplex_of_eq hfun hM'
      (Torsion.map_mul_map_eq_zero σ hM) e).2).trans
      (Torsion.acyclicTorsion_matrixComplex_map σ (T.twistedBoundary ρ γ) hM e T.numVertices
        (T.eq_zero_of_numVertices_lt e) hC).2

end TriangulationB
