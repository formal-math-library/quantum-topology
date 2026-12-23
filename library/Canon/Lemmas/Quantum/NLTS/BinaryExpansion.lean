import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.InformationTheory.Hamming
import Mathlib.RingTheory.Trace.Basic

/-!
# Binary expansion of a pair of orthogonal matrices

A pair of orthogonal check matrices over a finite field of characteristic `2` becomes a pair of
orthogonal binary matrices by writing the coordinates of one side in a basis and those of the
other in the trace-dual basis. Sparseness and clustering are kept up to the degree of the field.

## Main results

* `Quantum.NLTS.exists_binary_expansion`: the expansion with its properties.
-/

open Finset Matrix

namespace Quantum.NLTS

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

/-- A low-weight vector is, up to the row space of `H'`, of weight at most `c₁` times the number
of the checks of `H` that it violates, low weight meaning at most `c₂` times the length. -/
def IsClustering {R : Type*} [Semiring R] [DecidableEq R] {ρ ρ' Q : Type*} [Fintype ρ]
    [Fintype ρ'] [Fintype Q] (H : Matrix ρ Q R) (H' : Matrix ρ' Q R) (c₁ c₂ : ℝ) : Prop :=
  ∀ x : Q → R, (hammingNorm x : ℝ) ≤ c₂ * Fintype.card Q →
    ∃ u : ρ' → R, (hammingNorm (x + u ᵥ* H') : ℝ) ≤ c₁ * (hammingNorm (H *ᵥ x) : ℝ)

/-- The Hamming norm does not depend on the names of the coordinates. -/
theorem hammingNorm_comp_equiv {R α β : Type*} [Zero R] [DecidableEq R] [Fintype α] [Fintype β]
    (g : α ≃ β) (y : β → R) : hammingNorm (y ∘ g) = hammingNorm y := by
  simp only [hammingNorm]
  exact card_equiv g (by simp)

/-- Clustering does not depend on the names of the rows and columns. -/
theorem IsClustering.reindex {R : Type*} [Semiring R] [DecidableEq R] {ρ ρ' Q σ σ' P : Type*}
    [Fintype ρ] [Fintype ρ'] [Fintype Q] [Fintype σ] [Fintype σ'] [Fintype P]
    {H : Matrix ρ Q R} {H' : Matrix ρ' Q R} {c₁ c₂ : ℝ} (h : IsClustering H H' c₁ c₂)
    (e : ρ ≃ σ) (e' : ρ' ≃ σ') (f : Q ≃ P) :
    IsClustering (Matrix.reindex e f H) (Matrix.reindex e' f H') c₁ c₂ := by
  intro x hx
  obtain ⟨u, hu⟩ := h (x ∘ f) (by rwa [hammingNorm_comp_equiv, Fintype.card_congr f])
  refine ⟨u ∘ e'.symm, ?_⟩
  have h1 : (Matrix.reindex e f H *ᵥ x) ∘ e = H *ᵥ (x ∘ f) := by
    ext r
    simp [mulVec, dotProduct, ← f.sum_comp]
  have h2 : (x + (u ∘ e'.symm) ᵥ* Matrix.reindex e' f H') ∘ f = x ∘ f + u ᵥ* H' := by
    ext q
    simp [vecMul, dotProduct, ← e'.sum_comp]
  rwa [← hammingNorm_comp_equiv f, h2, ← hammingNorm_comp_equiv e (Matrix.reindex e f H *ᵥ x),
    h1]

variable {m : ℕ}

/-- The binary matrix of `H` when each row is tested against a basis `b` and each coordinate is
written in the basis `c`. -/
noncomputable def binMatrix {ρ Q : Type*} (b c : Fin m → F) (H : Matrix ρ Q F) :
    Matrix (ρ × Fin m) (Q × Fin m) (ZMod 2) :=
  Matrix.of fun ri ql => Algebra.trace (ZMod 2) F (b ri.2 * H ri.1 ql.1 * c ql.2)

omit [Fintype F] in
/-- Each row of the binary matrix has weight at most `m` times that of the original row. -/
theorem hammingNorm_binMatrix_row_le {ρ Q : Type*} [Fintype Q] (b c : Fin m → F)
    (H : Matrix ρ Q F) (r : ρ × Fin m) :
    hammingNorm (binMatrix b c H r) ≤ m * hammingNorm (H r.1) := by
  classical
  calc hammingNorm (binMatrix b c H r)
      ≤ #(({q | H r.1 q ≠ 0} : Finset Q) ×ˢ (univ : Finset (Fin m))) := card_le_card fun ql h => by
        have h' := (mem_filter.1 h).2
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
        exact fun h0 => h' (by simp [binMatrix, h0])
    _ = m * hammingNorm (H r.1) := by simp [hammingNorm, mul_comm]

omit [Fintype F] in
/-- Each column of the binary matrix has weight at most `m` times that of the original column. -/
theorem hammingNorm_binMatrix_col_le {ρ Q : Type*} [Fintype ρ] (b c : Fin m → F)
    (H : Matrix ρ Q F) (q : Q × Fin m) :
    hammingNorm ((binMatrix b c H).col q) ≤ m * hammingNorm (H.col q.1) := by
  calc hammingNorm ((binMatrix b c H).col q)
      ≤ #(({r | H r q.1 ≠ 0} : Finset ρ) ×ˢ (univ : Finset (Fin m))) := card_le_card fun ri h => by
        have h' := (mem_filter.1 h).2
        simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
        exact fun h0 => h' (by simp [binMatrix, h0])
    _ = m * hammingNorm (H.col q.1) := by
        simp [hammingNorm, mul_comm, col_apply]
        left; rfl

omit [Fintype F] [DecidableEq F] in
/-- Binary expansion of orthogonal pairs: in trace-dual bases the matrices stay orthogonal. -/
theorem binMatrix_mul_transpose {ρ ρ' Q : Type*} [Fintype Q] (b : Fin m → F) (c d : Fin m → F)
    (hcd : ∀ z, ∑ l, Algebra.trace (ZMod 2) F (z * d l) • c l = z)
    {H : Matrix ρ Q F} {H' : Matrix ρ' Q F} (h : H * H'ᵀ = 0) :
    binMatrix b c H * (binMatrix b d H')ᵀ = 0 := by
  ext ⟨r, i⟩ ⟨s, j⟩
  have key : ∀ y z : F, ∑ l, Algebra.trace (ZMod 2) F (y * c l) *
      Algebra.trace (ZMod 2) F (z * d l) = Algebra.trace (ZMod 2) F (y * z) := fun y z => by
    conv_rhs => rw [← hcd z]
    rw [mul_sum, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul, mul_comm]
  have h0 := congrFun (congrFun h r) s
  simp only [Matrix.mul_apply, transpose_apply, Matrix.zero_apply] at h0
  simp only [Matrix.mul_apply, transpose_apply, binMatrix, of_apply, Matrix.zero_apply,
    Fintype.sum_prod_type, key, ← map_sum]
  rw [sum_congr rfl (g := fun q => b i * b j * (H r q * H' s q)) fun q _ => by ring, ← mul_sum,
    h0, mul_zero, map_zero]

omit [Fintype F] in
/-- Clustering passes to the binary expansion, with constants changed by the factor `m`. -/
theorem IsClustering.binMatrix {ρ ρ' Q : Type*} [Fintype ρ] [Fintype ρ'] [Fintype Q]
    (hm : 0 < m) (b : Module.Basis (Fin m) (ZMod 2) F) (c : Module.Basis (Fin m) (ZMod 2) F)
    (d : Fin m → F)
    (hbd : ∀ y, (∀ i, Algebra.trace (ZMod 2) F (b i * y) = 0) → y = 0)
    (hcd : ∀ z, ∑ l, Algebra.trace (ZMod 2) F (z * d l) • c l = z)
    {H : Matrix ρ Q F} {H' : Matrix ρ' Q F} {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (h : IsClustering H H' c₁ c₂) :
    IsClustering (binMatrix b c H) (binMatrix b d H') (m * c₁) (c₂ / m) := by
  classical
  intro v hv
  let x : Q → F := fun q => ∑ l, v (q, l) • c l
  have hxv : hammingNorm x ≤ hammingNorm v := by
    refine (card_le_card ?_).trans (card_image_le (f := Prod.fst))
    intro q hq
    simp only [mem_filter, mem_univ, true_and, x] at hq
    obtain ⟨l, -, hl⟩ := exists_ne_zero_of_sum_ne_zero hq
    exact mem_image.2 ⟨(q, l), by simpa using left_ne_zero_of_smul hl, rfl⟩
  obtain ⟨u, hu⟩ := h x (by
    refine le_trans (by exact_mod_cast hxv) (hv.trans (le_of_eq ?_))
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    field_simp)
  refine ⟨fun si => b.repr (u si.1) si.2, ?_⟩
  set v' := v + (fun si : ρ' × Fin m => b.repr (u si.1) si.2) ᵥ* NLTS.binMatrix b d H' with hv'
  have hdec : ∀ q, ∑ l, v' (q, l) • c l = (x + u ᵥ* H') q := by
    intro q
    simp only [hv', Pi.add_apply, add_smul, sum_add_distrib, x]
    congr 1
    refine Eq.trans ?_ (hcd ((u ᵥ* H') q))
    refine sum_congr rfl fun l _ => congrArg (· • c l) ?_
    simp only [vecMul, dotProduct, NLTS.binMatrix, of_apply, Fintype.sum_prod_type]
    rw [sum_mul, map_sum]
    refine sum_congr rfl fun s _ => ?_
    conv_rhs => rw [← b.sum_repr (u s)]
    rw [sum_mul, sum_mul, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, smul_mul_assoc, map_smul, smul_eq_mul]
  have hv'x : hammingNorm v' ≤ m * hammingNorm (x + u ᵥ* H') := by
    calc hammingNorm v'
        ≤ #(({q | (x + u ᵥ* H') q ≠ 0} : Finset Q) ×ˢ (univ : Finset (Fin m))) :=
          card_le_card fun ql h => by
            obtain ⟨q, l⟩ := ql
            simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h ⊢
            intro h0
            rw [← hdec q] at h0
            exact h (Fintype.linearIndependent_iff.1 c.linearIndependent (fun l => v' (q, l)) h0 l)
      _ = _ := by simp [hammingNorm, mul_comm]
  have hsynd : hammingNorm (H *ᵥ x) ≤ hammingNorm (NLTS.binMatrix b c H *ᵥ v) := by
    refine (card_le_card ?_).trans (card_image_le (f := Prod.fst))
    intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    obtain ⟨i, hi⟩ := not_forall.1 (mt (hbd _) hr)
    refine mem_image.2 ⟨(r, i), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    have he : (NLTS.binMatrix b c H *ᵥ v) (r, i) =
        Algebra.trace (ZMod 2) F (b i * (H *ᵥ x) r) := by
      simp only [mulVec, dotProduct, NLTS.binMatrix, of_apply, Fintype.sum_prod_type, x, mul_sum,
        map_sum, mul_smul_comm, map_smul, smul_eq_mul]
      exact sum_congr rfl fun q _ => sum_congr rfl fun l _ => by rw [mul_assoc, mul_comm]
    rwa [he]
  calc (hammingNorm v' : ℝ) ≤ m * (hammingNorm (x + u ᵥ* H') : ℝ) := by exact_mod_cast hv'x
    _ ≤ m * (c₁ * (hammingNorm (NLTS.binMatrix b c H *ᵥ v) : ℝ)) := by
        gcongr
        exact hu.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsynd) hc₁)
    _ = _ := by ring

/-- **Binary expansion.** An orthogonal pair over a finite field of characteristic `2` of degree
`m` gives an orthogonal binary pair of `m` times the size, with weights at most `m` times as large
and with the clustering of both sides kept up to the factor `m`. -/
theorem exists_binary_expansion {ρ ρ' Q : Type*} [Fintype ρ] [Fintype ρ'] [Fintype Q]
    {H : Matrix ρ Q F} {H' : Matrix ρ' Q F} (h : H * H'ᵀ = 0) {m : ℕ}
    (hm : Module.finrank (ZMod 2) F = m) :
    ∃ (BX : Matrix (ρ × Fin m) (Q × Fin m) (ZMod 2))
      (BZ : Matrix (ρ' × Fin m) (Q × Fin m) (ZMod 2)), BX * BZᵀ = 0 ∧
      (∀ r, hammingNorm (BX r) ≤ m * hammingNorm (H r.1)) ∧
      (∀ r, hammingNorm (BZ r) ≤ m * hammingNorm (H' r.1)) ∧
      (∀ q, hammingNorm (BX.col q) ≤ m * hammingNorm (H.col q.1)) ∧
      (∀ q, hammingNorm (BZ.col q) ≤ m * hammingNorm (H'.col q.1)) ∧
      ∀ c₁ c₂ : ℝ, 0 ≤ c₁ →
        (IsClustering H H' c₁ c₂ → IsClustering BX BZ (m * c₁) (c₂ / m)) ∧
        (IsClustering H' H c₁ c₂ → IsClustering BZ BX (m * c₁) (c₂ / m)) := by
  subst hm
  classical
  let B := Algebra.traceForm (ZMod 2) F
  have hB : B.Nondegenerate := traceForm_nondegenerate (ZMod 2) F
  let b := Module.finBasis (ZMod 2) F
  let d := B.dualBasis hB b
  have hbd : ∀ y, (∀ i, Algebra.trace (ZMod 2) F (b i * y) = 0) → y = 0 := fun y hy => by
    refine d.ext_elem fun i => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, map_zero, Finsupp.zero_apply,
      Algebra.traceForm_apply, mul_comm]
    exact hy i
  have hdd : ∀ i j, Algebra.trace (ZMod 2) F (d i * b j) = if j = i then 1 else 0 := fun i j => by
    rw [← Algebra.traceForm_apply]
    exact LinearMap.BilinForm.apply_dualBasis_left hB b i j
  have hbd' : ∀ z, ∑ l, Algebra.trace (ZMod 2) F (z * d l) • b l = z := fun z => by
    conv_rhs => rw [← b.sum_repr z]
    refine sum_congr rfl fun l _ => congrArg (· • b l) ?_
    conv_lhs => rw [← b.sum_repr z]
    rw [mul_comm, mul_sum, map_sum, sum_eq_single l]
    · rw [mul_smul_comm, map_smul, hdd, if_pos rfl, smul_eq_mul, mul_one]
    · intro i _ hi
      rw [mul_smul_comm, map_smul, hdd, if_neg hi, smul_zero]
    · simp
  have hdb' : ∀ z, ∑ l, Algebra.trace (ZMod 2) F (z * b l) • d l = z := fun z => by
    conv_rhs => rw [← d.sum_repr z]
    refine sum_congr rfl fun l _ => congrArg (· • d l) ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
  exact ⟨binMatrix b b H, binMatrix b d H',
    binMatrix_mul_transpose b b d hbd' h, hammingNorm_binMatrix_row_le _ _ _,
    hammingNorm_binMatrix_row_le _ _ _, hammingNorm_binMatrix_col_le _ _ _,
    hammingNorm_binMatrix_col_le _ _ _, fun c₁ c₂ hc₁ =>
      ⟨fun hc => hc.binMatrix Module.finrank_pos b b d hbd hbd' hc₁,
       fun hc => hc.binMatrix Module.finrank_pos b d b hbd hdb' hc₁⟩⟩

end Quantum.NLTS
