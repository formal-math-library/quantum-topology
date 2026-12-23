/-
The torsion of a complex of matrices of length three over a field, as a quotient of three
determinants.
-/
import Canon.Lemmas.Torsion.AppendSingle
import Canon.Lemmas.Torsion.Contraction

/-!
# The torsion of a complex of length three

Let `M 0`, `M 1`, `M 2` be matrices over a field with `M i * M (i + 1) = 0`: a complex
`C_3 → C_2 → C_1 → C_0` of coordinate spaces of the dimensions `N 3`, `N 2`, `N 1`, `N 0`, with
`∂ : C_{i+1} → C_i` the multiplication by `M i`.  Suppose that `∂ : C_1 → C_0` is onto, that
`∂ : C_3 → C_2` is injective and that `N 1 = r + N 0`, `N 2 = N 3 + r`.  For index sequences
`s₁` of `N 0` columns of `M 0` and `s₂` of `r` columns of `M 1` put

* `D₀ = det (M 0 | s₁)`, the minor of `M 0` on the columns `s₁`;
* `D₁ = det [M 1 | s₂ , E_{s₁}]`, the columns `s₂` of `M 1` followed by the standard basis
  vectors with the indices `s₁`;
* `D₂ = det [M 2 , E_{s₂}]`, the columns of `M 2` followed by the standard basis vectors with
  the indices `s₂`.

Then the torsion `τ` of the complex in the standard bases, which is `0` when the complex is not
acyclic, satisfies `τ * D₀ * D₂ = D₁`.

If `D₁ ≠ 0`, then `D₀ ≠ 0` and `D₂ ≠ 0`, the standard basis vectors with the indices `s₁`,
`s₂` and all those of degree `3` are auxiliary sequences for the torsion, the complex is
acyclic and `τ = D₀⁻¹ D₁ D₂⁻¹`.  If `D₁ = 0` and `D₀ D₂ ≠ 0`, the complex is not acyclic.

## Main results

* `Torsion.appendSingleMatrix_mulVec`: the product of `[u | E_t]` with a vector.
* `Torsion.bracket_matrixBasis_refl`, `Torsion.bracket_append_single`: determinants of
  sequences of vectors in the standard basis of a complex of matrices.
* `Torsion.acyclic_of_bracket_ne_zero`: a complex with sequences `b` for which the sequences
  `∂(b_{i+1}) b_i` have non-zero determinants is acyclic.
* `Torsion.det_submatrix_ne_zero_of_det_appendSingleMatrix_ne_zero`,
  `Torsion.det_appendSingleMatrix_ne_zero_of_injective`,
  `Torsion.det_appendSingleMatrix_ne_zero_of_exact`: the three determinants are non-zero
  together.
* `Torsion.acyclicTorsion_matrixComplex_mul_det_mul_det`: the formula `τ * D₀ * D₂ = D₁`.
-/

open CategoryTheory

namespace Torsion

universe u v

section AppendSingle

variable {R : Type*} [CommRing R] {n p q : ℕ} (h : p + q = n) (u : Fin p → Fin n → R)
  (t : Fin q → Fin n)

/-- The product of `[u | E_t]` with a vector: the combination of the vectors `u a` with the
first coordinates plus the combination of the standard basis vectors with the last ones. -/
theorem appendSingleMatrix_mulVec (α : Fin p → R) (β : Fin q → R) :
    (appendSingleMatrix h u t).mulVec (fun j => Fin.append α β (Fin.cast h.symm j)) =
      (Matrix.of fun i a => u a i).mulVec α +
        ((1 : Matrix (Fin n) (Fin n) R).submatrix id t).mulVec β := by
  subst h
  funext i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, appendSingleMatrix, Matrix.one_apply]

omit [CommRing R] in
/-- Every vector is the concatenation of its first and its last coordinates. -/
theorem exists_eq_append_cast (x : Fin n → R) :
    ∃ (α : Fin p → R) (β : Fin q → R), x = fun j => Fin.append α β (Fin.cast h.symm j) := by
  subst h
  refine ⟨fun a => x (Fin.castAdd q a), fun a => x (Fin.natAdd p a), ?_⟩
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp

/-- The concatenation of two zero vectors is zero. -/
theorem append_cast_zero :
    (fun j => Fin.append (0 : Fin p → R) (0 : Fin q → R) (Fin.cast h.symm j)) = 0 := by
  subst h
  funext j
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j <;> simp

/-- A concatenation of two vectors is zero only if both are. -/
theorem append_cast_eq_zero {α : Fin p → R} {β : Fin q → R}
    (hx : (fun j => Fin.append α β (Fin.cast h.symm j)) = 0) : α = 0 ∧ β = 0 := by
  subst h
  constructor
  · funext a
    simpa using congrFun hx (Fin.castAdd q a)
  · funext a
    simpa using congrFun hx (Fin.natAdd p a)

/-- With no columns before them, the standard basis vectors in their order form the identity
matrix. -/
theorem appendSingleMatrix_zero_id {m : ℕ} (h0 : 0 + m = m) (u0 : Fin 0 → Fin m → R) :
    appendSingleMatrix h0 u0 id = 1 := by
  ext i j
  have hj : Fin.cast h0.symm j = Fin.natAdd 0 j := Fin.ext (by simp)
  rw [appendSingleMatrix, Matrix.of_apply, hj, Fin.addCases_right, Matrix.one_apply]
  rfl

end AppendSingle

section Standard

variable {F : Type u} [Field F] {N : ℕ → ℕ}
  (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hM : ∀ i, M i * M (i + 1) = 0)

/-- The determinant of a sequence of vectors in the standard basis of a complex of matrices is
the determinant of the matrix of their coordinates. -/
theorem bracket_matrixBasis_refl (i : ℕ) {N' : ℕ} (h : N i = N')
    (v : Fin N' → (matrixComplex M hM).X i) :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) i) v =
      (Matrix.of fun a b => (v (Fin.cast h b) : Fin (N i) → F) a).det := by
  unfold bracket
  rw [dif_pos h, Module.Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  exact (Module.Basis.toMatrix_apply _ _ _ _).trans
    (matrixBasis_repr M hM (fun _ => Equiv.refl _) i (v (Fin.cast h b)) a)

/-- The determinant, in the standard basis, of a sequence of vectors followed by standard basis
vectors is the determinant of the matrix `[u | E_t]`. -/
theorem bracket_append_single (i : ℕ) {p q : ℕ} (h : p + q = N i)
    (u : Fin p → (Fin (N i) → F)) (t : Fin q → Fin (N i)) :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) i)
        (Fin.append (u : Fin p → (matrixComplex M hM).X i)
          (fun a => (Pi.single (t a) (1 : F) : Fin (N i) → F))) =
      (appendSingleMatrix h u t).det := by
  rw [bracket_matrixBasis_refl M hM i h.symm]
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  rw [Matrix.of_apply, appendSingleMatrix, Matrix.of_apply]
  generalize Fin.cast h.symm b = x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) x
  · rw [Fin.addCases_left]
    exact congrFun (Fin.append_left _ _ j) a
  · rw [Fin.addCases_right]
    exact (congrFun (Fin.append_right _ _ j) a).trans (Pi.single_apply (t j) (1 : F) a)

end Standard

section Acyclic

variable {F : Type u} [Field F]

/-- A complex with sequences `b`, `b_0` empty, for which the sequences `∂(b_{i+1}) b_i` have
non-zero determinants is acyclic. -/
theorem acyclic_of_bracket_ne_zero {C : ChainComplex (ModuleCat.{v} F) ℕ} {n : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (n i)) F (C.X i)) {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → C.X i)
    (z : ∀ i, Fin 0 → C.cycles i) (hr : r 0 = 0)
    (hne : ∀ i, bracket (c i) (juxtaposed C b z (i + 1) i) ≠ 0) : C.Acyclic := by
  have hbasis := fun i => linearIndependent_and_span_of_bracket_ne_zero (c i) _ (hne i)
  refine acyclic_of_subsingleton_homology C fun i => ?_
  have hsp := span_homologyπ_of_adapted (b := b) (z := z) hr (fun i => (hbasis i).1)
    (fun i => (hbasis i).2) i
  have hempty : (Set.range fun j : Fin 0 => (C.homologyπ i).hom (z i j)) = ∅ :=
    Set.range_eq_empty _
  rw [hempty, Submodule.span_empty] at hsp
  have hzero : ∀ ξ : C.homology i, ξ = 0 := fun ξ => (Submodule.mem_bot F).1 (hsp trivial)
  exact ⟨fun ξ η => (hzero ξ).trans (hzero η).symm⟩

variable {N : ℕ → ℕ} (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F)
  (hM : ∀ i, M i * M (i + 1) = 0)

/-- An acyclic complex of matrices is exact in the positive degrees: a vector killed by a
matrix of the sequence is in the image of the next one. -/
theorem exists_mulVec_eq_of_acyclic_of_mulVec_eq_zero (hC : (matrixComplex M hM).Acyclic)
    (i : ℕ) (x : Fin (N (i + 1)) → F) (hx : (M i).mulVec x = 0) :
    ∃ y : Fin (N (i + 1 + 1)) → F, (M (i + 1)).mulVec y = x := by
  obtain ⟨y, hy⟩ := exists_cycle_of_d_eq_zero (matrixComplex M hM) i x
    ((matrixComplex_d_apply M hM i x).trans hx)
  have h0 : ((matrixComplex M hM).homologyπ (i + 1)).hom y = 0 :=
    (subsingleton_homology_of_acyclic (matrixComplex M hM) hC (i + 1)).elim _ _
  obtain ⟨w, hw⟩ := (homologyπ_eq_zero_iff (matrixComplex M hM) (i + 1) y).1 h0
  exact ⟨w, (matrixComplex_d_apply M hM (i + 1) w).symm.trans (hw.trans hy)⟩

end Acyclic

section Minors

variable {F : Type*} [Field F]

/-- A square matrix over a field has non-zero determinant exactly when no non-zero vector is
killed by it. -/
theorem det_ne_zero_iff_forall_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} : A.det ≠ 0 ↔ ∀ x, A.mulVec x = 0 → x = 0 := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  exact injective_iff_map_eq_zero A.mulVecLin

/-- A square matrix over a field has non-zero determinant exactly when every vector is in its
image. -/
theorem det_ne_zero_iff_surjective_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m F} : A.det ≠ 0 ↔ Function.Surjective A.mulVec := by
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, Matrix.mulVec_surjective_iff_isUnit]

variable {n p q : ℕ}

/-- The product of a matrix with a combination of standard basis vectors is the combination of
its columns. -/
theorem mulVec_one_submatrix_mulVec {a : ℕ} (P : Matrix (Fin a) (Fin n) F) (t : Fin q → Fin n)
    (β : Fin q → F) :
    P.mulVec (((1 : Matrix (Fin n) (Fin n) F).submatrix id t).mulVec β) =
      (P.submatrix id t).mulVec β := by
  rw [Matrix.mulVec_mulVec]
  congr 1
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- Let `P U = 0` with `P` onto. If the columns of `U` followed by the standard basis vectors
with the indices `t` form an invertible matrix, then the columns of `P` with the indices `t`
form an invertible matrix. -/
theorem det_submatrix_ne_zero_of_det_appendSingleMatrix_ne_zero (h : p + q = n)
    (P : Matrix (Fin q) (Fin n) F) (U : Matrix (Fin n) (Fin p) F) (t : Fin q → Fin n)
    (hPU : P * U = 0) (hP : Function.Surjective P.mulVec)
    (hA : (appendSingleMatrix h (fun a i => U i a) t).det ≠ 0) :
    (P.submatrix id t).det ≠ 0 := by
  rw [det_ne_zero_iff_surjective_mulVec] at hA ⊢
  intro y
  obtain ⟨x, rfl⟩ := hP y
  obtain ⟨w, rfl⟩ := hA x
  obtain ⟨α, β, rfl⟩ := exists_eq_append_cast h w
  refine ⟨β, ?_⟩
  rw [appendSingleMatrix_mulVec, Matrix.mulVec_add, mulVec_one_submatrix_mulVec,
    Matrix.mulVec_mulVec]
  have hU : (Matrix.of fun i a => U i a) = U := rfl
  rw [hU, hPU, Matrix.zero_mulVec, zero_add]

variable {n₁ n₂ p₂ q₁ q₂ : ℕ}

/-- Let `W V = 0` with `V` injective. If the columns of `W` with the indices `t₂` followed by
the standard basis vectors with the indices `t₁` form an invertible matrix, then so do the
columns of `V` followed by the standard basis vectors with the indices `t₂`. -/
theorem det_appendSingleMatrix_ne_zero_of_injective (h₁ : q₂ + q₁ = n₁) (h₂ : p₂ + q₂ = n₂)
    (W : Matrix (Fin n₁) (Fin n₂) F) (V : Matrix (Fin n₂) (Fin p₂) F) (t₁ : Fin q₁ → Fin n₁)
    (t₂ : Fin q₂ → Fin n₂) (hWV : W * V = 0) (hV : Function.Injective V.mulVec)
    (hA : (appendSingleMatrix h₁ (fun a i => W i (t₂ a)) t₁).det ≠ 0) :
    (appendSingleMatrix h₂ (fun a i => V i a) t₂).det ≠ 0 := by
  rw [det_ne_zero_iff_forall_mulVec] at hA ⊢
  intro w hw
  obtain ⟨α, β, rfl⟩ := exists_eq_append_cast h₂ w
  rw [appendSingleMatrix_mulVec] at hw
  have hV' : (Matrix.of fun i a => V i a) = V := rfl
  rw [hV'] at hw
  -- the second block vanishes
  have h1 : (W.submatrix id t₂).mulVec β = 0 := by
    have h := congrArg W.mulVec hw
    rwa [Matrix.mulVec_add, Matrix.mulVec_mulVec, hWV, Matrix.zero_mulVec, zero_add,
      mulVec_one_submatrix_mulVec, Matrix.mulVec_zero] at h
  have h2 : (appendSingleMatrix h₁ (fun a i => W i (t₂ a)) t₁).mulVec
      (fun j => Fin.append β (0 : Fin q₁ → F) (Fin.cast h₁.symm j)) = 0 := by
    rw [appendSingleMatrix_mulVec, Matrix.mulVec_zero, add_zero]
    exact h1
  obtain ⟨hβ, -⟩ := append_cast_eq_zero h₁ (hA _ h2)
  -- the first block vanishes
  subst hβ
  rw [Matrix.mulVec_zero, add_zero] at hw
  have hα : α = 0 := hV (hw.trans (Matrix.mulVec_zero V).symm)
  subst hα
  exact append_cast_zero h₂

/-- Let `P W = 0`, and suppose that every vector killed by `W` is in the image of `V`.  If the
columns of `P` with the indices `t₁` form an invertible matrix, and the columns of `V` followed
by the standard basis vectors with the indices `t₂` form an invertible matrix, then so do the
columns of `W` with the indices `t₂` followed by the standard basis vectors with the indices
`t₁`. -/
theorem det_appendSingleMatrix_ne_zero_of_exact (h₁ : q₂ + q₁ = n₁) (h₂ : p₂ + q₂ = n₂)
    (P : Matrix (Fin q₁) (Fin n₁) F) (W : Matrix (Fin n₁) (Fin n₂) F)
    (V : Matrix (Fin n₂) (Fin p₂) F) (t₁ : Fin q₁ → Fin n₁) (t₂ : Fin q₂ → Fin n₂)
    (hPW : P * W = 0) (hex : ∀ x, W.mulVec x = 0 → ∃ y, V.mulVec y = x)
    (h0 : (P.submatrix id t₁).det ≠ 0)
    (hA : (appendSingleMatrix h₂ (fun a i => V i a) t₂).det ≠ 0) :
    (appendSingleMatrix h₁ (fun a i => W i (t₂ a)) t₁).det ≠ 0 := by
  rw [det_ne_zero_iff_forall_mulVec] at h0 hA ⊢
  intro w hw
  obtain ⟨α, β, rfl⟩ := exists_eq_append_cast h₁ w
  rw [appendSingleMatrix_mulVec] at hw
  have hW' : (Matrix.of fun i a => W i (t₂ a)) = W.submatrix id t₂ := rfl
  rw [hW'] at hw
  -- the second block vanishes
  have hβ : β = 0 := by
    refine h0 β ?_
    have h := congrArg P.mulVec hw
    rwa [Matrix.mulVec_add, ← mulVec_one_submatrix_mulVec W t₂ α, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, hPW, Matrix.zero_mul, Matrix.zero_mulVec,
      zero_add, mulVec_one_submatrix_mulVec, Matrix.mulVec_zero] at h
  subst hβ
  rw [Matrix.mulVec_zero, add_zero, ← mulVec_one_submatrix_mulVec W t₂ α] at hw
  -- the first block vanishes
  obtain ⟨y, hy⟩ := hex _ hw
  have h2 : (appendSingleMatrix h₂ (fun a i => V i a) t₂).mulVec
      (fun j => Fin.append y (-α) (Fin.cast h₂.symm j)) = 0 := by
    rw [appendSingleMatrix_mulVec]
    have hV' : (Matrix.of fun i a => V i a) = V := rfl
    rw [hV', hy, Matrix.mulVec_neg, add_neg_cancel]
  obtain ⟨-, hα⟩ := append_cast_eq_zero h₂ (hA _ h2)
  have hα' : α = 0 := neg_eq_zero.1 hα
  subst hα'
  exact append_cast_zero h₁

end Minors

namespace ThreeTerm

/-- The lengths `(0, a, b, c, 0, 0, …)` of the auxiliary sequences of a complex of length
three. -/
def rank (a b c : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => a
  | 2 => b
  | 3 => c
  | _ + 4 => 0

variable {F : Type u} [Field F] {N : ℕ → ℕ}
  (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hM : ∀ i, M i * M (i + 1) = 0) {r : ℕ}
  (s₁ : Fin (N 0) → Fin (N 1)) (s₂ : Fin r → Fin (N 2))

/-- The auxiliary sequences of a complex of matrices of length three: the standard basis
vectors with the indices `s₁` in degree `1`, those with the indices `s₂` in degree `2`, and all
the standard basis vectors in degree `3`. -/
noncomputable def seq : ∀ i, Fin (rank (N 0) r (N 3) i) → (matrixComplex M hM).X i
  | 0 => Fin.elim0
  | 1 => fun j => (Pi.single (s₁ j) (1 : F) : Fin (N 1) → F)
  | 2 => fun j => (Pi.single (s₂ j) (1 : F) : Fin (N 2) → F)
  | 3 => fun j => (Pi.single j (1 : F) : Fin (N 3) → F)
  | _ + 4 => Fin.elim0

/-- The empty sequences of cycles. -/
def cyc : ∀ i, Fin 0 → (matrixComplex M hM).cycles i :=
  fun _ j => j.elim0

/-- The determinant in degree `0`. -/
theorem bracket_zero :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) 0)
        (juxtaposed (matrixComplex M hM) (seq M hM s₁ s₂) (cyc M hM) 1 0) =
      ((M 0).submatrix id s₁).det := by
  refine (congrArg (bracket _) (juxtaposed_eq_append (matrixComplex M hM) (seq M hM s₁ s₂)
    (cyc M hM) 0)).trans ?_
  refine (bracket_append_of_eq_zero _ _ _ rfl).trans ?_
  refine (bracket_matrixBasis_refl M hM 0 rfl _).trans ?_
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  have h1 : boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 1 0 b =
      (M 0).mulVec (Pi.single (s₁ b) 1) := matrixComplex_d_apply M hM 0 _
  exact (congrFun h1 a).trans (congrFun (Matrix.mulVec_single_one (M 0) (s₁ b)) a)

/-- The determinant in degree `1`. -/
theorem bracket_one (h₁ : r + N 0 = N 1) :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) 1)
        (juxtaposed (matrixComplex M hM) (seq M hM s₁ s₂) (cyc M hM) 2 1) =
      (appendSingleMatrix h₁ (fun a i => M 1 i (s₂ a)) s₁).det := by
  refine (congrArg (bracket _) (juxtaposed_eq_append (matrixComplex M hM) (seq M hM s₁ s₂)
    (cyc M hM) 1)).trans ?_
  have hu : boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 2 1 =
      fun a i => M 1 i (s₂ a) := by
    funext a
    have h1 : boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 2 1 a =
        (M 1).mulVec (Pi.single (s₂ a) 1) := matrixComplex_d_apply M hM 1 _
    exact h1.trans (Matrix.mulVec_single_one (M 1) (s₂ a))
  rw [hu]
  exact bracket_append_single M hM 1 h₁ (fun a i => M 1 i (s₂ a)) s₁

/-- The determinant in degree `2`. -/
theorem bracket_two (h₂ : N 3 + r = N 2) :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) 2)
        (juxtaposed (matrixComplex M hM) (seq M hM s₁ s₂) (cyc M hM) 3 2) =
      (appendSingleMatrix h₂ (fun a i => M 2 i a) s₂).det := by
  refine (congrArg (bracket _) (juxtaposed_eq_append (matrixComplex M hM) (seq M hM s₁ s₂)
    (cyc M hM) 2)).trans ?_
  have hu : boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 3 2 =
      fun a i => M 2 i a := by
    funext a
    have h1 : boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 3 2 a =
        (M 2).mulVec (Pi.single a 1) := matrixComplex_d_apply M hM 2 _
    exact h1.trans (Matrix.mulVec_single_one (M 2) a)
  rw [hu]
  exact bracket_append_single M hM 2 h₂ (fun a i => M 2 i a) s₂

/-- The determinant in degree `3`. -/
theorem bracket_three :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) 3)
        (juxtaposed (matrixComplex M hM) (seq M hM s₁ s₂) (cyc M hM) 4 3) = 1 := by
  refine (congrArg (bracket _) (juxtaposed_eq_append (matrixComplex M hM) (seq M hM s₁ s₂)
    (cyc M hM) 3)).trans ?_
  refine (bracket_append_single M hM 3 (zero_add (N 3))
    (boundarySeq (matrixComplex M hM) (seq M hM s₁ s₂) 4 3) id).trans ?_
  exact (congrArg Matrix.det (appendSingleMatrix_zero_id (zero_add (N 3)) _)).trans
    Matrix.det_one

/-- The determinants in the degrees above `3`. -/
theorem bracket_add_four (hN : ∀ i, 3 < i → N i = 0) (i : ℕ) :
    bracket (matrixBasis M hM (fun _ => Equiv.refl _) (i + 4))
        (juxtaposed (matrixComplex M hM) (seq M hM s₁ s₂) (cyc M hM) (i + 5) (i + 4)) = 1 := by
  have h0 : N (i + 4) = 0 := hN (i + 4) (by omega)
  refine (bracket_matrixBasis_refl M hM (i + 4) h0 _).trans ?_
  have : IsEmpty (Fin (N (i + 4))) := by
    rw [h0]
    infer_instance
  exact Matrix.det_isEmpty

end ThreeTerm

/-- **The torsion of a complex of length three.**  Let `M 0`, `M 1`, `M 2` be matrices over a
field that form a complex `C_3 → C_2 → C_1 → C_0` whose first differential `M 0` is onto and
whose last differential `M 2` is injective, with `N 1 = r + N 0` and `N 2 = N 3 + r`.  For
sequences `s₁` of `N 0` indices of degree `1` and `s₂` of `r` indices of degree `2`, the
torsion `τ` of the complex in the standard bases satisfies

`τ * det (M 0 | s₁) * det [M 2 , E_{s₂}] = det [M 1 | s₂ , E_{s₁}]`.

Both sides vanish when the complex is not acyclic. -/
theorem acyclicTorsion_matrixComplex_mul_det_mul_det {F : Type u} [Field F] {N : ℕ → ℕ}
    (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hM : ∀ i, M i * M (i + 1) = 0)
    (hN : ∀ i, 3 < i → N i = 0) {r : ℕ} (h₁ : r + N 0 = N 1) (h₂ : N 3 + r = N 2)
    (hsurj : Function.Surjective (M 0).mulVec) (hinj : Function.Injective (M 2).mulVec)
    (s₁ : Fin (N 0) → Fin (N 1)) (s₂ : Fin r → Fin (N 2)) :
    acyclicTorsion (matrixComplex M hM) (matrixBasis M hM fun _ => Equiv.refl _) *
        ((M 0).submatrix id s₁).det * (appendSingleMatrix h₂ (fun a i => M 2 i a) s₂).det =
      (appendSingleMatrix h₁ (fun a i => M 1 i (s₂ a)) s₁).det := by
  by_cases hD1 : (appendSingleMatrix h₁ (fun a i => M 1 i (s₂ a)) s₁).det = 0
  · -- the right-hand side vanishes: so does a determinant on the left, or the torsion
    rw [hD1]
    by_cases h0 : ((M 0).submatrix id s₁).det = 0
    · rw [h0, mul_zero, zero_mul]
    by_cases h2 : (appendSingleMatrix h₂ (fun a i => M 2 i a) s₂).det = 0
    · rw [h2, mul_zero]
    have hnot : ¬(matrixComplex M hM).Acyclic := fun hC =>
      det_appendSingleMatrix_ne_zero_of_exact h₁ h₂ (M 0) (M 1) (M 2) s₁ s₂ (hM 0)
        (exists_mulVec_eq_of_acyclic_of_mulVec_eq_zero M hM hC 1) h0 h2 hD1
    rw [acyclicTorsion_of_not_acyclic _ hnot, zero_mul, zero_mul]
  · have hPU : M 0 * (M 1).submatrix id s₂ = 0 := by
      ext i j
      have h := congrFun (congrFun (hM 0) i) (s₂ j)
      simpa [Matrix.mul_apply] using h
    have h0 : ((M 0).submatrix id s₁).det ≠ 0 :=
      det_submatrix_ne_zero_of_det_appendSingleMatrix_ne_zero h₁ (M 0)
        ((M 1).submatrix id s₂) s₁ hPU hsurj hD1
    have h2 : (appendSingleMatrix h₂ (fun a i => M 2 i a) s₂).det ≠ 0 :=
      det_appendSingleMatrix_ne_zero_of_injective h₁ h₂ (M 1) (M 2) s₁ s₂ (hM 1) hinj hD1
    have hne : ∀ i, bracket (matrixBasis M hM (fun _ => Equiv.refl _) i)
        (juxtaposed (matrixComplex M hM) (ThreeTerm.seq M hM s₁ s₂) (ThreeTerm.cyc M hM)
          (i + 1) i) ≠ 0 := by
      intro i
      match i with
      | 0 =>
        rw [ThreeTerm.bracket_zero]
        exact h0
      | 1 =>
        rw [ThreeTerm.bracket_one M hM s₁ s₂ h₁]
        exact hD1
      | 2 =>
        rw [ThreeTerm.bracket_two M hM s₁ s₂ h₂]
        exact h2
      | 3 =>
        rw [ThreeTerm.bracket_three]
        exact one_ne_zero
      | i + 4 =>
        rw [ThreeTerm.bracket_add_four M hM s₁ s₂ hN i]
        exact one_ne_zero
    have hC : (matrixComplex M hM).Acyclic :=
      acyclic_of_bracket_ne_zero _ (ThreeTerm.seq M hM s₁ s₂) (ThreeTerm.cyc M hM) rfl hne
    have hs := isSplitting_of_bracket_ne_zero (matrixBasis M hM fun _ => Equiv.refl _)
      (emptyHomologyBasis _ hC) (ThreeTerm.seq M hM s₁ s₂) (ThreeTerm.cyc M hM) rfl hne
    rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC), torsion_eq_prod hs _ 3 hN,
      Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_one, ThreeTerm.bracket_zero, ThreeTerm.bracket_one M hM s₁ s₂ h₁,
      ThreeTerm.bracket_two M hM s₁ s₂ h₂, ThreeTerm.bracket_three]
    norm_num
    field_simp

end Torsion
