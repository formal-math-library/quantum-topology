/-
The shift and the mapping cone of complexes of matrices, and their torsion.
-/
import Canon.Lemmas.Torsion.MatrixComplex
import Canon.Lemmas.Torsion.Multiplicative

/-!
# The mapping cone of a chain map of complexes of matrices

For complexes of matrices `C = (M i)` and `C' = (M' i)` over a commutative ring, with chain modules
of ranks `N i` and `N' i`, and matrices `f i` of a chain map `C' → C`, this file builds the
shift of `C'` and the mapping cone of `f` as complexes of matrices, and compares the torsions
over a field.

* `Torsion.acyclic_matrixComplex_iff_forall_exists`: a complex of matrices over a field is acyclic
  exactly when it is exact in the elementary sense.
* `Torsion.matrixComplexHom`: chain maps of complexes of matrices.
* `Torsion.shiftRank`, `Torsion.shiftMatrix`: the shift; `Torsion.acyclicTorsion_shiftMatrix`:
  the torsion of the shift of an acyclic complex is the inverse of its torsion.
* `Torsion.coneMatrix`: the mapping cone, with differential `(x, y) ↦ (∂x + (-1)^i f y, ∂y)` on
  `C_{i+1} ⊕ C'_i`; `Torsion.exists_coneMatrix_mulVec_eq_zero`,
  `Torsion.exists_coneMatrix_mulVec_eq`: the cone of a chain map that induces an isomorphism on
  the homology is exact.
* `Torsion.exists_contraction_of_exact`: an exact complex of matrices is contractible.
* `Torsion.acyclic_iff_of_acyclic_cone`: over a field, if the cone is acyclic then `C` is acyclic
  exactly when `C'` is; `Torsion.exists_acyclicTorsion_coneMatrix_eq`: the torsion of the cone
  is, up to the sign, the quotient of the torsions of `C` and `C'`.
-/

open CategoryTheory

namespace Torsion

/-! ### Exactness of a complex of matrices -/

section Exact

universe u

variable {F : Type u} [Field F] {ι : ℕ → Type} [∀ n, Fintype (ι n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)

/-- A complex of matrices is acyclic exactly when its first matrix is onto and every vector killed
by a matrix is in the image of the next one. -/
theorem acyclic_matrixComplex_iff_forall_exists :
    (matrixComplex M hM).Acyclic ↔
      (∀ x : ι 0 → F, ∃ y, (M 0).mulVec y = x) ∧
        ∀ i (x : ι (i + 1) → F), (M i).mulVec x = 0 → ∃ y, (M (i + 1)).mulVec y = x := by
  constructor
  · intro hC
    refine ⟨exists_mulVec_eq_of_acyclic M hM hC, fun i x hx => ?_⟩
    obtain ⟨z, hz⟩ := exists_cycle_of_d_eq_zero (matrixComplex M hM) i x
      ((matrixComplex_d_apply M hM i x).trans hx)
    have hsub := subsingleton_homology_of_acyclic (matrixComplex M hM) hC (i + 1)
    have h0 : ((matrixComplex M hM).homologyπ (i + 1)).hom z = 0 := hsub.elim _ _
    obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff (matrixComplex M hM) (i + 1) z).1 h0
    refine ⟨y, ?_⟩
    rw [← matrixComplex_d_apply M hM (i + 1) y]
    exact hy.trans hz
  · rintro ⟨h0, h1⟩
    apply acyclic_of_subsingleton_homology
    intro i
    have hzero : ∀ ξ : (matrixComplex M hM).homology i, ξ = 0 := by
      intro ξ
      obtain ⟨z, rfl⟩ := homologyπ_surjective (matrixComplex M hM) i ξ
      rw [homologyπ_eq_zero_iff]
      cases i with
      | zero =>
        obtain ⟨y, hy⟩ := h0 (((matrixComplex M hM).iCycles 0).hom z)
        exact ⟨y, (matrixComplex_d_apply M hM 0 y).trans hy⟩
      | succ i =>
        have hz : (M i).mulVec (((matrixComplex M hM).iCycles (i + 1)).hom z) = 0 :=
          (matrixComplex_d_apply M hM i _).symm.trans
            (d_iCycles_apply (matrixComplex M hM) (i + 1) i z)
        obtain ⟨y, hy⟩ := h1 i _ hz
        exact ⟨y, (matrixComplex_d_apply M hM (i + 1) y).trans hy⟩
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩

end Exact

/-! ### Chain maps of complexes of matrices -/

section Hom

universe u

variable {F : Type u} [Field F] {ι ι' : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Fintype (ι' n)]
  (M : ∀ n, Matrix (ι n) (ι (n + 1)) F) (hM : ∀ n, M n * M (n + 1) = 0)
  (M' : ∀ n, Matrix (ι' n) (ι' (n + 1)) F) (hM' : ∀ n, M' n * M' (n + 1) = 0)

/-- The chain map between two complexes of matrices given by linear maps that commute with the
matrices. -/
noncomputable def matrixComplexHom (φ : ∀ n, (ι n → F) →ₗ[F] (ι' n → F))
    (hφ : ∀ n x, φ n ((M n).mulVec x) = (M' n).mulVec (φ (n + 1) x)) :
    matrixComplex M hM ⟶ matrixComplex M' hM' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (φ n)) (fun n => by
    rw [matrixComplex_d, matrixComplex_d]
    ext x
    exact (hφ n x).symm)

end Hom

/-! ### Juxtaposed vectors and block matrices -/

section Blocks

variable {S : Type*}

/-- Every vector indexed by `Fin (a + b)` is a juxtaposition. -/
theorem exists_eq_append {a b : ℕ} (v : Fin (a + b) → S) :
    ∃ (x : Fin a → S) (y : Fin b → S), v = Fin.append x y :=
  ⟨fun j => v (Fin.castAdd b j), fun j => v (Fin.natAdd a j), (Fin.append_castAdd_natAdd).symm⟩

/-- Juxtapositions are equal exactly when their parts are. -/
theorem append_eq_append_iff {a b : ℕ} {x x' : Fin a → S} {y y' : Fin b → S} :
    Fin.append x y = Fin.append x' y' ↔ x = x' ∧ y = y' := by
  constructor
  · intro h
    constructor
    · funext j
      have := congrFun h (Fin.castAdd b j)
      rwa [Fin.append_left, Fin.append_left] at this
    · funext j
      have := congrFun h (Fin.natAdd a j)
      rwa [Fin.append_right, Fin.append_right] at this
  · rintro ⟨rfl, rfl⟩
    rfl

variable [CommRing S]

/-- The juxtaposition of two zero vectors is zero. -/
theorem append_zero_zero {a b : ℕ} : Fin.append (0 : Fin a → S) (0 : Fin b → S) = 0 := by
  funext p
  induction p using Fin.addCases with
  | left p => simp
  | right p => simp

/-- Multiplication of a block matrix, indexed by the positions of juxtaposed sequences, with a
juxtaposed vector. -/
theorem reindex_fromBlocks_mulVec_append {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) S)
    (B : Matrix (Fin a) (Fin d) S) (C : Matrix (Fin b) (Fin c) S) (D : Matrix (Fin b) (Fin d) S)
    (x : Fin c → S) (y : Fin d → S) :
    (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A B C D)).mulVec
        (Fin.append x y) =
      Fin.append (A.mulVec x + B.mulVec y) (C.mulVec x + D.mulVec y) := by
  have h1 : Fin.append x y ∘ (finSumFinEquiv : Fin c ⊕ Fin d ≃ Fin (c + d)) = Sum.elim x y := by
    funext p
    rcases p with p | p
    · simp
    · simp
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm, h1,
    Matrix.fromBlocks_mulVec]
  funext p
  induction p using Fin.addCases with
  | left p => simp
  | right p => simp

end Blocks

/-! ### The shift and the mapping cone of complexes of matrices -/

section Cone

variable {S : Type*} [CommRing S] {N N' : ℕ → ℕ}

/-- The ranks of the shift of a complex: `0, N' 0, N' 1, …`. -/
abbrev shiftRank (N' : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => N' i

/-- The matrices of the shift of a complex of matrices: the chain module of degree `i + 1` of
the shift is the chain module of degree `i` of the complex, with the same differentials. -/
def shiftMatrix (M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) S) :
    ∀ i, Matrix (Fin (shiftRank N' i)) (Fin (shiftRank N' (i + 1))) S
  | 0 => 0
  | i + 1 => M' i

/-- Consecutive matrices of the shift have product zero. -/
theorem shiftMatrix_mul {M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) S}
    (hM' : ∀ i, M' i * M' (i + 1) = 0) (i : ℕ) :
    shiftMatrix M' i * shiftMatrix M' (i + 1) = 0 := by
  cases i with
  | zero => exact Matrix.zero_mul _
  | succ i => exact hM' i

variable (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) S)
  (M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) S)
  (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) S)

/-- The matrices of the mapping cone of a chain map `f : C' → C` of complexes of matrices: the
chain module of degree `i` is `C_i ⊕ C'_{i-1}`, and the differential sends `(x, y)` in degree
`i + 1` to `(∂x + (-1)^i f y, ∂y)`. -/
def coneMatrix (i : ℕ) :
    Matrix (Fin (N i + shiftRank N' i)) (Fin (N (i + 1) + shiftRank N' (i + 1))) S :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (M i) ((-1 : S) ^ i • f i) 0 (shiftMatrix M' i))

/-- The differential of the mapping cone: `(x, y) ↦ (∂x + (-1)^i f y, ∂y)`. -/
theorem coneMatrix_mulVec_append (i : ℕ) (x : Fin (N (i + 1)) → S)
    (y : Fin (shiftRank N' (i + 1)) → S) :
    (coneMatrix M M' f i).mulVec (Fin.append x y) =
      Fin.append ((M i).mulVec x + (-1 : S) ^ i • (f i).mulVec y)
        ((shiftMatrix M' i).mulVec y) := by
  unfold coneMatrix
  rw [reindex_fromBlocks_mulVec_append, Matrix.zero_mulVec, zero_add, Matrix.smul_mulVec]

/-- Consecutive matrices of the mapping cone of a chain map have product zero. -/
theorem coneMatrix_mul (hM : ∀ i, M i * M (i + 1) = 0) (hM' : ∀ i, M' i * M' (i + 1) = 0)
    (hf : ∀ i, M i * f (i + 1) = f i * M' i) (i : ℕ) :
    coneMatrix M M' f i * coneMatrix M M' f (i + 1) = 0 := by
  unfold coneMatrix
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, hM i, shiftMatrix_mul hM' i]
  have h : M i * ((-1 : S) ^ (i + 1) • f (i + 1)) +
      ((-1 : S) ^ i • f i) * shiftMatrix M' (i + 1) = 0 := by
    have h2 : shiftMatrix M' (i + 1) = M' i := rfl
    rw [h2, Matrix.mul_smul, Matrix.smul_mul, hf i, pow_succ, mul_neg_one, neg_smul,
      neg_add_cancel]
  rw [h]
  simp

/-- A ring homomorphism carries the mapping cone to the mapping cone of the images. -/
theorem coneMatrix_map {T : Type*} [CommRing T] (φ : S →+* T) (i : ℕ) :
    (coneMatrix M M' f i).map φ =
      coneMatrix (fun i => (M i).map φ) (fun i => (M' i).map φ) (fun i => (f i).map φ) i := by
  have h1 : (shiftMatrix M' i).map φ = shiftMatrix (fun i => (M' i).map φ) i := by
    cases i with
    | zero => exact Matrix.map_zero _ (map_zero φ)
    | succ i => rfl
  have h2 : ((-1 : S) ^ i • f i).map φ = (-1 : T) ^ i • (f i).map φ := by
    ext p q
    simp
  unfold coneMatrix
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map,
    h1, h2, Matrix.map_zero _ (map_zero φ)]

end Cone

/-! ### Exact complexes of matrices are contractible -/

section Contraction

variable {S : Type*} [CommRing S]

/-- A sequence chosen by dependent recursion: each term is chosen from the previous one. -/
theorem exists_seq_of_forall_exists {α : ℕ → Type*} (P : ∀ i, α i → Prop)
    (Q : ∀ i, α i → α (i + 1) → Prop) (h0 : ∃ a, P 0 a)
    (hstep : ∀ i a, P i a → ∃ b, P (i + 1) b ∧ Q i a b) :
    ∃ s : ∀ i, α i, (∀ i, P i (s i)) ∧ ∀ i, Q i (s i) (s (i + 1)) := by
  choose step hstepP hstepQ using hstep
  obtain ⟨a0, ha0⟩ := h0
  let t : ∀ i, {a : α i // P i a} := fun i =>
    Nat.rec ⟨a0, ha0⟩ (fun i a => ⟨step i a.1 a.2, hstepP i a.1 a.2⟩) i
  exact ⟨fun i => (t i).1, fun i => (t i).2, fun i => hstepQ i (t i).1 (t i).2⟩

/-- A matrix equation `A * X = B` has a solution when every column of `B` is in the image of
`A`. -/
theorem exists_mul_eq_of_forall_exists_mulVec {l m n : Type*} [Fintype m] (A : Matrix l m S)
    (B : Matrix l n S) (h : ∀ j, ∃ y, A.mulVec y = fun i => B i j) :
    ∃ X : Matrix m n S, A * X = B := by
  choose y hy using h
  refine ⟨Matrix.of fun k j => y j k, ?_⟩
  ext i j
  exact congrFun (hy j) i

/-- **An exact complex of matrices is contractible**: if the first matrix is onto and every
vector killed by a matrix is in the image of the next one, there are matrices `s i` with
`M 0 * s 0 = 1` and `M (i + 1) * s (i + 1) + s i * M i = 1`. -/
theorem exists_contraction_of_exact {N : ℕ → ℕ} (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) S)
    (hM : ∀ i, M i * M (i + 1) = 0) (h0 : ∀ x : Fin (N 0) → S, ∃ y, (M 0).mulVec y = x)
    (h1 : ∀ i (x : Fin (N (i + 1)) → S), (M i).mulVec x = 0 → ∃ y, (M (i + 1)).mulVec y = x) :
    ∃ s : ∀ i, Matrix (Fin (N (i + 1))) (Fin (N i)) S,
      M 0 * s 0 = 1 ∧ ∀ i, M (i + 1) * s (i + 1) + s i * M i = 1 := by
  have hzero : ∃ X : Matrix (Fin (N 1)) (Fin (N 0)) S,
      M 0 * X * M 0 = M 0 ∧ ((0 : ℕ) = 0 → M 0 * X = 1) := by
    obtain ⟨X, hX⟩ := exists_mul_eq_of_forall_exists_mulVec (M 0)
      (1 : Matrix (Fin (N 0)) (Fin (N 0)) S) fun j => h0 _
    exact ⟨X, by rw [hX, Matrix.one_mul], fun _ => hX⟩
  have hstep : ∀ i (X : Matrix (Fin (N (i + 1))) (Fin (N i)) S),
      (M i * X * M i = M i ∧ (i = 0 → M i * X = 1)) →
      ∃ Y : Matrix (Fin (N (i + 1 + 1))) (Fin (N (i + 1))) S,
        (M (i + 1) * Y * M (i + 1) = M (i + 1) ∧ (i + 1 = 0 → M (i + 1) * Y = 1)) ∧
          M (i + 1) * Y + X * M i = 1 := by
    rintro i X ⟨hX, -⟩
    obtain ⟨Y, hY⟩ := exists_mul_eq_of_forall_exists_mulVec (M (i + 1)) (1 - X * M i) fun j => by
      apply h1 i
      have h2 : M i * (1 - X * M i) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hX, sub_self]
      funext k
      exact congrFun (congrFun h2 k) j
    refine ⟨Y, ⟨?_, fun h => absurd h (Nat.succ_ne_zero i)⟩, ?_⟩
    · rw [hY, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hM i, Matrix.mul_zero, sub_zero]
    · rw [hY, sub_add_cancel]
  obtain ⟨s, hP, hQ⟩ := exists_seq_of_forall_exists
    (α := fun i => Matrix (Fin (N (i + 1))) (Fin (N i)) S)
    (fun i X => M i * X * M i = M i ∧ (i = 0 → M i * X = 1))
    (fun i X Y => M (i + 1) * Y + X * M i = 1) hzero hstep
  exact ⟨s, (hP 0).2 rfl, hQ⟩

end Contraction

/-! ### The mapping cone of a quasi-isomorphism is exact -/

section ConeExact

variable {S : Type*} [CommRing S] {N N' : ℕ → ℕ}
  (M : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) S)
  (M' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) S)
  (f : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) S)

/-- The first matrix of the mapping cone of a chain map that is onto on the homology of degree
`0` is onto. -/
theorem exists_coneMatrix_mulVec_eq_zero
    (hsurj₀ : ∀ x : Fin (N 0) → S, ∃ y w, x = (f 0).mulVec y + (M 0).mulVec w)
    (x : Fin (N 0 + shiftRank N' 0) → S) : ∃ y, (coneMatrix M M' f 0).mulVec y = x := by
  obtain ⟨x₁, x₂, rfl⟩ := exists_eq_append x
  obtain ⟨y, w, h⟩ := hsurj₀ x₁
  refine ⟨Fin.append w y, ?_⟩
  rw [coneMatrix_mulVec_append, append_eq_append_iff]
  refine ⟨?_, funext fun j => j.elim0⟩
  rw [h, pow_zero, one_smul, add_comm]

/-- The mapping cone of a quasi-isomorphism is exact in positive degrees. -/
theorem exists_coneMatrix_mulVec_eq (hf : ∀ i, M i * f (i + 1) = f i * M' i)
    (hinj₀ : ∀ y : Fin (N' 0) → S, (∃ w, (f 0).mulVec y = (M 0).mulVec w) →
      ∃ v, y = (M' 0).mulVec v)
    (hsurj : ∀ i (x : Fin (N (i + 1)) → S), (M i).mulVec x = 0 →
      ∃ y w, (M' i).mulVec y = 0 ∧ x = (f (i + 1)).mulVec y + (M (i + 1)).mulVec w)
    (hinj : ∀ i (y : Fin (N' (i + 1)) → S), (M' i).mulVec y = 0 →
      (∃ w, (f (i + 1)).mulVec y = (M (i + 1)).mulVec w) → ∃ v, y = (M' (i + 1)).mulVec v)
    (i : ℕ) (x : Fin (N (i + 1) + shiftRank N' (i + 1)) → S)
    (hx : (coneMatrix M M' f i).mulVec x = 0) :
    ∃ y, (coneMatrix M M' f (i + 1)).mulVec y = x := by
  have hinj' : ∀ i (y : Fin (N' i) → S), (shiftMatrix M' i).mulVec y = 0 →
      (∃ w, (f i).mulVec y = (M i).mulVec w) → ∃ v, y = (M' i).mulVec v := by
    intro i
    cases i with
    | zero => exact fun y _ => hinj₀ y
    | succ i => exact hinj i
  obtain ⟨x₁, x₂, rfl⟩ := exists_eq_append x
  rw [coneMatrix_mulVec_append, ← append_zero_zero, append_eq_append_iff] at hx
  obtain ⟨hx1, hx2⟩ := hx
  have hε : ((-1 : S) ^ i) * ((-1 : S) ^ i) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hε' : (-1 : S) ^ (i + 1) = -((-1 : S) ^ i) := by rw [pow_succ, mul_neg_one]
  generalize (-1 : S) ^ i = ε at hx1 hε hε'
  have hw : ∃ w, (f i).mulVec x₂ = (M i).mulVec w := by
    refine ⟨-(ε • x₁), ?_⟩
    rw [Matrix.mulVec_neg, Matrix.mulVec_smul, eq_neg_of_add_eq_zero_left hx1, smul_neg, neg_neg,
      smul_smul, hε, one_smul]
  obtain ⟨v, hv⟩ := hinj' i x₂ hx2 hw
  have hz : (M i).mulVec (x₁ + ε • (f (i + 1)).mulVec v) = 0 := by
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hf i, ← Matrix.mulVec_mulVec,
      ← hv]
    exact hx1
  obtain ⟨y', w', hy', hzw⟩ := hsurj i _ hz
  refine ⟨Fin.append w' (v + (-ε) • y'), ?_⟩
  rw [coneMatrix_mulVec_append, append_eq_append_iff]
  constructor
  · rw [hε', Matrix.mulVec_add, Matrix.mulVec_smul, eq_sub_of_add_eq hzw, smul_add, smul_smul,
      neg_mul_neg, hε, one_smul, neg_smul]
    abel
  · show (M' i).mulVec (v + (-ε) • y') = x₂
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hy', smul_zero, add_zero, ← hv]

end ConeExact

/-! ### The mapping cone over a field -/

section ConeField

universe u

variable {F : Type u} [Field F] {N N' : ℕ → ℕ}
  (A : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hA : ∀ i, A i * A (i + 1) = 0)
  (A' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) F) (hA' : ∀ i, A' i * A' (i + 1) = 0)
  (φ : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) F) (hφ : ∀ i, A i * φ (i + 1) = φ i * A' i)

include hφ in
/-- If the mapping cone of a chain map `C' → C` of complexes of matrices over a field is
acyclic, then `C` is acyclic exactly when `C'` is. -/
theorem acyclic_iff_of_acyclic_cone
    (hcone : (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic) :
    (matrixComplex A hA).Acyclic ↔ (matrixComplex A' hA').Acyclic := by
  rw [acyclic_matrixComplex_iff_forall_exists] at hcone
  obtain ⟨c0, c1⟩ := hcone
  rw [acyclic_matrixComplex_iff_forall_exists, acyclic_matrixComplex_iff_forall_exists]
  constructor
  · rintro ⟨a0, a1⟩
    have key : ∀ i (y : Fin (N' i) → F), (shiftMatrix A' i).mulVec y = 0 →
        ∀ x, (A i).mulVec x = (φ i).mulVec y → ∃ t, (A' i).mulVec t = y := by
      intro i y hy x hx
      have hv : (coneMatrix A A' φ i).mulVec (Fin.append (-((-1 : F) ^ i • x)) y) = 0 := by
        rw [coneMatrix_mulVec_append, hy, Matrix.mulVec_neg, Matrix.mulVec_smul, hx,
          neg_add_cancel, append_zero_zero]
      obtain ⟨u, hu⟩ := c1 i _ hv
      obtain ⟨w, t, rfl⟩ := exists_eq_append u
      rw [coneMatrix_mulVec_append, append_eq_append_iff] at hu
      exact ⟨t, hu.2⟩
    refine ⟨fun y => ?_, fun i y hy => ?_⟩
    · obtain ⟨x, hx⟩ := a0 ((φ 0).mulVec y)
      exact key 0 y (funext fun j => j.elim0) x hx
    · have h2 : (A i).mulVec ((φ (i + 1)).mulVec y) = 0 := by
        rw [Matrix.mulVec_mulVec, hφ i, ← Matrix.mulVec_mulVec, hy, Matrix.mulVec_zero]
      obtain ⟨x, hx⟩ := a1 i _ h2
      exact key (i + 1) y hy x hx
  · rintro ⟨b0, b1⟩
    refine ⟨fun x => ?_, fun i x hx => ?_⟩
    · obtain ⟨u, hu⟩ := c0 (Fin.append x fun j => j.elim0)
      obtain ⟨w, y, rfl⟩ := exists_eq_append u
      rw [coneMatrix_mulVec_append, append_eq_append_iff] at hu
      obtain ⟨t, ht⟩ := b0 y
      refine ⟨w + (φ 1).mulVec t, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hφ 0, ← Matrix.mulVec_mulVec, ht, ← hu.1,
        pow_zero, one_smul]
    · have hv : (coneMatrix A A' φ i).mulVec (Fin.append x 0) = 0 := by
        rw [coneMatrix_mulVec_append, hx, Matrix.mulVec_zero, Matrix.mulVec_zero, smul_zero,
          add_zero, append_zero_zero]
      obtain ⟨u, hu⟩ := c1 i _ hv
      obtain ⟨w, y, rfl⟩ := exists_eq_append u
      rw [coneMatrix_mulVec_append, append_eq_append_iff] at hu
      obtain ⟨t, ht⟩ := b1 i y hu.2
      refine ⟨w + (-1 : F) ^ (i + 1) • (φ (i + 1 + 1)).mulVec t, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hφ (i + 1),
        ← Matrix.mulVec_mulVec, ht, ← hu.1]

end ConeField

/-! ### The torsion of the shift -/

section Shift

universe u

variable {F : Type u} [Field F] {N' : ℕ → ℕ}
  (A' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) F) (hA' : ∀ i, A' i * A' (i + 1) = 0)

/-- The shift of a family of sequences of vectors of a complex of matrices. -/
def shiftSeq {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → (matrixComplex A' hA').X i) :
    ∀ i, Fin (shiftRank r i) → (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).X i
  | 0 => fun j => j.elim0
  | i + 1 => b i

/-- The boundaries of the shifted sequences are the boundaries of the sequences. -/
theorem boundarySeq_shiftSeq {r : ℕ → ℕ} (b : ∀ i, Fin (r i) → (matrixComplex A' hA').X i)
    (i : ℕ) :
    boundarySeq (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')) (shiftSeq A' hA' b)
        (i + 1 + 1) (i + 1) =
      boundarySeq (matrixComplex A' hA') b (i + 1) i := by
  funext j
  exact (matrixComplex_d_apply (shiftMatrix A') (shiftMatrix_mul hA') (i + 1) (b (i + 1) j)).trans
    (matrixComplex_d_apply A' hA' i (b (i + 1) j)).symm

/-- Auxiliary choices for an acyclic complex of matrices give auxiliary choices for its
shift. -/
theorem isSplitting_shiftSeq {r : ℕ → ℕ} {b : ∀ i, Fin (r i) → (matrixComplex A' hA').X i}
    {h : ∀ i, Module.Basis (Fin 0) F ((matrixComplex A' hA').homology i)}
    {z : ∀ i, Fin 0 → (matrixComplex A' hA').cycles i}
    (hs : IsSplitting (matrixComplex A' hA') h b z)
    (h' : ∀ i, Module.Basis (Fin 0) F
      ((matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).homology i))
    (z' : ∀ i, Fin 0 → (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).cycles i) :
    IsSplitting (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')) h' (r := shiftRank r)
      (shiftSeq A' hA' b) z' := by
  refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => j.elim0⟩
  · cases i with
    | zero =>
      have : IsEmpty (Fin (shiftRank r (0 + 1))) := by
        show IsEmpty (Fin (r 0))
        rw [hs.1]
        infer_instance
      exact linearIndependent_empty_type
    | succ i =>
      rw [boundarySeq_shiftSeq]
      exact hs.2.1 i
  · cases i with
    | zero =>
      rintro x -
      have hx : x = 0 := funext fun j => j.elim0
      rw [hx]
      exact Submodule.zero_mem _
    | succ i =>
      rw [boundarySeq_shiftSeq]
      rintro _ ⟨x, rfl⟩
      have h1 := hs.2.2.1 i ⟨x, rfl⟩
      have h2 :
          ((matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).d (i + 1 + 1) (i + 1)).hom x =
            ((matrixComplex A' hA').d (i + 1) i).hom x :=
        (matrixComplex_d_apply (shiftMatrix A') (shiftMatrix_mul hA') (i + 1) x).trans
          (matrixComplex_d_apply A' hA' i x).symm
      exact h2 ▸ h1

/-- **The torsion of the shift** of an acyclic complex of matrices is the inverse of the torsion
of the complex. -/
theorem acyclicTorsion_shiftMatrix (hC : (matrixComplex A' hA').Acyclic)
    (hCs : (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).Acyclic) (m : ℕ)
    (hm : ∀ i, m < i → N' i = 0) :
    acyclicTorsion (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA'))
        (matrixBasis _ _ fun _ => Equiv.refl _) =
      (acyclicTorsion (matrixComplex A' hA') (matrixBasis _ _ fun _ => Equiv.refl _))⁻¹ := by
  have : ∀ i, Module.Finite F ((matrixComplex A' hA').X i) := fun i =>
    Module.Finite.of_basis (matrixBasis A' hA' (fun _ => Equiv.refl _) i)
  obtain ⟨r, b, z, hs⟩ := exists_isSplitting (matrixComplex A' hA') (emptyHomologyBasis _ hC)
  have hs' := isSplitting_shiftSeq A' hA' hs (emptyHomologyBasis _ hCs) (fun _ j => j.elim0)
  have hms : ∀ i, m + 1 < i → shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact hm i (by omega)
  rw [acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hCs),
    acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC),
    torsion_eq_prod hs' _ (m + 1) hms, torsion_eq_prod hs _ m hm, Finset.prod_range_succ',
    ← Finset.prod_inv_distrib]
  have h0 : bracket (matrixBasis (shiftMatrix A') (shiftMatrix_mul hA') (fun _ => Equiv.refl _) 0)
      (juxtaposed (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')) (shiftSeq A' hA' b)
        (fun _ j => j.elim0) (0 + 1) 0) = 1 := by
    have h00 : shiftRank N' 0 = shiftRank r (0 + 1) + 0 + shiftRank r 0 := by
      show 0 = r 0 + 0 + 0
      rw [hs.1]
    unfold bracket
    rw [dif_pos h00, Module.Basis.det_apply]
    exact Matrix.det_isEmpty
  rw [h0, one_zpow, mul_one]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : ((-1 : ℤ) ^ (i + 1 + 1)) = -((-1 : ℤ) ^ (i + 1)) := by rw [pow_succ, mul_neg_one]
  rw [h1, zpow_neg]
  congr 2
  unfold juxtaposed
  rw [boundarySeq_shiftSeq]
  have h2 : (fun x : Fin 0 =>
      ((matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).iCycles (i + 1)).hom
        (Fin.elim0 x : (matrixComplex (shiftMatrix A') (shiftMatrix_mul hA')).cycles (i + 1))) =
      fun x => ((matrixComplex A' hA').iCycles i).hom (z i x) := funext fun x => x.elim0
  rw [h2]
  rfl

end Shift

/-! ### The torsion of the mapping cone -/

section ConeTorsion

universe u

variable {F : Type u} [Field F]

/-- The inclusion of the first block of coordinates. -/
def appendLeft (a b : ℕ) : (Fin a → F) →ₗ[F] (Fin (a + b) → F) where
  toFun x := Fin.append x 0
  map_add' x y := by
    funext p
    induction p using Fin.addCases with
    | left p => simp
    | right p => simp
  map_smul' c x := by
    funext p
    induction p using Fin.addCases with
    | left p => simp
    | right p => simp

/-- The inclusion of the first block of coordinates adds zeros. -/
theorem appendLeft_apply (a b : ℕ) (x : Fin a → F) :
    appendLeft a b x = Fin.append x (0 : Fin b → F) :=
  rfl

/-- A vector of the standard basis, followed by zeros. -/
theorem append_single_zero {a b : ℕ} (j : Fin a) :
    Fin.append (Pi.single j (1 : F)) (0 : Fin b → F) = Pi.single (Fin.castAdd b j) 1 := by
  funext p
  induction p using Fin.addCases with
  | left p => simp [Pi.single_apply]
  | right p =>
    have hne : Fin.natAdd a p ≠ Fin.castAdd b j := fun h => by
      have h' := congrArg Fin.val h
      rw [Fin.val_natAdd, Fin.val_castAdd] at h'
      omega
    simp [hne]

/-- Zeros, followed by a vector of the standard basis. -/
theorem append_zero_single {a b : ℕ} (j : Fin b) :
    Fin.append (0 : Fin a → F) (Pi.single j (1 : F)) = Pi.single (Fin.natAdd a j) 1 := by
  funext p
  induction p using Fin.addCases with
  | left p =>
    have hne : Fin.castAdd b p ≠ Fin.natAdd a j := fun h => by
      have h' := congrArg Fin.val h
      rw [Fin.val_natAdd, Fin.val_castAdd] at h'
      omega
    simp [hne]
  | right p => simp [Pi.single_apply]

variable {N N' : ℕ → ℕ}
  (A : ∀ i, Matrix (Fin (N i)) (Fin (N (i + 1))) F) (hA : ∀ i, A i * A (i + 1) = 0)
  (A' : ∀ i, Matrix (Fin (N' i)) (Fin (N' (i + 1))) F) (hA' : ∀ i, A' i * A' (i + 1) = 0)
  (φ : ∀ i, Matrix (Fin (N i)) (Fin (N' i)) F) (hφ : ∀ i, A i * φ (i + 1) = φ i * A' i)

/-- The inclusion of the target of a chain map into its mapping cone. -/
noncomputable def coneInl :
    matrixComplex A hA ⟶ matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ) :=
  matrixComplexHom _ _ _ _ (fun i => appendLeft (N i) (shiftRank N' i)) (fun i x => by
    rw [appendLeft_apply, appendLeft_apply, coneMatrix_mulVec_append, Matrix.mulVec_zero,
      Matrix.mulVec_zero, smul_zero, add_zero])

/-- The projection of the mapping cone of a chain map onto the shift of its source. -/
noncomputable def coneSnd :
    matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ) ⟶
      matrixComplex (shiftMatrix A') (shiftMatrix_mul hA') :=
  matrixComplexHom _ _ _ _ (fun i => LinearMap.funLeft F F (Fin.natAdd (N i))) (fun i x => by
    obtain ⟨x₁, x₂, rfl⟩ := exists_eq_append x
    rw [coneMatrix_mulVec_append]
    have h : ∀ {a b : ℕ} (u : Fin a → F) (v : Fin b → F),
        LinearMap.funLeft F F (Fin.natAdd a) (Fin.append u v) = v := fun u v =>
      funext fun j => Fin.append_right u v j
    rw [h, h])

/-- The inclusion into the mapping cone adds zeros. -/
theorem coneInl_f_apply (i : ℕ) (x : Fin (N i) → F) :
    ((coneInl A hA A' hA' φ hφ).f i).hom x = Fin.append x (0 : Fin (shiftRank N' i) → F) :=
  rfl

/-- The projection of the mapping cone keeps the second block of coordinates. -/
theorem coneSnd_f_append (i : ℕ) (x : Fin (N i) → F) (y : Fin (shiftRank N' i) → F) :
    ((coneSnd A hA A' hA' φ hφ).f i).hom (Fin.append x y) = y :=
  funext fun j => Fin.append_right x y j

/-- **The torsion of the mapping cone** of a chain map `C' → C` of acyclic complexes of
matrices over a field, with acyclic cone: up to the sign, the quotient of the torsions of `C`
and `C'`. -/
theorem exists_acyclicTorsion_coneMatrix_eq (hC : (matrixComplex A hA).Acyclic)
    (hC' : (matrixComplex A' hA').Acyclic)
    (hcone : (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)).Acyclic)
    (m : ℕ) (hm : ∀ i, m < i → N i = 0) (hm' : ∀ i, m < i → N' i = 0) :
    ∃ ν : ℕ,
      acyclicTorsion (matrixComplex (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ))
          (matrixBasis _ _ fun _ => Equiv.refl _) =
        (-1) ^ ν * (acyclicTorsion (matrixComplex A hA) (matrixBasis _ _ fun _ => Equiv.refl _) *
          (acyclicTorsion (matrixComplex A' hA') (matrixBasis _ _ fun _ => Equiv.refl _))⁻¹) := by
  have hf : ∀ i, Function.Injective ((coneInl A hA A' hA' φ hφ).f i).hom := fun i x y h =>
    (append_eq_append_iff.1 ((coneInl_f_apply A hA A' hA' φ hφ i x).symm.trans
      (h.trans (coneInl_f_apply A hA A' hA' φ hφ i y)))).1
  have hg : ∀ i, Function.Surjective ((coneSnd A hA A' hA' φ hφ).f i).hom := fun i y =>
    ⟨Fin.append 0 y, coneSnd_f_append A hA A' hA' φ hφ i 0 y⟩
  have hex : ∀ i, LinearMap.range ((coneInl A hA A' hA' φ hφ).f i).hom =
      LinearMap.ker ((coneSnd A hA A' hA' φ hφ).f i).hom := by
    intro i
    ext v
    obtain ⟨x₁, x₂, rfl⟩ := exists_eq_append (a := N i) (b := shiftRank N' i) v
    constructor
    · rintro ⟨x, hx⟩
      have h2 := (append_eq_append_iff.1
        ((coneInl_f_apply A hA A' hA' φ hφ i x).symm.trans hx)).2
      exact (coneSnd_f_append A hA A' hA' φ hφ i x₁ x₂).trans h2.symm
    · intro h
      have h2 : x₂ = 0 := (coneSnd_f_append A hA A' hA' φ hφ i x₁ x₂).symm.trans h
      exact ⟨x₁, (coneInl_f_apply A hA A' hA' φ hφ i x₁).trans (by rw [h2])⟩
  have hCs := acyclic_of_exact (coneInl A hA A' hA' φ hφ) (coneSnd A hA A' hA' φ hφ) hf hg hex
    hC hcone
  have hmc : ∀ i, m + 1 < i → N i + shiftRank N' i = 0 := by
    intro i hi
    cases i with
    | zero => omega
    | succ i =>
      have h1 := hm (i + 1) (by omega)
      have h2 := hm' i (by omega)
      show N (i + 1) + N' i = 0
      omega
  have key := torsion_eq_mul_of_exact (coneInl A hA A' hA' φ hφ) (coneSnd A hA A' hA' φ hφ) hf hg
    hex (matrixBasis A hA fun _ => Equiv.refl _)
    (matrixBasis (shiftMatrix A') (shiftMatrix_mul hA') fun _ => Equiv.refl _)
    (matrixBasis (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ) fun _ => Equiv.refl _)
    (fun i j => Pi.single (Fin.natAdd (N i) j) 1) (fun i j => ?_) (fun i => ?_)
    (emptyHomologyBasis _ hC) (emptyHomologyBasis _ hcone) (emptyHomologyBasis _ hCs)
    (m + 1) hmc
  · refine ⟨∑ i ∈ Finset.range (m + 1 + 1),
      (∑ j ∈ Finset.range (i + 1), shiftRank N' j) * ∑ j ∈ Finset.range i, N j, ?_⟩
    rw [← acyclicTorsion_shiftMatrix A' hA' hC' hCs m hm',
      acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hcone),
      acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hC),
      acyclicTorsion_eq_torsion _ (emptyHomologyBasis _ hCs)]
    exact key
  · rw [matrixBasis_apply, ← append_zero_single]
    exact coneSnd_f_append A hA A' hA' φ hφ i 0 _
  · have hseq : Fin.append (fun j => ((coneInl A hA A' hA' φ hφ).f i).hom
          (matrixBasis A hA (fun _ => Equiv.refl _) i j))
        (fun j => Pi.single (Fin.natAdd (N i) j) (1 : F)) =
        ⇑(matrixBasis (coneMatrix A A' φ) (coneMatrix_mul A A' φ hA hA' hφ)
          (fun _ => Equiv.refl _) i) := by
      funext p
      induction p using Fin.addCases with
      | left j =>
        refine (Fin.append_left _ _ j).trans (Eq.trans ?_ (matrixBasis_apply (coneMatrix A A' φ)
          (coneMatrix_mul A A' φ hA hA' hφ) (fun _ => Equiv.refl _) i (Fin.castAdd _ j)).symm)
        exact (congrArg _ (matrixBasis_apply A hA (fun _ => Equiv.refl _) i j)).trans
          ((coneInl_f_apply A hA A' hA' φ hφ i _).trans (append_single_zero j))
      | right j =>
        exact (Fin.append_right _ _ j).trans (matrixBasis_apply (coneMatrix A A' φ)
          (coneMatrix_mul A A' φ hA hA' hφ) (fun _ => Equiv.refl _) i (Fin.natAdd _ j)).symm
    rw [hseq]
    unfold bracket
    rw [dif_pos rfl]
    exact Module.Basis.det_self _

end ConeTorsion

end Torsion
