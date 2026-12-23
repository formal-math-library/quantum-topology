/-
Clebsch-Gordan rules from the decomposition of tensor products with one generator.
-/
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Counting
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Semisimple

/-!
# From one step to all fusion rules

Let `u 0, u 1, …` be an irreducible family of unitaries with `u 0` trivial and with
`u (k + 1) ⊗ u 1` the orthogonal sum of `u (k + 2)` and `u k`.  By induction on the second
factor, comparing multiplicities, `u k ⊗ u l` is unitarily equivalent to the block sum of the
`u (k + l - 2 j)` for `j ≤ min k l`.
-/

open Matrix
open scoped Kronecker

namespace FreeOrth

variable {A : Type*} [Ring A] [Algebra ℂ A]

section Tools

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Reindexing by a bijection gives isomorphic matrices. -/
theorem reindex_mem_intertwiners_symm {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι)
    (v : Matrix ι ι A) :
    (1 : Matrix ι ι ℂ).submatrix e id ∈ intertwiners v (v.submatrix e e) ∧
      (1 : Matrix ι ι ℂ).submatrix e id * (1 : Matrix ι ι ℂ).submatrix id e = 1 ∧
      (1 : Matrix ι ι ℂ).submatrix id e * (1 : Matrix ι ι ℂ).submatrix e id = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using submatrix_mem_intertwiners (Equiv.refl ι) e (one_mem_intertwiners v)
  · rw [← submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
    exact submatrix_one_equiv e
  · rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]

/-- Reindexing the target by a bijection keeps the dimension of intertwiner spaces. -/
theorem finrank_intertwiners_submatrix [Fintype μ] {x : Matrix μ μ A} {ι' : Type*} [Fintype ι']
    [DecidableEq ι'] (e : ι' ≃ ι) (v : Matrix ι ι A) :
    Module.finrank ℂ (intertwiners x (v.submatrix e e)) =
      Module.finrank ℂ (intertwiners x v) :=
  (finrank_intertwiners_congr (reindex_mem_intertwiners_symm e v).1
    (reindex_mem_intertwiners e v) (reindex_mem_intertwiners_symm e v).2.2
    (reindex_mem_intertwiners_symm e v).2.1).symm

variable [StarRing A]

omit [Algebra ℂ A] in
/-- A Kronecker product of unitaries is unitary, also over a noncommutative algebra. -/
theorem kronecker_mem_unitary {v : Matrix ι ι A} {w : Matrix κ κ A}
    (hv : v ∈ unitary (Matrix ι ι A)) (hw : w ∈ unitary (Matrix κ κ A)) :
    v ⊗ₖ w ∈ unitary (Matrix (ι × κ) (ι × κ) A) := by
  have hsplit : v ⊗ₖ w = (v ⊗ₖ (1 : Matrix κ κ A)) * ((1 : Matrix ι ι A) ⊗ₖ w) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply]
  have hmul₁ : ∀ x y : Matrix ι ι A,
      (x ⊗ₖ (1 : Matrix κ κ A)) * (y ⊗ₖ (1 : Matrix κ κ A)) = (x * y) ⊗ₖ (1 : Matrix κ κ A) := by
    intro x y
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : b = d <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, h]
  have hmul₂ : ∀ x y : Matrix κ κ A,
      ((1 : Matrix ι ι A) ⊗ₖ x) * ((1 : Matrix ι ι A) ⊗ₖ y) = (1 : Matrix ι ι A) ⊗ₖ (x * y) := by
    intro x y
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : a = c <;> simp [Matrix.mul_apply, Fintype.sum_prod_type, one_apply, h]
  have hv₁ : (v ⊗ₖ (1 : Matrix κ κ A))ᴴ = vᴴ ⊗ₖ (1 : Matrix κ κ A) := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : b = d <;> simp [one_apply, h, eq_comm]
  have hw₁ : ((1 : Matrix ι ι A) ⊗ₖ w)ᴴ = (1 : Matrix ι ι A) ⊗ₖ wᴴ := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : a = c <;> simp [one_apply, h, eq_comm]
  have h11 : (1 : Matrix ι ι A) ⊗ₖ (1 : Matrix κ κ A) = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    by_cases h : a = c <;> by_cases h' : b = d <;> simp [one_apply, h, h']
  rw [hsplit]
  refine Submonoid.mul_mem _ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> rw [star_eq_conjTranspose]
  · rw [hv₁, hmul₁, show vᴴ * v = 1 from hv.1, h11]
  · rw [hv₁, hmul₁, show v * vᴴ = 1 from hv.2, h11]
  · rw [hw₁, hmul₂, show wᴴ * w = 1 from hw.1, h11]
  · rw [hw₁, hmul₂, show w * wᴴ = 1 from hw.2, h11]

omit [Algebra ℂ A] in
/-- A block sum of unitaries is unitary. -/
theorem blockDiagonal'_mem_unitary {o : Type*} [Fintype o] [DecidableEq o] {σ : o → Type*}
    [∀ a, Fintype (σ a)] [∀ a, DecidableEq (σ a)] {w : ∀ a, Matrix (σ a) (σ a) A}
    (hw : ∀ a, w a ∈ unitary (Matrix (σ a) (σ a) A)) :
    blockDiagonal' w ∈ unitary (Matrix (Σ a, σ a) (Σ a, σ a) A) := by
  constructor <;>
    rw [star_eq_conjTranspose, blockDiagonal'_conjTranspose, ← blockDiagonal'_mul,
      ← blockDiagonal'_one] <;>
    congr 1 <;> funext a
  · exact (hw a).1
  · exact (hw a).2

end Tools

/-- The multiplicity of the member `j` in the product of the members `k` and `l`. -/
def fusionMult (k l j : ℕ) : ℕ :=
  if k ≤ l + j ∧ l ≤ k + j ∧ j ≤ k + l ∧ (k + l + j) % 2 = 0 then 1 else 0

section Chain

variable [StarRing A] [StarModule ℂ A]
variable {σ : ℕ → Type*} [∀ k, Fintype (σ k)] [∀ k, DecidableEq (σ k)]
variable {u : ∀ k, Matrix (σ k) (σ k) A}

/-- The hypothesis that `u (k + 1) ⊗ u 1` is the orthogonal sum of `u (k + 2)` and `u k`. -/
def HasStep (u : ∀ k, Matrix (σ k) (σ k) A) : Prop :=
  ∀ k, ∃ (U : Matrix (σ (k + 1) × σ 1) (σ (k + 2)) ℂ) (V : Matrix (σ (k + 1) × σ 1) (σ k) ℂ),
    U ∈ intertwiners (u (k + 2)) (u (k + 1) ⊗ₖ u 1) ∧
      V ∈ intertwiners (u k) (u (k + 1) ⊗ₖ u 1) ∧
      Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ Uᴴ * V = 0 ∧ U * Uᴴ + V * Vᴴ = 1

variable [Unique (σ 0)] (hu : IsIrreducibleFamily u) (hu0 : u 0 = 1) (hstep : HasStep u)

omit [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [∀ k, Fintype (σ k)] in
include hu0 in
/-- The trivial member on the right does nothing. -/
theorem kronecker_zero_eq {ι : Type*} (v : Matrix ι ι A) :
    v ⊗ₖ u 0 = v.submatrix (Equiv.prodUnique ι (σ 0)) (Equiv.prodUnique ι (σ 0)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [hu0, Subsingleton.elim b d]

omit [Algebra ℂ A] [StarRing A] [StarModule ℂ A] [∀ k, Fintype (σ k)] in
include hu0 in
/-- The trivial member on the left does nothing. -/
theorem zero_kronecker_eq {ι : Type*} (v : Matrix ι ι A) :
    u 0 ⊗ₖ v = v.submatrix (Equiv.uniqueProd ι (σ 0)) (Equiv.uniqueProd ι (σ 0)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [hu0, Subsingleton.elim a c]

include hu hu0 hstep

omit [StarRing A] [StarModule ℂ A] hu in
/-- All products with the generator are generated by the family. -/
theorem isGenerated_kronecker_one (k : ℕ) : IsGenerated u (u k ⊗ₖ u 1) := by
  cases k with
  | zero =>
    refine .of_cover (o := Unit) (fun _ ↦ IsGenerated.member u 1)
      (fun _ ↦ (1 : Matrix (σ 1) (σ 1) ℂ).submatrix (Equiv.uniqueProd _ (σ 0)) id) (fun _ ↦ ?_) ?_
    · rw [zero_kronecker_eq hu0]
      exact (reindex_mem_intertwiners_symm _ _).1
    · simpa using (reindex_mem_intertwiners_symm (Equiv.uniqueProd (σ 1) (σ 0)) (u 1)).2.1
  | succ k =>
    obtain ⟨U, V, hU, hV, -, -, -, hsum⟩ := hstep k
    refine .of_fintype (o := Bool) (fun b ↦ cond b (k + 2) k) (Bool.rec V U) ?_ ?_
    · rintro (_ | _)
      · exact hV
      · exact hU
    · rw [Fintype.sum_bool]
      exact hsum

/-- All products of two members are generated by the family. -/
theorem isGenerated_kronecker (k : ℕ) : ∀ l, IsGenerated u (u k ⊗ₖ u l)
  | 0 => by
    refine .of_cover (o := Unit) (fun _ ↦ IsGenerated.member u k)
      (fun _ ↦ (1 : Matrix (σ k) (σ k) ℂ).submatrix (Equiv.prodUnique _ (σ 0)) id) (fun _ ↦ ?_) ?_
    · rw [kronecker_zero_eq hu0]
      exact (reindex_mem_intertwiners_symm _ _).1
    · simpa using (reindex_mem_intertwiners_symm (Equiv.prodUnique (σ k) (σ 0)) (u k)).2.1
  | 1 => isGenerated_kronecker_one hu0 hstep k
  | l + 2 => by
    obtain ⟨m, f, T, hT, hT1⟩ := isGenerated_kronecker k (l + 1)
    have hg : IsGenerated u ((u k ⊗ₖ u (l + 1)) ⊗ₖ u 1) := by
      refine .of_cover (o := Fin m) (fun a ↦ isGenerated_kronecker_one hu0 hstep (f a))
        (fun a ↦ T a ⊗ₖ (1 : Matrix (σ 1) (σ 1) ℂ))
        (fun a ↦ kronecker_mem_intertwiners (hT a) (one_mem_intertwiners _)) ?_
      simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
      rw [← one_kronecker_one, ← hT1]
      ext p q
      simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    obtain ⟨U, V, hU, -, hUU, -, -, -⟩ := hstep l
    have hassoc : (u k ⊗ₖ u (l + 1)) ⊗ₖ u 1 = (u k ⊗ₖ (u (l + 1) ⊗ₖ u 1)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      ext ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩
      simp [mul_assoc]
    rw [hassoc] at hg
    set e := Equiv.prodAssoc (σ k) (σ (l + 1)) (σ 1)
    refine hg.of_isometry ?_ (kronecker_mem_unitary (hu.unitary _) (hu.unitary _))
      (W := (1 : Matrix _ _ ℂ).submatrix e id * ((1 : Matrix (σ k) (σ k) ℂ) ⊗ₖ U))
      (mul_mem_intertwiners (reindex_mem_intertwiners_symm e _).1
        (kronecker_mem_intertwiners (one_mem_intertwiners _) hU)) ?_
    · rw [← hassoc]
      exact kronecker_mem_unitary (kronecker_mem_unitary (hu.unitary _) (hu.unitary _))
        (hu.unitary _)
    · rw [conjTranspose_mul, conjTranspose_submatrix, conjTranspose_one, Matrix.mul_assoc,
        ← Matrix.mul_assoc ((1 : Matrix _ _ ℂ).submatrix id e),
        (reindex_mem_intertwiners_symm e (u k ⊗ₖ (u (l + 1) ⊗ₖ u 1))).2.2, Matrix.one_mul,
        conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, hUU,
        one_kronecker_one]

/-- Multiplicities in a product with the generator. -/
theorem finrank_kronecker_one (i j : ℕ) :
    Module.finrank ℂ (intertwiners (u j) (u i ⊗ₖ u 1)) = fusionMult i 1 j := by
  cases i with
  | zero =>
    rw [zero_kronecker_eq hu0, finrank_intertwiners_submatrix, hu.finrank_member]
    unfold fusionMult
    split_ifs <;> omega
  | succ i =>
    obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hsum⟩ := hstep i
    have hVU : Vᴴ * U = 0 := by simpa using congr_arg conjTranspose hUV
    set f : Bool → ℕ := fun b ↦ cond b (i + 2) i
    rw [finrank_intertwiners_sum (o := Bool) (σ := fun b ↦ σ (f b)) (w := fun b ↦ u (f b))
      (kronecker_mem_unitary (hu.unitary _) (hu.unitary _)) (fun b ↦ hu.unitary _) (Bool.rec V U)
      (by rintro (_ | _); exacts [hV, hU]) (by rintro (_ | _); exacts [hVV, hUU])
      (by rintro (_ | _) (_ | _) h; exacts [absurd rfl h, hVU, hUV, absurd rfl h])
      (by rw [Fintype.sum_bool]; exact hsum), Fintype.sum_bool,
      hu.finrank_member, hu.finrank_member]
    simp only [f, cond_true, cond_false, fusionMult]
    split_ifs <;> omega

/-- Multiplicities in a product with a twice tensored member, expanded on the left. -/
theorem finrank_kronecker_kronecker_one (k l j : ℕ)
    (ih : ∀ i, Module.finrank ℂ (intertwiners (u i) (u k ⊗ₖ u l)) = fusionMult k l i) :
    Module.finrank ℂ (intertwiners (u j) ((u k ⊗ₖ u l) ⊗ₖ u 1)) =
      (if j = 0 then 0 else fusionMult k l (j - 1)) + fusionMult k l (j + 1) := by
  classical
  have hkl : u k ⊗ₖ u l ∈ unitary (Matrix (σ k × σ l) (σ k × σ l) A) :=
    kronecker_mem_unitary (hu.unitary _) (hu.unitary _)
  obtain ⟨s, S, hs0, hS, hS1, hS0, hSsum⟩ :=
    hu.exists_decomposition hkl (isGenerated_kronecker hu hu0 hstep k l)
  rw [finrank_intertwiners_sum (σ := fun p ↦ σ p.1 × σ 1) (w := fun p ↦ u p.1 ⊗ₖ u 1)
      (kronecker_mem_unitary hkl (hu.unitary _))
      (fun p ↦ kronecker_mem_unitary (hu.unitary _) (hu.unitary _))
      (fun p ↦ S p ⊗ₖ (1 : Matrix (σ 1) (σ 1) ℂ))
      (fun p ↦ kronecker_mem_intertwiners (hS p) (one_mem_intertwiners _))
      (fun p ↦ by rw [conjTranspose_kronecker, ← mul_kronecker_mul, hS1, conjTranspose_one,
        Matrix.one_mul, one_kronecker_one])
      (fun p q h ↦ by rw [conjTranspose_kronecker, ← mul_kronecker_mul, hS0 p q h,
        Matrix.zero_kronecker])
      (by
        simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
        rw [← one_kronecker_one, ← hSsum]
        ext p q
        simp only [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]),
    Fintype.sum_sigma]
  simp only [finrank_kronecker_one hu hu0 hstep, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, ih]
  rw [Finset.sum_coe_sort s fun i ↦ fusionMult k l i * fusionMult i 1 j,
    show (∑ i ∈ s, fusionMult k l i * fusionMult i 1 j) =
      ∑ i ∈ s, ((if i + 1 = j then fusionMult k l i else 0) +
        if i = j + 1 then fusionMult k l i else 0) from
      Finset.sum_congr rfl fun i _ ↦ by
        have : fusionMult i 1 j = (if i + 1 = j then 1 else 0) + if i = j + 1 then 1 else 0 := by
          unfold fusionMult
          split_ifs <;> omega
        rw [this, Nat.mul_add, mul_ite, mul_ite, mul_one, mul_zero],
    Finset.sum_add_distrib]
  have hzero : ∀ i, i ∉ s → fusionMult k l i = 0 := fun i hi ↦ by rw [← ih]; exact hs0 i hi
  congr 1
  · rcases j with _ | j
    · simp
    · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq', Nat.succ_ne_zero, if_false,
        Nat.add_sub_cancel]
      split_ifs with h
      · rfl
      · exact (hzero j h).symm
  · rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · exact (hzero _ h).symm

/-- The multiplicity of each member in a product of two members. -/
theorem finrank_kronecker (k : ℕ) : ∀ l j,
    Module.finrank ℂ (intertwiners (u j) (u k ⊗ₖ u l)) = fusionMult k l j
  | 0, j => by
    rw [kronecker_zero_eq hu0, finrank_intertwiners_submatrix, hu.finrank_member]
    unfold fusionMult
    split_ifs <;> omega
  | 1, j => finrank_kronecker_one hu hu0 hstep k j
  | l + 2, j => by
    have hleft := finrank_kronecker_kronecker_one hu hu0 hstep k (l + 1) j
      (finrank_kronecker k (l + 1))
    have hassoc : (u k ⊗ₖ u (l + 1)) ⊗ₖ u 1 = (u k ⊗ₖ (u (l + 1) ⊗ₖ u 1)).submatrix
        (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) := by
      ext ⟨⟨a, b⟩, c⟩ ⟨⟨d, e⟩, f⟩
      simp [mul_assoc]
    rw [hassoc, finrank_intertwiners_submatrix] at hleft
    obtain ⟨U, V, hU, hV, hUU, hVV, hUV, hsum⟩ := hstep l
    have hVU : Vᴴ * U = 0 := by simpa using congr_arg conjTranspose hUV
    set f : Bool → ℕ := fun b ↦ cond b (l + 2) l
    set W : ∀ b, Matrix (σ (l + 1) × σ 1) (σ (f b)) ℂ := Bool.rec V U
    rw [finrank_intertwiners_sum (o := Bool) (σ := fun b ↦ σ k × σ (f b))
      (w := fun b ↦ u k ⊗ₖ u (f b))
      (kronecker_mem_unitary (hu.unitary _) (kronecker_mem_unitary (hu.unitary _) (hu.unitary _)))
      (fun b ↦ kronecker_mem_unitary (hu.unitary _) (hu.unitary _))
      (fun b ↦ (1 : Matrix (σ k) (σ k) ℂ) ⊗ₖ W b)
      (fun b ↦ kronecker_mem_intertwiners (one_mem_intertwiners _)
        (by cases b; exacts [hV, hU]))
      (fun b ↦ by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
          show (W b)ᴴ * W b = 1 by cases b; exacts [hVV, hUU], one_kronecker_one])
      (fun b c h ↦ by
        rw [conjTranspose_kronecker, ← mul_kronecker_mul,
          show (W b)ᴴ * W c = 0 by
            cases b <;> cases c; exacts [absurd rfl h, hVU, hUV, absurd rfl h],
          Matrix.kronecker_zero])
      (by
        simp only [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul,
          Fintype.sum_bool]
        rw [← kronecker_add]
        exact (congr_arg _ hsum).trans one_kronecker_one), Fintype.sum_bool] at hleft
    simp only [f, cond_true, cond_false, finrank_kronecker k l j] at hleft
    have key : fusionMult k l j + fusionMult k (l + 2) j =
        (if j = 0 then 0 else fusionMult k (l + 1) (j - 1)) + fusionMult k (l + 1) (j + 1) := by
      unfold fusionMult
      split_ifs <;> omega
    omega

/-- The Clebsch–Gordan decomposition of a product of two members. -/
theorem exists_unitary_fusion (k l : ℕ) :
    ∃ U ∈ intertwiners (u k ⊗ₖ u l)
        (blockDiagonal' fun a : Fin (min k l + 1) ↦ u (k + l - 2 * (a : ℕ))),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  classical
  set f : Fin (min k l + 1) → ℕ := fun a ↦ k + l - 2 * (a : ℕ)
  have hsum := blockDiagonal'_mem_unitary fun a ↦ hu.unitary (f a)
  refine hu.exists_unitary_of_finrank_eq (kronecker_mem_unitary (hu.unitary _) (hu.unitary _))
    hsum (isGenerated_kronecker hu hu0 hstep k l)
    (.of_cover (fun a ↦ IsGenerated.member u (f a)) blockIncl
      (blockIncl_mem_intertwiners fun a ↦ u (f a)) sum_blockIncl) fun j ↦ ?_
  rw [finrank_kronecker hu hu0 hstep, finrank_intertwiners_blockDiagonal'
    (fun a ↦ hu.unitary (f a)) hsum]
  simp only [hu.finrank_member]
  unfold fusionMult
  by_cases hc : k ≤ l + j ∧ l ≤ k + j ∧ j ≤ k + l ∧ (k + l + j) % 2 = 0
  · rw [if_pos hc, Finset.sum_eq_single ⟨(k + l - j) / 2, by omega⟩ (fun a _ ha ↦ ?_) (by simp),
      if_pos (by simp only [f]; omega)]
    rw [if_neg fun h ↦ ha (Fin.ext (by simp only [f] at h; simp only; omega))]
  · rw [if_neg hc, Finset.sum_eq_zero fun a _ ↦ ?_]
    rw [if_neg fun h ↦ hc (by simp only [f] at h; have := a.isLt; omega)]

end Chain

end FreeOrth
