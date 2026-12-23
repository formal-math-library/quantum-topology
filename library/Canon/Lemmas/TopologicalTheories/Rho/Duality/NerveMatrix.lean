/-
The matrices of operators on the truncated complex of a nerve.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.NerveCohomology

/-!
# Operators on the complex of a nerve as matrices

The tuples of a nerve of dimension at most `m + 1` index rational matrices.  A family of matrices
indexed by two degrees is assembled into one matrix, and linear maps between chains of tuples give
blocks.  The coboundary and the round trip through singular chains are the basic examples.

## Main definitions

* `FarTopology.Rho.Duality.Idx N m`: the indices, at the positions `idxPos`.
* `FarTopology.Rho.Duality.coboundary`, `FarTopology.Rho.Duality.roundTrip`: the operators.

## Main results

* `FarTopology.Rho.Duality.coboundary_mul_coboundary`: a complex.
* `FarTopology.Rho.Duality.isLocal_coboundary`: the differential is local.
-/

open Matrix Finsupp TopologicalFour.LTwo TopologicalFour.Twisted SingularSubdivision

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) (m : ℕ)

/-- The tuples of a nerve of dimension at most `m + 1`. -/
abbrev Idx : Type := Σ q : Fin (m + 2), N.Tuple q

/-- The position of a tuple. -/
def idxPos (i : Idx N m) : X := N.tuplePos i.2

/-- A family of blocks as one matrix. -/
def assemble (F : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ) : Matrix (Idx N m) (Idx N m) ℚ :=
  Matrix.of fun i j => F i.1 j.1 i.2 j.2

variable {N m} {F G : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ}

/-- Assembled matrices agree if their blocks in the range of degrees do. -/
theorem assemble_congr (h : ∀ k l, k ≤ m + 1 → l ≤ m + 1 → F k l = G k l) :
    assemble N m F = assemble N m G :=
  Matrix.ext fun i j => by
    simp [assemble, h _ _ (Nat.lt_succ_iff.1 i.1.2) (Nat.lt_succ_iff.1 j.1.2)]

/-- Assembly is additive. -/
theorem assemble_add : assemble N m F + assemble N m G = assemble N m (F + G) := rfl

/-- Assembly of a difference. -/
theorem assemble_sub : assemble N m F - assemble N m G = assemble N m (F - G) := rfl

/-- Assembly of a transpose. -/
theorem assemble_transpose : (assemble N m F)ᵀ = assemble N m fun k l => (F l k)ᵀ := rfl

/-- Assembly of a product. -/
theorem assemble_mul :
    assemble N m F * assemble N m G =
      assemble N m fun k l => ∑ q : Fin (m + 2), F k q * G q l := by
  refine Matrix.ext fun i j => ?_
  simp [assemble, Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]

/-- A family with local blocks assembles to a local matrix. -/
theorem isLocal_assemble {r : ℝ}
    (h : ∀ k l v w, F k l v w ≠ 0 → dist (N.tuplePos v) (N.tuplePos w) ≤ r) :
    IsLocal (idxPos N m) (idxPos N m) r (assemble N m F) :=
  fun _ _ hij => h _ _ _ _ hij

/-- The only term of a sum over the degrees in range. -/
theorem sum_eq_single_degree {M : Type*} [AddCommMonoid M] (f : ℕ → M) (q : ℕ)
    (h : ∀ l, l ≠ q → f l = 0) :
    ∑ l : Fin (m + 2), f l = if q < m + 2 then f q else 0 := by
  split_ifs with hq
  · exact Finset.sum_eq_single (⟨q, hq⟩ : Fin (m + 2))
      (fun l _ hl => h _ fun e => hl (Fin.ext e)) (by simp)
  · exact Finset.sum_eq_zero fun l _ => h _ fun e => hq (e ▸ l.2)

variable (N)

/-- The family of blocks of degree one. -/
def upFam (M : ∀ l, Matrix (N.Tuple (l + 1)) (N.Tuple l) ℚ) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => if h : k = l + 1 then fun v w => M l (h ▸ v) w else 0

/-- The family of blocks of degree zero. -/
def diagFam (M : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => if h : k = l then fun v w => M l (h ▸ v) w else 0

variable {N}

/-- A block of degree one. -/
theorem upFam_self (M : ∀ l, Matrix (N.Tuple (l + 1)) (N.Tuple l) ℚ) (l : ℕ) :
    upFam N M (l + 1) l = M l := by
  simp [upFam]
  rfl

/-- The other blocks of a family of degree one vanish. -/
theorem upFam_of_ne (M : ∀ l, Matrix (N.Tuple (l + 1)) (N.Tuple l) ℚ) {k l : ℕ}
    (h : k ≠ l + 1) : upFam N M k l = 0 := dif_neg h

/-- A block of degree zero. -/
theorem diagFam_self (M : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ) (l : ℕ) :
    diagFam N M l l = M l := by
  simp [diagFam]
  rfl

/-- The other blocks of a family of degree zero vanish. -/
theorem diagFam_of_ne (M : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ) {k l : ℕ} (h : k ≠ l) :
    diagFam N M k l = 0 := dif_neg h

variable (M : ∀ l, Matrix (N.Tuple (l + 1)) (N.Tuple l) ℚ)
  (T : ∀ l, Matrix (N.Tuple l) (N.Tuple l) ℚ)

/-- A product with a family of degree one on the left. -/
theorem upFam_mul : assemble N m (upFam N M) * assemble N m F =
    assemble N m fun k l => match k with
      | 0 => 0
      | q + 1 => M q * F q l := by
  rw [assemble_mul]
  refine assemble_congr fun k l hk _ => ?_
  cases k with
  | zero => exact Finset.sum_eq_zero fun q _ => by rw [upFam_of_ne M (by omega), Matrix.zero_mul]
  | succ q =>
    rw [sum_eq_single_degree (fun p => upFam N M (q + 1) p * F p l) q fun p hp => by
      rw [upFam_of_ne M (by omega), Matrix.zero_mul], if_pos (by omega), upFam_self]

/-- A product with a family of degree one on the right. -/
theorem mul_upFam : assemble N m F * assemble N m (upFam N M) =
    assemble N m fun k l => if l + 1 < m + 2 then F k (l + 1) * M l else 0 := by
  rw [assemble_mul]
  refine assemble_congr fun k l _ _ => ?_
  rw [sum_eq_single_degree (fun p => F k p * upFam N M p l) (l + 1) fun p hp => by
    rw [upFam_of_ne M hp, Matrix.mul_zero], upFam_self]

/-- A product with the transpose of a family of degree one on the left. -/
theorem upFam_transpose_mul : (assemble N m (upFam N M))ᵀ * assemble N m F =
    assemble N m fun k l => if k + 1 < m + 2 then (M k)ᵀ * F (k + 1) l else 0 := by
  rw [assemble_transpose, assemble_mul]
  refine assemble_congr fun k l _ _ => ?_
  rw [sum_eq_single_degree (fun p => (upFam N M p k)ᵀ * F p l) (k + 1) fun p hp => by
    rw [upFam_of_ne M hp, Matrix.transpose_zero, Matrix.zero_mul], upFam_self]

/-- A product with the transpose of a family of degree one on the right. -/
theorem mul_upFam_transpose : assemble N m F * (assemble N m (upFam N M))ᵀ =
    assemble N m fun k l => match l with
      | 0 => 0
      | q + 1 => F k q * (M q)ᵀ := by
  rw [assemble_transpose, assemble_mul]
  refine assemble_congr fun k l _ hl => ?_
  cases l with
  | zero =>
    exact Finset.sum_eq_zero fun q _ => by
      rw [upFam_of_ne M (by omega), Matrix.transpose_zero, Matrix.mul_zero]
  | succ q =>
    rw [sum_eq_single_degree (fun p => F k p * (upFam N M (q + 1) p)ᵀ) q fun p hp => by
      rw [upFam_of_ne M (by omega), Matrix.transpose_zero, Matrix.mul_zero],
      if_pos (by omega), upFam_self]

/-- A product with a family of degree zero on the left. -/
theorem diagFam_mul : assemble N m (diagFam N T) * assemble N m F =
    assemble N m fun k l => T k * F k l := by
  rw [assemble_mul]
  refine assemble_congr fun k l hk _ => ?_
  rw [sum_eq_single_degree (fun p => diagFam N T k p * F p l) k fun p hp => by
    rw [diagFam_of_ne T (Ne.symm hp), Matrix.zero_mul], if_pos (by omega), diagFam_self]

/-- A product with a family of degree zero on the right. -/
theorem mul_diagFam : assemble N m F * assemble N m (diagFam N T) =
    assemble N m fun k l => F k l * T l := by
  rw [assemble_mul]
  refine assemble_congr fun k l _ hl => ?_
  rw [sum_eq_single_degree (fun p => F k p * diagFam N T p l) l fun p hp => by
    rw [diagFam_of_ne T hp, Matrix.mul_zero], if_pos (by omega), diagFam_self]

/-- A product with the transpose of a family of degree zero on the left. -/
theorem diagFam_transpose_mul : (assemble N m (diagFam N T))ᵀ * assemble N m F =
    assemble N m fun k l => (T k)ᵀ * F k l := by
  rw [assemble_transpose, assemble_mul]
  refine assemble_congr fun k l hk _ => ?_
  rw [sum_eq_single_degree (fun p => (diagFam N T p k)ᵀ * F p l) k fun p hp => by
    rw [diagFam_of_ne T hp, Matrix.transpose_zero, Matrix.zero_mul], if_pos (by omega),
    diagFam_self]

omit M T

section Block

variable {I J K : Type*}

/-- The matrix of a linear map between based groups, on cochains. -/
def opBlock (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) : Matrix I J ℚ :=
  Matrix.of fun i j => ((D (single i 1) j : ℤ) : ℚ)

/-- The matrix of a sum. -/
theorem opBlock_add (D E : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) :
    opBlock (D + E) = opBlock D + opBlock E := by
  ext i j
  simp [opBlock]

/-- The matrix of zero. -/
theorem opBlock_zero : opBlock (0 : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) = 0 := by
  ext i j
  simp [opBlock]

/-- A value of a composite. -/
theorem linearMap_apply_apply_eq_sum [Fintype J] (E : (J →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ)) (c : J →₀ ℤ)
    (k : K) : E c k = ∑ j, c j * E (single j 1) k := by
  classical
  conv_lhs => rw [← Finsupp.univ_sum_single c]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]

/-- The matrix of a composite is the product in the opposite order. -/
theorem opBlock_comp [Fintype J] (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (E : (J →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ)) : opBlock (E ∘ₗ D) = opBlock D * opBlock E := by
  ext i k
  simp [opBlock, Matrix.mul_apply, linearMap_apply_apply_eq_sum E (D (single i 1)) k]

/-- A nonzero entry comes from the support. -/
theorem mem_support_of_opBlock {D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)} {i : I} {j : J}
    (h : opBlock D i j ≠ 0) : j ∈ (D (single i 1)).support :=
  Finsupp.mem_support_iff.2 fun h0 => h (by simp [opBlock, h0])

end Block

variable (N m)

/-- The coboundary of the truncated complex of a nerve. -/
def coboundary : Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m (upFam N fun l => opBlock (N.tupleBdry l))

/-- Straightening followed by taking nearest tuples, on cochains. -/
def roundTrip : Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m (diagFam N fun l => opBlock (N.toTuples l ∘ₗ N.ofTuples l))

/-- The coboundary squares to zero. -/
theorem coboundary_mul_coboundary : coboundary N m * coboundary N m = 0 := by
  rw [coboundary, upFam_mul, show (0 : Matrix (Idx N m) (Idx N m) ℚ) = assemble N m 0 from rfl]
  refine assemble_congr fun k l _ _ => ?_
  cases k with
  | zero => rfl
  | succ q =>
    by_cases h : q = l + 1
    · subst h
      simp only [upFam_self, Pi.zero_apply]
      rw [← opBlock_comp, show N.tupleBdry l ∘ₗ N.tupleBdry (l + 1) = 0
        from LinearMap.ext fun c => N.tupleBdry_tupleBdry c, opBlock_zero]
    · simp [upFam_of_ne _ h]

/-- The coboundary is local. -/
theorem isLocal_coboundary :
    IsLocal (idxPos N m) (idxPos N m) ε (coboundary N m) :=
  isLocal_assemble fun k l v w h => by
    by_cases hk : k = l + 1
    · subst hk
      rw [upFam_self] at h
      exact N.dist_le_of_mem_tupleBdry (mem_support_of_opBlock h)
    · simp [upFam_of_ne _ hk] at h

end FarTopology.Rho.Duality

end
