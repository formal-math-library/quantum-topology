/-
The matrix of the cup product on the nerve of a closed manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.NerveMatrix

/-!
# The cup product matrix

For a cycle `z` of degree `m` and a nerve, the cup product on the small chain of `z` of the
extensions of two cochains of the nerve, with signs that make it a chain map to the dual, is a
local matrix `P` with `dᵀ P = P d`.  It sees a cochain only through the round trip, up to local
homotopies: `P t ≃ P` and `tᵀ P ≃ P`.

## Main definitions

* `FarTopology.Rho.Duality.smallCycle`: the small chain of a cycle.
* `FarTopology.Rho.Duality.cupBlock`, `FarTopology.Rho.Duality.cupMatrix`: the matrices.
* `FarTopology.Rho.Duality.cupSign`: the signs; the one of degree two is `1`.

## Main results

* `FarTopology.Rho.Duality.coboundary_transpose_mul_cupMatrix`: the chain map.
* `FarTopology.Rho.Duality.exists_cupMatrix_mul_roundTrip`,
  `FarTopology.Rho.Duality.exists_roundTrip_transpose_mul_cupMatrix`: the homotopies.
-/

open Matrix Finsupp SingularSubdivision CategoryTheory Simplicial Opposite AlgebraicTopology
open TopologicalFour.LTwo TopologicalFour.Twisted

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε)

/-- The sign of the cup product in degree `k`. -/
def cupSign (n : ℕ) : ℚ :=
  match n with
  | 0 => -1
  | k + 1 => -((-1) ^ k * cupSign k)

/-- The sign in the middle degree of a four-manifold is `1`, in the top degree `-1`. -/
theorem cupSign_two_four : cupSign 2 = 1 ∧ cupSign 4 = -1 := by
  norm_num [cupSign]

/-- The small chain of a singular chain. -/
def smallCycle {m : ℕ} (z : singularChain X m) : singularChain X m :=
  (chainEquiv (TopCat.of X) m).symm (toSmall N.cover m (chainEquiv (TopCat.of X) m z))

/-- The small chain of a cycle is a cycle. -/
theorem singularChainBoundary_smallCycle {m : ℕ} {z : singularChain X (m + 1)}
    (hz : singularChainBoundary X (m + 1) z = 0) :
    singularChainBoundary X (m + 1) (smallCycle N z) = 0 := by
  rw [singularChainBoundary_succ_eq_intBoundary] at hz ⊢
  apply (chainEquiv (TopCat.of X) m).injective
  rw [map_zero, chainEquiv_intBoundary, smallCycle, LinearEquiv.apply_symm_apply, sbdry_toSmall,
    ← chainEquiv_intBoundary, hz, map_zero, map_zero]

/-- The simplices of the small chain are small. -/
theorem isSmall_of_mem_smallCycle {m : ℕ} {z : singularChain X m}
    {σ : Simplex X m} (hσ : σ ∈ (smallCycle N z).support) :
    IsSmall N.cover (SingularSimplex.toMap σ) := by
  rw [mem_support_chainEquiv, smallCycle, LinearEquiv.apply_symm_apply] at hσ
  exact smallSupp_toSmall N.cover_interior _ _ hσ

section Along

variable {k l : ℕ}

/-- The coefficient at a tuple of the values of an operator, as a cochain. -/
def entryAlong (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (v : N.Tuple k) : Simplex X l → ℚ :=
  fun σ => (D (single (SingularSimplex.toMap σ) 1) v : ℚ)

variable {N}

/-- The coboundary of an entry of an operator is the entry of the composite. -/
theorem singularCoboundary_entryAlong (D : SChain X l →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (v : N.Tuple k) :
    singularCoboundary ℚ X ℚ l (entryAlong N D v) = entryAlong N (D ∘ₗ sbdry X l) v := by
  funext σ
  rw [singularCoboundary_apply, entryAlong, LinearMap.comp_apply, sbdry_single, map_sum,
    Finsupp.finsetSum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, zsmul_eq_mul, Int.cast_mul]
  rfl

end Along

section Block

variable {k l k' l' n : ℕ}

/-- The cup product on the chain `c` of the readings of the basis cochains along two
operators. -/
def cupBlock (c : singularChain X n) (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) : Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  Matrix.of fun v w => linearCombination ℤ
    (cochainCupAux (LinearMap.mul ℚ ℚ) k' l' n (entryAlong N D v)
      (entryAlong N D' w)) c

variable {N}

/-- The block as a sum over the simplices of the chain. -/
theorem cupBlock_apply (c : singularChain X n) (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) (v : N.Tuple k) (w : N.Tuple l) :
    cupBlock N c D D' v w = c.sum fun σ a => (a : ℚ) *
      ((D (single (SingularSimplex.toMap
          ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k' n).op σ)) 1) v : ℚ) *
        (D' (single (SingularSimplex.toMap
          ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l' n).op σ)) 1) w : ℚ)) := by
  simp [cupBlock, linearCombination_apply, cochainCupAux_apply, entryAlong]

/-- A linear operator after the first reading. -/
theorem opBlock_transpose_mul_cupBlock {j : ℕ} (c : singularChain X n)
    (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ))
    (E : (N.Tuple k →₀ ℤ) →ₗ[ℤ] (N.Tuple j →₀ ℤ)) :
    (opBlock E)ᵀ * cupBlock N c D D' = cupBlock N c (E ∘ₗ D) D' := by
  ext v w
  simp only [Matrix.mul_apply, cupBlock_apply, Finsupp.sum, Finset.mul_sum, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.comp_apply, linearMap_apply_apply_eq_sum E]
  push_cast
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [opBlock, Matrix.of_apply]
  ring

/-- A linear operator after the second reading. -/
theorem cupBlock_mul_opBlock {j : ℕ} (c : singularChain X n)
    (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ))
    (E : (N.Tuple l →₀ ℤ) →ₗ[ℤ] (N.Tuple j →₀ ℤ)) :
    cupBlock N c D D' * opBlock E = cupBlock N c D (E ∘ₗ D') := by
  ext v w
  simp only [Matrix.mul_apply, cupBlock_apply, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.comp_apply, linearMap_apply_apply_eq_sum E]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [opBlock, Matrix.of_apply]
  ring

/-- The block is additive in the first operator. -/
theorem cupBlock_add_left (c : singularChain X n) (D E : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) :
    cupBlock N c (D + E) D' = cupBlock N c D D' + cupBlock N c E D' := by
  ext v w
  simp [cupBlock_apply, Finsupp.sum, mul_add, add_mul, Finset.sum_add_distrib]

/-- The block is additive in the second operator. -/
theorem cupBlock_add_right (c : singularChain X n) (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (D' E : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) :
    cupBlock N c D (D' + E) = cupBlock N c D D' + cupBlock N c D E := by
  ext v w
  simp [cupBlock_apply, Finsupp.sum, mul_add, Finset.sum_add_distrib]

/-- **Stokes' formula.**  On a cycle a boundary is moved from one factor to the other. -/
theorem cupBlock_sbdry_left {c : singularChain X n} (hc : singularChainBoundary X n c = 0)
    (hn : n = k' + l' + 1) (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) :
    cupBlock N c (D ∘ₗ sbdry X k') D' =
      -((-1 : ℚ) ^ k') • cupBlock N c D (D' ∘ₗ sbdry X l') := by
  subst hn
  ext v w
  have h := congrArg (fun φ => linearCombination ℤ φ c)
    (singularCoboundary_cochainCupAux (R := ℚ) (X := X) (LinearMap.mul ℚ ℚ) k' l'
      (entryAlong N D v) (entryAlong N D' w))
  simp only [linearCombination_singularCoboundary_eq, hc, map_zero,
    singularCoboundary_entryAlong] at h
  simp only [linearCombination_apply, Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_add,
    Finset.sum_add_distrib, smul_comm _ ((-1 : ℤ) ^ k'), ← Finset.smul_sum] at h
  simp only [cupBlock, Matrix.of_apply, Matrix.smul_apply, linearCombination_apply, Finsupp.sum,
    smul_eq_mul]
  simp only [zsmul_eq_mul] at h ⊢
  push_cast at h
  rw [eq_neg_of_add_eq_zero_left h.symm]
  ring

/-- A block of two local readings on small simplices is local. -/
theorem dist_le_of_cupBlock {z : singularChain X n} {r s : ℝ}
    {D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ)} {D' : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)}
    (hD : ∀ σ : C(Splx k', X), IsSmall N.cover σ → ∀ v ∈ (D (single σ 1)).support,
      dist (simplexPos σ) (N.tuplePos v) ≤ r)
    (hD' : ∀ σ : C(Splx l', X), IsSmall N.cover σ → ∀ v ∈ (D' (single σ 1)).support,
      dist (simplexPos σ) (N.tuplePos v) ≤ s)
    {v : N.Tuple k} {w : N.Tuple l} (h : cupBlock N (smallCycle N z) D D' v w ≠ 0) :
    dist (N.tuplePos v) (N.tuplePos w) ≤ r + ε + s := by
  rw [cupBlock_apply, Finsupp.sum] at h
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hsm := isSmall_of_mem_smallCycle N hσ
  have hrange : ∀ {a : ℕ} (f : ⦋a⦌ ⟶ ⦋n⦌), Set.range (SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ)) ⊆ Set.range (SingularSimplex.toMap σ) := by
    rintro a f _ ⟨t, rfl⟩
    exact ⟨_, (SingularSimplex.toMap_map_op_apply f σ t).symm⟩
  obtain ⟨U, hU, hσU⟩ := hsm
  set a := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k' n).op σ)
    with ha
  set b := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l' n).op σ)
    with hb
  have haU : IsSmall N.cover a := ⟨U, hU, (hrange _).trans hσU⟩
  have hbU : IsSmall N.cover b := ⟨U, hU, (hrange _).trans hσU⟩
  have h1 := hD a haU v (Finsupp.mem_support_iff.2 fun h0 => hne (by rw [h0]; simp))
  have h2 := hD' b hbU w (Finsupp.mem_support_iff.2 fun h0 => hne (by rw [h0]; simp))
  have h3 : dist (simplexPos a) (simplexPos b) < ε :=
    N.dist_lt_of_mem_cover U hU _ ((hrange _).trans hσU ⟨_, rfl⟩) _
      ((hrange _).trans hσU ⟨_, rfl⟩)
  linarith [dist_triangle4 (N.tuplePos v) (simplexPos a) (simplexPos b) (N.tuplePos w),
    dist_comm (N.tuplePos v) (simplexPos a)]

end Block

section Matrices

variable {m : ℕ}

/-- The blocks of the cup product. -/
def cupFam (z : singularChain X m) : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := fun k l =>
  if k + l = m then cupSign k • cupBlock N (smallCycle N z) (N.toTuples k) (N.toTuples l) else 0

/-- The cup product on the small chain of a chain, with signs. -/
def cupMatrix (z : singularChain X m) : Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m (cupFam N z)

/-- The chain map to the nerve moves a small simplex by at most twice the scale. -/
theorem dist_le_of_mem_toTuples_small {k : ℕ} (σ : C(Splx k, X)) (hσ : IsSmall N.cover σ)
    (v : N.Tuple k) (hv : v ∈ (N.toTuples k (single σ 1)).support) :
    dist (simplexPos σ) (N.tuplePos v) ≤ 2 * ε :=
  (N.dist_le_of_mem_toTuples (fun t u => (N.dist_lt_of_isSmall hσ t u).le) hv).trans_eq (by ring)

/-- The retraction homotopy read on the nerve moves a small simplex by at most six times the
scale. -/
theorem dist_le_of_mem_toTuples_retraction (hε : 0 < ε) {k : ℕ} (σ : C(Splx k, X))
    (hσ : IsSmall N.cover σ) (v : N.Tuple (k + 1))
    (hv : v ∈ ((N.toTuples (k + 1) ∘ₗ N.retractionHomotopy k) (single σ 1)).support) :
    dist (simplexPos σ) (N.tuplePos v) ≤ 6 * ε := by
  classical
  rw [LinearMap.comp_apply] at hv
  obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.1 (support_apply_subset (N.toTuples (k + 1)) _ hv)
  obtain ⟨h1, h2⟩ := N.dist_le_of_mem_retractionHomotopy hε
    (fun t u => (N.dist_lt_of_isSmall hσ t u).le) hτ
  linarith [N.dist_le_of_mem_toTuples h1 hvτ,
    dist_triangle (simplexPos σ) (simplexPos τ) (N.tuplePos v)]

/-- The cup product matrix is local. -/
theorem isLocal_cupMatrix (z : singularChain X m) :
    IsLocal (idxPos N m) (idxPos N m) (5 * ε) (cupMatrix N z) :=
  isLocal_assemble fun k l v w h => by
    by_cases hkl : k + l = m
    · rw [cupFam, if_pos hkl, Matrix.smul_apply, smul_eq_mul] at h
      exact (dist_le_of_cupBlock (dist_le_of_mem_toTuples_small N)
        (dist_le_of_mem_toTuples_small N) (right_ne_zero_of_mul h)).trans_eq (by ring)
    · simp [cupFam, hkl] at h

/-- **The cup product is a chain map to the dual.** -/
theorem coboundary_transpose_mul_cupMatrix {z : singularChain X (m + 1)}
    (hz : singularChainBoundary X (m + 1) z = 0) :
    (coboundary N (m + 1))ᵀ * cupMatrix N z = cupMatrix N z * coboundary N (m + 1) := by
  rw [coboundary, cupMatrix, upFam_transpose_mul, mul_upFam]
  refine assemble_congr fun k l _ _ => ?_
  by_cases h : k + 1 + l = m + 1
  · rw [if_pos (by omega), if_pos (by omega), cupFam, cupFam, if_pos h, if_pos (by omega),
      Matrix.mul_smul, Matrix.smul_mul, opBlock_transpose_mul_cupBlock, cupBlock_mul_opBlock,
      show N.tupleBdry k ∘ₗ N.toTuples (k + 1) = N.toTuples k ∘ₗ sbdry X k from
        LinearMap.ext fun c => N.tupleBdry_toTuples c,
      show N.tupleBdry l ∘ₗ N.toTuples (l + 1) = N.toTuples l ∘ₗ sbdry X l from
        LinearMap.ext fun c => N.tupleBdry_toTuples c,
      cupBlock_sbdry_left (singularChainBoundary_smallCycle N hz) (by omega), smul_smul]
    congr 1
    rw [cupSign]
    rcases neg_one_pow_eq_or ℚ k with e | e <;> simp [e]
  · have e1 : cupFam N z (k + 1) l = 0 := if_neg h
    have e2 : cupFam N z k (l + 1) = 0 := if_neg (by omega)
    simp [e1, e2]

/-- The blocks of the homotopy for the second factor. -/
def homotopyRightFam (z : singularChain X m) : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => match l with
  | 0 => 0
  | j + 1 => if k + j = m then cupSign k • cupBlock N (smallCycle N z) (N.toTuples k)
      (N.toTuples (j + 1) ∘ₗ N.retractionHomotopy j) else 0

/-- The blocks of the homotopy for the first factor. -/
def homotopyLeftFam (z : singularChain X m) : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => match k with
  | 0 => 0
  | j + 1 => if j + l = m then cupSign j • cupBlock N (smallCycle N z)
      (N.toTuples (j + 1) ∘ₗ N.retractionHomotopy j) (N.toTuples l) else 0

/-- The round trip after the chain map to the nerve, in degree zero. -/
theorem roundTrip_toTuples_zero :
    (N.toTuples 0 ∘ₗ N.ofTuples 0) ∘ₗ N.toTuples 0 = N.toTuples 0 +
      N.tupleBdry 0 ∘ₗ N.toTuples 1 ∘ₗ N.retractionHomotopy 0 :=
  LinearMap.ext fun c => by
    simp [N.ofTuples_toTuples_zero, N.tupleBdry_toTuples]

/-- The round trip after the chain map to the nerve, in positive degrees. -/
theorem roundTrip_toTuples (j : ℕ) :
    (N.toTuples (j + 1) ∘ₗ N.ofTuples (j + 1)) ∘ₗ N.toTuples (j + 1) = N.toTuples (j + 1) +
      (N.tupleBdry (j + 1) ∘ₗ N.toTuples (j + 2) ∘ₗ N.retractionHomotopy (j + 1) +
        (N.toTuples (j + 1) ∘ₗ N.retractionHomotopy j) ∘ₗ sbdry X j) :=
  LinearMap.ext fun c => by
    simp [N.ofTuples_toTuples, N.tupleBdry_toTuples]

/-- **The cup product sees only the round trip of the second factor.** -/
theorem exists_cupMatrix_mul_roundTrip (hε : 0 < ε) {z : singularChain X (m + 1)}
    (hz : singularChainBoundary X (m + 1) z = 0) :
    ∃ H, IsLocal (idxPos N (m + 1)) (idxPos N (m + 1)) (9 * ε) H ∧
      cupMatrix N z * roundTrip N (m + 1) - cupMatrix N z =
        (coboundary N (m + 1))ᵀ * H + H * coboundary N (m + 1) := by
  refine ⟨assemble N (m + 1) (homotopyRightFam N z), isLocal_assemble fun k l v w h => ?_, ?_⟩
  · cases l with
    | zero => simp [homotopyRightFam] at h
    | succ j =>
      by_cases hkl : k + j = m + 1
      · simp only [homotopyRightFam, if_pos hkl, Matrix.smul_apply, smul_eq_mul] at h
        exact (dist_le_of_cupBlock (dist_le_of_mem_toTuples_small N)
          (dist_le_of_mem_toTuples_retraction N hε) (right_ne_zero_of_mul h)).trans_eq (by ring)
      · simp [homotopyRightFam, hkl] at h
  rw [cupMatrix, roundTrip, coboundary, mul_diagFam, assemble_sub, upFam_transpose_mul, mul_upFam,
    assemble_add]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hkl : k + l = m + 1
  swap
  · have e1 : cupFam N z k l = 0 := if_neg hkl
    have e2 : homotopyRightFam N z (k + 1) l = 0 := by
      cases l with
      | zero => rfl
      | succ j => simp only [homotopyRightFam]; rw [if_neg]; omega
    have e3 : homotopyRightFam N z k (l + 1) = 0 := by
      simp only [homotopyRightFam]; rw [if_neg]; omega
    simp [e1, e2, e3]
  rw [cupFam, if_pos hkl, if_pos (by omega), if_pos (by omega), Matrix.smul_mul,
    cupBlock_mul_opBlock, ← smul_sub]
  simp only [homotopyRightFam, if_pos hkl, Matrix.smul_mul]
  rw [cupBlock_mul_opBlock]
  cases l with
  | zero =>
    rw [roundTrip_toTuples_zero, cupBlock_add_right, add_sub_cancel_left]
    simp
  | succ j =>
    rw [roundTrip_toTuples, cupBlock_add_right, add_sub_cancel_left, cupBlock_add_right, smul_add]
    simp only
    rw [if_pos (by omega), Matrix.mul_smul, opBlock_transpose_mul_cupBlock,
      show N.tupleBdry k ∘ₗ N.toTuples (k + 1) = N.toTuples k ∘ₗ sbdry X k from
        LinearMap.ext fun c => N.tupleBdry_toTuples c,
      cupBlock_sbdry_left (singularChainBoundary_smallCycle N hz) (by omega), smul_smul]
    refine (add_comm _ _).trans (congrArg (· + _) (congrArg (· • _) ?_))
    rw [cupSign]
    rcases neg_one_pow_eq_or ℚ k with e | e <;> simp [e]

/-- **The cup product sees only the round trip of the first factor.** -/
theorem exists_roundTrip_transpose_mul_cupMatrix (hε : 0 < ε) {z : singularChain X (m + 1)}
    (hz : singularChainBoundary X (m + 1) z = 0) :
    ∃ H, IsLocal (idxPos N (m + 1)) (idxPos N (m + 1)) (9 * ε) H ∧
      (roundTrip N (m + 1))ᵀ * cupMatrix N z - cupMatrix N z =
        (coboundary N (m + 1))ᵀ * H + H * coboundary N (m + 1) := by
  refine ⟨assemble N (m + 1) (homotopyLeftFam N z), isLocal_assemble fun k l v w h => ?_, ?_⟩
  · cases k with
    | zero => simp [homotopyLeftFam] at h
    | succ j =>
      by_cases hkl : j + l = m + 1
      · simp only [homotopyLeftFam, if_pos hkl, Matrix.smul_apply, smul_eq_mul] at h
        exact (dist_le_of_cupBlock (dist_le_of_mem_toTuples_retraction N hε)
          (dist_le_of_mem_toTuples_small N) (right_ne_zero_of_mul h)).trans_eq (by ring)
      · simp [homotopyLeftFam, hkl] at h
  rw [cupMatrix, roundTrip, coboundary, diagFam_transpose_mul, assemble_sub, upFam_transpose_mul,
    mul_upFam, assemble_add]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hkl : k + l = m + 1
  swap
  · have e1 : cupFam N z k l = 0 := if_neg hkl
    have e2 : homotopyLeftFam N z (k + 1) l = 0 := by
      simp only [homotopyLeftFam]; rw [if_neg]; omega
    have e3 : homotopyLeftFam N z k (l + 1) = 0 := by
      cases k with
      | zero => rfl
      | succ j => simp only [homotopyLeftFam]; rw [if_neg]; omega
    simp [e1, e2, e3]
  rw [cupFam, if_pos hkl, if_pos (by omega), if_pos (by omega), Matrix.mul_smul,
    opBlock_transpose_mul_cupBlock, ← smul_sub]
  simp only [homotopyLeftFam, if_pos hkl, Matrix.mul_smul]
  rw [opBlock_transpose_mul_cupBlock]
  cases k with
  | zero =>
    rw [roundTrip_toTuples_zero, cupBlock_add_left, add_sub_cancel_left]
    simp
  | succ j =>
    rw [roundTrip_toTuples, cupBlock_add_left, add_sub_cancel_left, cupBlock_add_left, smul_add]
    simp only
    rw [if_pos (by omega), Matrix.smul_mul, cupBlock_mul_opBlock,
      show N.tupleBdry l ∘ₗ N.toTuples (l + 1) = N.toTuples l ∘ₗ sbdry X l from
        LinearMap.ext fun c => N.tupleBdry_toTuples c,
      cupBlock_sbdry_left (singularChainBoundary_smallCycle N hz) (by omega), smul_smul]
    congr 2
    rw [cupSign]
    rcases neg_one_pow_eq_or ℚ j with e | e <;> simp [e]

end Matrices

end FarTopology.Rho.Duality

end
