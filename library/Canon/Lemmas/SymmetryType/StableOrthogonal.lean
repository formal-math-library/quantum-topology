/-
The stable orthogonal group formed along `A ↦ diag(1, A)` and the one formed along
`A ↦ diag(A, 1)` are isomorphic.
-/
import Canon.AlgebraicTopology.TQFT.SymmetryType.Stabilization
import Canon.Lemmas.Matrix.BlockOne
import Canon.Topology.VectorBundle.StringStructure

/-!
# The two stable orthogonal groups

The stable orthogonal group `Matrix.orthogonalGroup.Stable` is the colimit of the groups `O(m)`
along the block embeddings `A ↦ diag(1, A)`, and `StableOrthogonalGroup` is the colimit
along `A ↦ diag(A, 1)`.  Reversing the order of the coordinates of `ℝᵐ` is an automorphism of
`O(m)` that carries `diag(1, A)` to `diag(A', 1)`, where `A'` is `A` with its coordinates
reversed, so the two colimits are isomorphic.
-/

open Matrix

namespace Matrix

/-- Reversing the coordinates carries `diag(1, A)` to `diag(A', 1)`, where `A'` is the matrix `A`
with its coordinates reversed. -/
theorem succDiag_submatrix_rev {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (succDiag A).submatrix Fin.rev Fin.rev =
      blockOne (Nat.le_succ m) (A.submatrix Fin.rev Fin.rev) := by
  ext i j
  rw [blockOne_apply, submatrix_apply]
  induction i using Fin.lastCases with
  | last =>
    rw [Fin.rev_last, dif_neg (fun h => lt_irrefl m (by simpa using h.1))]
    induction j using Fin.lastCases with
    | last => rw [Fin.rev_last, succDiag_zero_zero, if_pos rfl]
    | cast j =>
      rw [Fin.rev_castSucc, succDiag_zero_succ, if_neg (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.rev_last, Fin.rev_castSucc, succDiag_succ_zero,
        dif_neg (fun h => lt_irrefl m (by simpa using h.2)),
        if_neg (Fin.castSucc_lt_last i).ne]
    | cast j =>
      rw [Fin.rev_castSucc, Fin.rev_castSucc, succDiag_succ_succ,
        dif_pos ⟨by simp, by simp⟩]
      rfl

namespace orthogonalGroup

/-- The inclusion `O(d) → O(d + 1)` is the block matrix `diag(A, 1)`. -/
theorem coe_stabilize (d : ℕ) (A : orthogonalGroup (Fin d) ℝ) :
    (stabilize d A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      blockOne (Nat.le_add_right d 1) (A : Matrix (Fin d) (Fin d) ℝ) := by
  symm
  change blockOne (Nat.le_add_right d 1) (A : Matrix (Fin d) (Fin d) ℝ) =
    reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (A : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  ext i j
  rw [blockOne_apply]
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases x with a | b <;> rcases y with c | e
  · rw [fromBlocks_apply₁₁, dif_pos ⟨by simp, by simp⟩]
    congr 1
  · have hb : (finSumFinEquiv (Sum.inr e : Fin d ⊕ Fin 1) : ℕ) = d + e := by simp
    rw [fromBlocks_apply₁₂, dif_neg (fun hh => by omega), if_neg (fun hh => by
      have h1 := congrArg Fin.val hh
      have h2 : (finSumFinEquiv (Sum.inl a : Fin d ⊕ Fin 1) : ℕ) = a := by simp
      have := a.2
      omega)]
    rfl
  · have hb : (finSumFinEquiv (Sum.inr b : Fin d ⊕ Fin 1) : ℕ) = d + b := by simp
    rw [fromBlocks_apply₂₁, dif_neg (fun hh => by omega), if_neg (fun hh => by
      have h1 := congrArg Fin.val hh
      have h2 : (finSumFinEquiv (Sum.inl c : Fin d ⊕ Fin 1) : ℕ) = c := by simp
      have := c.2
      omega)]
    rfl
  · have hb : (finSumFinEquiv (Sum.inr b : Fin d ⊕ Fin 1) : ℕ) = d + b := by simp
    rw [fromBlocks_apply₂₂, dif_neg (fun hh => by omega), one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]

/-- The automorphism of `O(m)` that reverses the order of the coordinates of `ℝᵐ`: the matrix
`A` goes to the matrix with entries `A (m - 1 - i) (m - 1 - j)`. -/
def revEquiv (m : ℕ) : orthogonalGroup (Fin m) ℝ ≃* orthogonalGroup (Fin m) ℝ where
  toFun A := ⟨(A : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.revPerm Fin.revPerm, by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff (Fin m) ℝ).1 A.2, submatrix_one_equiv]⟩
  invFun A := ⟨(A : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.revPerm Fin.revPerm, by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, submatrix_mul_equiv,
      (mem_orthogonalGroup_iff (Fin m) ℝ).1 A.2, submatrix_one_equiv]⟩
  left_inv A := Subtype.ext (by ext i j; simp)
  right_inv A := Subtype.ext (by ext i j; simp)
  map_mul' A B := Subtype.ext (submatrix_mul_equiv _ _ _ _ _).symm

/-- As a matrix, `revEquiv m A` is the matrix `A` with the order of its rows and of its columns
reversed. -/
theorem coe_revEquiv {m : ℕ} (A : orthogonalGroup (Fin m) ℝ) :
    (revEquiv m A : Matrix (Fin m) (Fin m) ℝ) =
      (A : Matrix (Fin m) (Fin m) ℝ).submatrix Fin.rev Fin.rev :=
  rfl

/-- Reversing the order of the coordinates twice gives back the orthogonal matrix. -/
theorem revEquiv_revEquiv {m : ℕ} (A : orthogonalGroup (Fin m) ℝ) :
    revEquiv m (revEquiv m A) = A :=
  (revEquiv m).left_inv A

/-- Reversing the coordinates carries the block embedding `diag(1, A)` of `O(m)` in `O(m + 1)` to
the inclusion `diag(A', 1)` of the reversed matrix `A'`. -/
theorem revEquiv_succEmbedding (m : ℕ) (A : orthogonalGroup (Fin m) ℝ) :
    revEquiv (m + 1) (succEmbedding m A) = stabilize m (revEquiv m A) :=
  Subtype.ext ((succDiag_submatrix_rev _).trans (coe_stabilize m (revEquiv m A)).symm)

/-- Reversing the coordinates carries the block embedding `diag(1, …, 1, A)` of `O(i)` in `O(j)` to
the inclusion `diag(A', 1)` of the reversed matrix `A'`. -/
theorem revEquiv_succEmbeddingLE {i j : ℕ} (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ) :
    revEquiv j (succEmbeddingLE i j h A) =
      MonoidHom.natLERec stabilize i j h (revEquiv i A) := by
  induction j, h using Nat.le_induction with
  | base =>
    rw [succEmbeddingLE_self, MonoidHom.natLERec_apply, Nat.leRecOn_self]
    rfl
  | succ j h ih =>
    rw [succEmbeddingLE_succ h, MonoidHom.comp_apply, revEquiv_succEmbedding, ih,
      MonoidHom.natLERec_apply, MonoidHom.natLERec_apply, Nat.leRecOn_succ h]

/-- Reversing the coordinates carries the inclusion `diag(A, 1)` of `O(i)` in `O(j)` to the block
embedding `diag(1, …, 1, A')` of the reversed matrix `A'`. -/
theorem revEquiv_natLERec_stabilize {i j : ℕ} (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ) :
    revEquiv j (MonoidHom.natLERec stabilize i j h A) = succEmbeddingLE i j h (revEquiv i A) := by
  rw [← revEquiv_revEquiv (succEmbeddingLE i j h (revEquiv i A)), revEquiv_succEmbeddingLE,
    revEquiv_revEquiv]

/-- The stable orthogonal group formed along the block embeddings `A ↦ diag(1, A)` is isomorphic
to the one formed along the block embeddings `A ↦ diag(A, 1)`: an isomorphism carries the class of
a matrix `A` to the class of the matrix `A` with its coordinates reversed. -/
theorem exists_stable_mulEquiv :
    ∃ e : Stable ≃* _root_.StableOrthogonalGroup, ∀ (m : ℕ) (A : orthogonalGroup (Fin m) ℝ),
      e (toStable m A) = (⟦⟨m, revEquiv m A⟩⟧ : _root_.StableOrthogonalGroup) := by
  let ι : ∀ d : ℕ, orthogonalGroup (Fin d) ℝ →* _root_.StableOrthogonalGroup := fun d =>
    { toFun := fun A => ⟦⟨d, A⟩⟧
      map_one' := (DirectLimit.one_def (f := MonoidHom.natLERec stabilize) d).symm
      map_mul' := fun A B =>
        (DirectLimit.mul_def (f := MonoidHom.natLERec stabilize) d A B).symm }
  have h₁ : ∀ (i j : ℕ) (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ),
      ι i (revEquiv i A) = ι j (revEquiv j (succEmbeddingLE i j h A)) := fun i j h A => by
    rw [revEquiv_succEmbeddingLE]
    exact (DirectLimit.mk_apply (F := fun m => orthogonalGroup (Fin m) ℝ)
      (f := MonoidHom.natLERec stabilize) i j (revEquiv i A) h).symm
  have h₂ : ∀ (i j : ℕ) (h : i ≤ j) (A : orthogonalGroup (Fin i) ℝ),
      toStable i (revEquiv i A) =
        toStable j (revEquiv j (MonoidHom.natLERec stabilize i j h A)) := fun i j h A => by
    rw [revEquiv_natLERec_stabilize]
    exact (DirectLimit.mk_apply (F := fun m => orthogonalGroup (Fin m) ℝ)
      (f := succEmbeddingLE) i j (revEquiv i A) h).symm
  let F : Stable → _root_.StableOrthogonalGroup :=
    DirectLimit.lift succEmbeddingLE (fun m A => ι m (revEquiv m A)) h₁
  let G : _root_.StableOrthogonalGroup → Stable :=
    DirectLimit.lift (MonoidHom.natLERec stabilize) (fun m A => toStable m (revEquiv m A)) h₂
  have hFG : ∀ x, F (G x) = x := fun x => by
    induction x using DirectLimit.induction with
    | _ m A => exact congrArg (ι m) (revEquiv_revEquiv A)
  have hGF : ∀ x, G (F x) = x := fun x => by
    induction x using DirectLimit.induction with
    | _ m A => exact congrArg (toStable m) (revEquiv_revEquiv A)
  refine ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG, map_mul' := ?_ },
    fun m A => rfl⟩
  intro x y
  induction x, y using DirectLimit.induction₂ with
  | _ m A B =>
    change F (toStable m A * toStable m B) = F (toStable m A) * F (toStable m B)
    rw [← map_mul (toStable m)]
    exact (congrArg (ι m) (map_mul (revEquiv m) A B)).trans (map_mul _ _ _)

end orthogonalGroup

end Matrix
