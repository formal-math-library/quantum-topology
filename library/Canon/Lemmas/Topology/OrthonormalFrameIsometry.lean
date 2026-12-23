import Canon.Lemmas.Topology.OrthonormalFrameRotate

/-!
# The action on orthonormal frames in terms of isometries

An orthonormal basis of an `n`-dimensional inner product space is the same as a linear isometry `u`
from `ℝⁿ` onto the space.  In these terms the action of an orthogonal matrix `h` on the frames of a
vector bundle is the precomposition `u ↦ u ∘ h`, and it is simply transitive on the frames over one
point of the base.

## Main results

* `Bundle.OrthonormalFrameB.rotate_eq_mk_iff_comp`: the action is the precomposition with `h`.
* `Bundle.OrthonormalFrameB.existsUnique_rotate_eq_iff`: two frames lie over one point exactly when
  the action of one matrix, and of only one, carries the first to the second.
-/

namespace Bundle.OrthonormalFrameB

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- **The action in terms of isometries**: a matrix `h` carries the frame `u` to the frame `v` over
the same point exactly when `v = u ∘ h`, for the isometries from `ℝⁿ` onto the fibre that the frames
are. -/
theorem rotate_eq_mk_iff_comp (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E)
    (b : OrthonormalBasis (Fin n) ℝ (E p.proj)) :
    rotate h p = mk p.proj b ↔
      ∀ c, b.repr.symm c = p.basis.repr.symm (Matrix.toEuclideanLin h.1 c) := by
  have key : ∀ c, (precompBasis h p.basis).repr.symm c =
      p.basis.repr.symm (Matrix.toEuclideanLin h.1 c) := fun c => by
    rw [← OrthonormalBasis.sum_repr_symm, ← OrthonormalBasis.sum_repr_symm]
    simp only [precompBasis_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_smul]
    exact congrArg (· • p.basis i) (Finset.sum_congr rfl fun j _ => mul_comm _ _)
  refine ⟨fun hb c => ?_, fun hb => congrArg (mk p.proj) (DFunLike.ext _ _ fun i => ?_)⟩
  · rw [← key, eq_of_heq (TotalSpace.mk.inj hb).2]
  · rw [← OrthonormalBasis.repr_symm_single, ← OrthonormalBasis.repr_symm_single, key, hb]

/-- **The orbits of the action are the fibres of the frame bundle**, and the action is free: two
frames lie over one point exactly when a single matrix carries the first to the second. -/
theorem existsUnique_rotate_eq_iff (p q : OrthonormalFrameB n E) :
    (∃! h : Matrix.orthogonalGroup (Fin n) ℝ, rotate h p = q) ↔ p.proj = q.proj := by
  refine ⟨fun h => ?_, fun hpq => ?_⟩
  · obtain ⟨_, rfl⟩ := h.exists
    rfl
  obtain ⟨x, b⟩ := p
  obtain ⟨y, b'⟩ := q
  obtain rfl : x = y := hpq
  have hb : rotate (frameMatrix b b')⁻¹ (mk x b) = mk x b' := by
    rw [rotate_eq_mk, inv_inv]
    exact congrArg (mk x) (rotateBasis_frameMatrix b b')
  exact ⟨_, hb, fun h hh => rotate_left_injective _ (hh.trans hb.symm)⟩

end Bundle.OrthonormalFrameB
