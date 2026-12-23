import Canon.Topology.OrthonormalFrameBundle.Rotate

/-!
# Laws of the action of the orthogonal group on orthonormal frames

The vectors of a precomposed basis, the unit and multiplication laws of the right action
`Bundle.OrthonormalFrameB.rotate`, and the behaviour of the base point.

`Bundle.rotateBasis g b` is the basis `j ↦ ∑ i, g j i • b i` that the left action of the
orthogonal matrix `g` makes of the orthonormal basis `b`: the precomposition with `g⁻¹`.  For
two orthonormal bases `b`, `b'` indexed by `Fin n`, the matrix `frameMatrix b b'` with entries
`⟪b i, b' j⟫` in row `j` and column `i` is orthogonal and is the unique orthogonal matrix `g`
with `rotateBasis g b = b'`: the orthogonal group acts freely and transitively on the
orthonormal frames of one fibre.
-/

open Bundle

namespace Bundle

section Basis

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The `j`-th vector of the precomposed basis is `∑ i, h i j • b i`. -/
theorem precompBasis_apply (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) (j : Fin n) :
    precompBasis h b j = ∑ i, (h : Matrix (Fin n) (Fin n) ℝ) i j • b i :=
  congrFun (OrthonormalBasis.coe_mk _ _) j

/-- The orthonormal basis `j ↦ ∑ i, g j i • b i` that the left action of an orthogonal matrix
`g` makes of an orthonormal basis `b`: the precomposition with `g⁻¹`. -/
noncomputable def rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) : OrthonormalBasis (Fin n) ℝ V :=
  precompBasis g⁻¹ b

/-- The `j`-th vector of the rotated basis is `∑ i, g j i • b i`. -/
theorem rotateBasis_apply (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) (j : Fin n) :
    rotateBasis g b j = ∑ i, (g : Matrix (Fin n) (Fin n) ℝ) j i • b i :=
  precompBasis_apply g⁻¹ b j

/-- Precomposing with a matrix is rotating by its inverse. -/
theorem precompBasis_eq_rotateBasis_inv (h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) : precompBasis h b = rotateBasis h⁻¹ b := by
  rw [rotateBasis, inv_inv]

/-- The identity matrix leaves an orthonormal basis unchanged. -/
theorem rotateBasis_one (b : OrthonormalBasis (Fin n) ℝ V) : rotateBasis 1 b = b := by
  refine DFunLike.ext _ _ (fun j => ?_)
  simp [rotateBasis_apply, Matrix.one_apply]

/-- Rotating by a product is rotating by the right factor first, then by the left one. -/
theorem rotateBasis_mul (g h : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) :
    rotateBasis (g * h) b = rotateBasis g (rotateBasis h b) := by
  refine DFunLike.ext _ _ (fun j => ?_)
  simp only [rotateBasis_apply, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul,
    Submonoid.coe_mul]
  rw [Finset.sum_comm]

/-- The matrix with entry `⟪b i, b' j⟫` in row `j` and column `i` is orthogonal. -/
theorem frameMatrix_mem (b b' : OrthonormalBasis (Fin n) ℝ V) :
    (Matrix.of fun j i => inner ℝ (b i) (b' j)) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  have h := b.sum_inner_mul_inner (b' j) (b' k)
  rw [orthonormal_iff_ite.mp b'.orthonormal j k] at h
  rw [← h]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [real_inner_comm (b i) (b' j)]

/-- The orthogonal matrix carrying the orthonormal basis `b` to the orthonormal basis `b'`:
its entry in row `j` and column `i` is `⟪b i, b' j⟫`. -/
noncomputable def frameMatrix (b b' : OrthonormalBasis (Fin n) ℝ V) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of fun j i => inner ℝ (b i) (b' j), frameMatrix_mem b b'⟩

/-- The entries of `frameMatrix`. -/
theorem frameMatrix_apply (b b' : OrthonormalBasis (Fin n) ℝ V) (j i : Fin n) :
    (frameMatrix b b' : Matrix (Fin n) (Fin n) ℝ) j i = inner ℝ (b i) (b' j) := rfl

/-- Rotating `b` by `frameMatrix b b'` gives `b'`. -/
theorem rotateBasis_frameMatrix (b b' : OrthonormalBasis (Fin n) ℝ V) :
    rotateBasis (frameMatrix b b') b = b' := by
  refine DFunLike.ext _ _ (fun j => ?_)
  rw [rotateBasis_apply]
  simp only [frameMatrix_apply]
  exact b.sum_repr' (b' j)

/-- The matrix from `b` to the rotated basis `rotateBasis g b` is `g`. -/
theorem frameMatrix_rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) : frameMatrix b (rotateBasis g b) = g := by
  refine Subtype.ext (Matrix.ext fun j i => ?_)
  rw [frameMatrix_apply, rotateBasis_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
  simp

/-- The matrix from `b` to a rotated basis: rotating the target multiplies on the left. -/
theorem frameMatrix_rotateBasis_right (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b b' : OrthonormalBasis (Fin n) ℝ V) :
    frameMatrix b (rotateBasis g b') = g * frameMatrix b b' := by
  conv_lhs => rw [← rotateBasis_frameMatrix b b', ← rotateBasis_mul]
  exact frameMatrix_rotateBasis _ _

/-- An orthogonal matrix is determined by the basis it carries a given basis to. -/
theorem rotateBasis_injective (b : OrthonormalBasis (Fin n) ℝ V) :
    Function.Injective (fun g : Matrix.orthogonalGroup (Fin n) ℝ => rotateBasis g b) := by
  intro g h hgh
  rw [← frameMatrix_rotateBasis g b, ← frameMatrix_rotateBasis h b]
  exact congrArg (frameMatrix b) hgh

/-- A combination of the rotated basis is the combination of the old basis whose coefficients
are obtained with the transposed matrix. -/
theorem sum_smul_rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) (d : Fin n → ℝ) :
    ∑ j, d j • rotateBasis g b j =
      ∑ i, (∑ j, (g : Matrix (Fin n) (Fin n) ℝ) j i * d j) • b i := by
  simp only [rotateBasis_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_comm]

/-- Rotating the basis and multiplying the coefficients by the same orthogonal matrix does not
change a linear combination. -/
theorem sum_mulVec_smul_rotateBasis (g : Matrix.orthogonalGroup (Fin n) ℝ)
    (b : OrthonormalBasis (Fin n) ℝ V) (c : Fin n → ℝ) :
    ∑ j, (g : Matrix (Fin n) (Fin n) ℝ).mulVec c j • rotateBasis g b j = ∑ i, c i • b i := by
  rw [sum_smul_rotateBasis]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp g.2) i)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ k, ∑ j, (g : Matrix (Fin n) (Fin n) ℝ) j i *
      ((g : Matrix (Fin n) (Fin n) ℝ) j k * c k) = (if i = k then 1 else 0) * c k := by
    intro k
    rw [← h k, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  simp only [h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- The coefficients of a linear combination of an orthonormal basis are determined by it. -/
theorem eq_of_sum_smul_eq (b : OrthonormalBasis (Fin n) ℝ V) {c d : Fin n → ℝ}
    (h : ∑ i, c i • b i = ∑ i, d i • b i) : c = d := by
  funext k
  have hc := congrArg (fun v => inner ℝ (b k) v) h
  simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal] at hc
  simpa using hc

end Basis

namespace OrthonormalFrameB

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- Precomposing a frame with a matrix is rotating its basis by the inverse matrix. -/
theorem rotate_eq_mk (h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    rotate h p = .mk p.proj (rotateBasis h⁻¹ p.basis) :=
  congrArg (OrthonormalFrameB.mk p.proj) (precompBasis_eq_rotateBasis_inv h p.basis)

/-- The identity matrix fixes every frame. -/
theorem one_rotate (p : OrthonormalFrameB n E) : rotate 1 p = p := by
  rw [rotate_eq_mk, inv_one, rotateBasis_one]
  rfl

/-- `rotate` is a right action: precomposing with a product is precomposing with the left
factor first. -/
theorem mul_rotate (g h : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    rotate (g * h) p = rotate h (rotate g p) := by
  rw [rotate_eq_mk, rotate_eq_mk h, rotate_eq_mk g, mul_inv_rev, rotateBasis_mul]
  rfl

/-- The action is free: an orthogonal matrix is determined by what it does to one frame. -/
theorem rotate_left_injective (p : OrthonormalFrameB n E) :
    Function.Injective (fun g : Matrix.orthogonalGroup (Fin n) ℝ => rotate g p) := by
  obtain ⟨x, b⟩ := p
  intro g h hgh
  have h2 : rotateBasis g⁻¹ b = rotateBasis h⁻¹ b := by
    have h3 : (⟨x, rotateBasis g⁻¹ b⟩ : OrthonormalFrameB n E) = ⟨x, rotateBasis h⁻¹ b⟩ := by
      rw [← precompBasis_eq_rotateBasis_inv, ← precompBasis_eq_rotateBasis_inv]
      exact hgh
    exact eq_of_heq (TotalSpace.mk.inj h3).2
  exact inv_injective (rotateBasis_injective b h2)

end OrthonormalFrameB

end Bundle
