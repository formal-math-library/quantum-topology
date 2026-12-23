import Canon.Lemmas.Topology.OrthonormalFrameTrivial

/-!
# Frames and a choice of bases of the fibres

A choice of an orthonormal basis in every fibre of a family `E` of inner product spaces over
`B`, continuous or not, identifies the set of orthonormal frames with `B × O(n)`, compatibly
with the actions of the orthogonal group. For the topology that this identification carries
over from the product, the frames form a principal bundle over `B`, whatever the topology of
the total space of `E` is. The fibres of a vector bundle of rank `n` have dimension `n`.
-/

open Bundle

namespace Bundle.OrthonormalFrameB

variable {B : Type*} {n : ℕ} {E : B → Type*}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

/-- A choice `s` of an orthonormal basis in every fibre identifies the set of frames with
`B × O(n)`: a frame `(x, b)` corresponds to `(x, g)`, where `b j = ∑ i, g j i • s x i`. -/
noncomputable def equivProdOfBases (s : ∀ x, OrthonormalBasis (Fin n) ℝ (E x)) :
    OrthonormalFrameB n E ≃ B × Matrix.orthogonalGroup (Fin n) ℝ where
  toFun p := (p.proj, frameMatrix (s p.proj) p.basis)
  invFun q := ⟨q.1, rotateBasis q.2 (s q.1)⟩
  left_inv p := by
    obtain ⟨x, b⟩ := p
    change (⟨x, rotateBasis (frameMatrix (s x) b) (s x)⟩ : OrthonormalFrameB n E) = ⟨x, b⟩
    rw [rotateBasis_frameMatrix]
  right_inv q := by
    obtain ⟨x, g⟩ := q
    change (x, frameMatrix (s x) (rotateBasis g (s x))) = (x, g)
    rw [frameMatrix_rotateBasis]

/-- Under `equivProdOfBases` the orthogonal group acts by left multiplication on the second
factor. -/
theorem equivProdOfBases_smul (s : ∀ x, OrthonormalBasis (Fin n) ℝ (E x))
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (p : OrthonormalFrameB n E) :
    equivProdOfBases s (g • p) = (p.proj, g * (equivProdOfBases s p).2) := by
  change (p.proj, frameMatrix (s p.proj) (rotateBasis g p.basis)) =
    (p.proj, g * frameMatrix (s p.proj) p.basis)
  rw [frameMatrix_rotateBasis_right]

/-- For the topology that a choice of an orthonormal basis in every fibre carries over from
`B × O(n)` to the set of frames, the frames form a principal bundle over `B`. -/
theorem isPrincipalBundle_proj_induced_equivProdOfBases [TopologicalSpace B]
    (s : ∀ x, OrthonormalBasis (Fin n) ℝ (E x)) :
    @IsPrincipalBundle (Matrix.orthogonalGroup (Fin n) ℝ) _ _ (OrthonormalFrameB n E) B
      (TopologicalSpace.induced (equivProdOfBases s) inferInstance) _ _ proj :=
  @IsPrincipalBundle.of_homeomorph (Matrix.orthogonalGroup (Fin n) ℝ) _ _ (OrthonormalFrameB n E)
    B (TopologicalSpace.induced (equivProdOfBases s) inferInstance) _ _ _
    (@Equiv.toHomeomorphOfIsInducing _ _ (TopologicalSpace.induced (equivProdOfBases s)
      inferInstance) _ (equivProdOfBases s) (@Topology.IsInducing.mk _ _
        (TopologicalSpace.induced (equivProdOfBases s) inferInstance) _ _ rfl))
    (equivProdOfBases_smul s)

variable [TopologicalSpace B] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]

/-- Every fibre of a vector bundle of rank `n` with inner product has an orthonormal basis
indexed by `Fin n`. -/
theorem nonempty_orthonormalBasis (x : B) : Nonempty (OrthonormalBasis (Fin n) ℝ (E x)) := by
  obtain ⟨p, hp⟩ := (isPrincipalBundle_proj (n := n) (E := E)).surjective x
  subst hp
  exact ⟨p.basis⟩

include n in
/-- The fibres of a vector bundle of rank `n` with inner product are finite-dimensional. -/
theorem finiteDimensional_fibre (x : B) : FiniteDimensional ℝ (E x) := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis (n := n) (E := E) x
  exact Module.Basis.finiteDimensional_of_finite b.toBasis

/-- The fibres of a vector bundle of rank `n` with inner product have dimension `n`. -/
theorem finrank_fibre (x : B) : Module.finrank ℝ (E x) = n := by
  obtain ⟨b⟩ := nonempty_orthonormalBasis (n := n) (E := E) x
  simpa using Module.finrank_eq_card_basis b.toBasis

end Bundle.OrthonormalFrameB
