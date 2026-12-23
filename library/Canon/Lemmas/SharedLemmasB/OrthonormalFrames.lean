import Canon.Geometry.Manifold.Bordism.HnStructure
import Canon.Topology.OrthonormalFrameBundle

/-!
# Two definitions of the bundle of orthonormal frames

The orthonormal frames of a Riemannian manifold, and the principal bundle of the orthonormal frames
of a vector bundle with inner product, taken for the tangent bundle, are the same space over the
manifold, with the same vectors and the same action of the orthogonal group:
`SharedLemmasB.exists_homeomorph_orthonormalFrameBundle`.
-/

open Bundle

namespace SharedLemmasB

/-- The two descriptions of the action of an orthogonal matrix on orthonormal bases agree: one
composes the coordinates with the inverse isometry, the other forms the combinations whose
coefficients are the columns of the matrix. -/
theorem ofRepr_trans_symm_eq_precompBasis {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (b : OrthonormalBasis (Fin n) ℝ V)
    (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    OrthonormalBasis.ofRepr (b.repr.trans (Matrix.orthogonalGroup.toLinearIsometryEquiv n A).symm) =
      precompBasis A b := by
  refine DFunLike.ext _ _ fun j ↦ ?_
  have h (i : Fin n) : Matrix.orthogonalGroup.toLinearIsometryEquiv n A
      (EuclideanSpace.single j 1) i = (A : Matrix (Fin n) (Fin n) ℝ) i j := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
      (WithLp.toLp 2 (Pi.single j 1)) i = _
    rw [Matrix.toEuclideanCLM_toLp]
    exact congrFun (Matrix.mulVec_single_one _ j) i
  rw [precompBasis_apply, ← OrthonormalBasis.repr_symm_single]
  refine (b.sum_repr_symm
    (Matrix.orthogonalGroup.toLinearIsometryEquiv n A (EuclideanSpace.single j 1))).symm.trans ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h]

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H) (X : Type*) [TopologicalSpace X]
  [ChartedSpace H X] [RiemannianBundle (fun x : X ↦ TangentSpace I x)] [IsManifold I 1 X]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun x : X ↦ TangentSpace I x)]

/-- The orthonormal frames of a Riemannian manifold `X` form the bundle of orthonormal frames of its
tangent bundle. The homeomorphism lies over `X` and keeps the vectors of a frame; what the matrix
`A` does on the right in the first space, its inverse does on the left in the second. -/
theorem exists_homeomorph_orthonormalFrameBundle :
    ∃ e : OrthonormalFrameBundle I X ≃ₜ
        (orthonormalFrameBundle n (fun x : X ↦ TangentSpace I x)).TotalSpace,
      (∀ b, (orthonormalFrameBundle n (fun x : X ↦ TangentSpace I x)).proj (e b) = b.proj) ∧
      (∀ b, e b = OrthonormalFrameB.mk b.proj b.frame) ∧
      ∀ (b : OrthonormalFrameBundle I X) (A : Matrix.orthogonalGroup (Fin n) ℝ),
        e (b.smul A) = A⁻¹ • e b := by
  let e : OrthonormalFrameBundle I X ≃ OrthonormalFrameB n (fun x : X ↦ TangentSpace I x) :=
    { toFun b := .mk b.proj b.frame
      invFun p := ⟨p.proj, p.basis⟩ }
  refine ⟨e.toHomeomorphOfIsInducing ⟨?_⟩, fun _ ↦ rfl, fun _ ↦ rfl, fun b A ↦ ?_⟩
  · exact (induced_compose (f := e) (g := fun p => (p.proj, fun i => (⟨p.proj, p.basis i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) fun x : X ↦ TangentSpace I x)))).symm
  · exact (congrArg (OrthonormalFrameB.mk b.proj)
      (ofRepr_trans_symm_eq_precompBasis b.frame A)).trans
      (OrthonormalFrameB.rotate_eq_smul A (e b))

end SharedLemmasB
