import Canon.Lemmas.Comodule.RForm
import Canon.Lemmas.Hopf.CartierReduced
import Canon.Lemmas.InvariantTheory.Restriction.Image
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpAnnihilator

/-!
# The invariant form on the Lie algebra of a reductive group

The trace form of a faithful representation of a connected reductive group in characteristic zero
is non-degenerate on the Lie algebra, and the points of the group keep it.  As the points are
dense, its matrix `β` in a basis satisfies `CᵀβC = β` for the matrix `C` of coefficients of the
adjoint representation, so the form is invariant over all algebras.

## Main results

* `SatakeTheory.exists_invariantForm`: the matrix of an invariant form.
-/

noncomputable section

universe u

open HopfAlgebra WithConv

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]

/-- The matrix of a bilinear form that the points keep is invariant. -/
theorem transpose_coeff_mul_toMatrix_mul_coeff {M : FDComod.{u, u} k H} {n : ℕ}
    (b : Module.Basis (Fin n) k M) (B : LinearMap.BilinForm k M)
    (hB : ∀ (g : H →ₐ[k] k) (x y : M),
      B (FDComod.act g.toLinearMap M x) (FDComod.act g.toLinearMap M y) = B x y) :
    (Matrix.of (FDComod.coeff M b)).transpose *
        (LinearMap.BilinForm.toMatrix b B).map (algebraMap k H) * Matrix.of (FDComod.coeff M b) =
      (LinearMap.BilinForm.toMatrix b B).map (algebraMap k H) := by
  have : IsReduced H := isReduced_of_charZero (k := k)
  ext i j
  refine sub_eq_zero.1 (MvPolynomial.eq_zero_of_forall_algHom_apply_eq_zero (k := k) fun g => ?_)
  have h := hB g (b i) (b j)
  simp only [FDComod.act_basis, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, AlgHom.toLinearMap_apply] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.map_apply,
    LinearMap.BilinForm.toMatrix_apply, map_sub, map_sum, map_mul, AlgHom.commutes,
    Algebra.algebraMap_self, RingHom.id_apply, ← h, mul_comm, sub_self]

/-- **The invariant form on the Lie algebra** of a connected reductive group: its matrix is
symmetric, invertible and invariant under the adjoint representation. -/
theorem exists_invariantForm [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {n : ℕ}
    (b : Module.Basis (Fin n) k (adjointComodule k H)) :
    ∃ β : Matrix (Fin n) (Fin n) k, β.IsSymm ∧ IsUnit β.det ∧
      (Matrix.of (FDComod.coeff (adjointComodule k H) b)).transpose * β.map (algebraMap k H) *
        Matrix.of (FDComod.coeff (adjointComodule k H) b) = β.map (algebraMap k H) := by
  obtain ⟨M, hM⟩ := exists_comodule_adjoin_coeffSpan_eq_top (k := k) (H := H)
  obtain ⟨X, _, _, _, φ, hφ, hmax⟩ := exists_minimal_isTorus_ker (k := k) (H := H)
  let B : LinearMap.BilinForm k (adjointComodule k H) :=
    LieModule.traceForm k (PointDerivation k H) M
  have hB : B.SeparatingLeft := fun _ => hH.eq_zero_of_forall_traceForm hφ hM fun _ =>
    hH.mem_range_torusLieHom_of_forall_lie_eq_zero hφ hmax
  refine ⟨LinearMap.BilinForm.toMatrix b B, Matrix.ext fun i j => ?_,
    (Matrix.separatingLeft_iff_det_ne_zero.1
      ((LinearMap.BilinForm.separatingLeft_toMatrix_iff b).2 hB)).isUnit,
    transpose_coeff_mul_toMatrix_mul_coeff b B fun g x y => ?_⟩
  · simp only [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
    exact LieModule.traceForm_comm k (PointDerivation k H) M _ _
  · exact (congrArg₂ (fun x y => B x y) (convAction_adjointComodule_point g x)
      (convAction_adjointComodule_point g y)).trans
        (traceForm_lieAdjointRepresentation M (toConv g) x y)

end SatakeTheory
