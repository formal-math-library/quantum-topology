import Canon.Lemmas.VonNeumann.AllOperators
import Canon.Lemmas.VonNeumann.Diagonal
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The centre of some von Neumann algebras

The centre of a von Neumann algebra `M` on a complex Hilbert space `H` is the set `M ∩ M'`. This
file computes it, as a set of operators, for the algebras used in the tests of the notion of
factor.

## Main statements

* `VonNeumannAlgebra.inter_commutant_eq_range_algebraMap_iff`: the centre is the set of scalar
  operators exactly when each central element is a scalar multiple of the identity.
* `VonNeumannAlgebra.inter_commutant_allOperators`, `inter_commutant_scalarOperators`: the centre
  of all operators, and of the scalar operators, is the set of scalar operators.
* `VonNeumannAlgebra.coe_ne_range_algebraMap`: an algebra containing the projection onto the line
  of the first of two orthonormal vectors is not the algebra of scalars.
* `DiagonalOperators.inter_commutant_diagonal_ne`: the centre of the diagonal operators on
  `ℓ²(ι)` is not the set of scalar operators when `ι` has two elements.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The centre `M ∩ M'` is the set of scalar operators exactly when each central element of `M`
is a scalar multiple of the identity. -/
theorem inter_commutant_eq_range_algebraMap_iff (M : VonNeumannAlgebra H) :
    (M : Set (H →L[ℂ] H)) ∩ (M.commutant : Set (H →L[ℂ] H)) =
        Set.range (algebraMap ℂ (H →L[ℂ] H)) ↔
      ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  constructor
  · intro h z hz hz'
    have hmem : z ∈ (M : Set (H →L[ℂ] H)) ∩ (M.commutant : Set (H →L[ℂ] H)) := ⟨hz, hz'⟩
    rw [h] at hmem
    obtain ⟨c, rfl⟩ := hmem
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · intro h
    refine Set.Subset.antisymm ?_ ?_
    · rintro z ⟨hz, hz'⟩
      obtain ⟨c, rfl⟩ := h z hz hz'
      exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
    · rintro _ ⟨c, rfl⟩
      exact ⟨M.toStarSubalgebra.algebraMap_mem c,
        mem_commutant_iff.mpr fun g _ => (Algebra.commutes c g).symm⟩

/-- The centre of the algebra of all bounded operators is the set of scalar operators. -/
theorem inter_commutant_allOperators :
    (allOperators H : Set (H →L[ℂ] H)) ∩ ((allOperators H).commutant : Set (H →L[ℂ] H)) =
      Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  rw [inter_commutant_eq_range_algebraMap_iff]
  intro z _ hz
  rw [mem_commutant_iff] at hz
  exact exists_eq_smul_one_of_commute_rankOne z fun u v => hz _ (mem_allOperators _)

/-- The centre of the algebra of scalar operators is the set of scalar operators. -/
theorem inter_commutant_scalarOperators :
    (scalarOperators H : Set (H →L[ℂ] H)) ∩ ((scalarOperators H).commutant : Set (H →L[ℂ] H)) =
      Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  rw [inter_commutant_eq_range_algebraMap_iff]
  intro z hz _
  exact mem_scalarOperators.1 hz

/-- The algebra of scalar operators, as a set. -/
theorem coe_scalarOperators :
    (scalarOperators H : Set (H →L[ℂ] H)) = Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  ext z
  rw [SetLike.mem_coe, mem_scalarOperators]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- Scalar operators commute with each other. -/
theorem mul_comm_of_mem_scalarOperators {x y : H →L[ℂ] H} (hx : x ∈ scalarOperators H)
    (hy : y ∈ scalarOperators H) : x * y = y * x := by
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 hx
  obtain ⟨d, rfl⟩ := mem_scalarOperators.1 hy
  rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

/-- A nonzero idempotent scalar operator is the identity. -/
theorem eq_one_of_isIdempotentElem_of_mem_scalarOperators {e : H →L[ℂ] H}
    (he : e ∈ scalarOperators H) (hp : IsIdempotentElem e) (h0 : e ≠ 0) : e = 1 := by
  obtain ⟨c, rfl⟩ := mem_scalarOperators.1 he
  have h1 : (1 : H →L[ℂ] H) ≠ 0 := by
    intro h
    apply h0
    rw [h, smul_zero]
  have h2 : (c * c) • (1 : H →L[ℂ] H) = c • (1 : H →L[ℂ] H) := by
    have h3 := hp.eq
    rwa [smul_mul_smul_comm, mul_one] at h3
  have h4 : (c * c - c) • (1 : H →L[ℂ] H) = 0 := by rw [sub_smul, h2, sub_self]
  have h5 : c * c - c = 0 := by
    rcases smul_eq_zero.mp h4 with h | h
    · exact h
    · exact absurd h h1
  have hc0 : c ≠ 0 := by
    intro h
    apply h0
    rw [h, zero_smul]
  have hc1 : c = 1 := by
    have h6 : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact h5
    rcases mul_eq_zero.mp h6 with h | h
    · exact absurd h hc0
    · exact sub_eq_zero.mp h
  rw [hc1, one_smul]

/-- A von Neumann algebra that contains the projection onto the line of the first of two
orthonormal vectors is not the algebra of scalar operators. -/
theorem coe_ne_range_algebraMap (M : VonNeumannAlgebra H) {ξ η : H} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hξη : ⟪ξ, η⟫_ℂ = 0) (hM : InnerProductSpace.rankOne ℂ ξ ξ ∈ M) :
    (M : Set (H →L[ℂ] H)) ≠ Set.range (algebraMap ℂ (H →L[ℂ] H)) := by
  intro h
  have hmem : InnerProductSpace.rankOne ℂ ξ ξ ∈ (M : Set (H →L[ℂ] H)) := hM
  rw [h] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact rankOne_ne_smul_one hξ hη hξη c (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))

end VonNeumannAlgebra

namespace DiagonalOperators

variable {ι : Type*} [DecidableEq ι]

/-- A coordinate projection of `ℓ²(ι)` is not a scalar operator when `ι` has another element. -/
theorem coordProj_ne_smul_one {i j : ι} (hij : i ≠ j) (c : ℂ) :
    coordProj ι i ≠ c • (1 : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) := by
  refine VonNeumannAlgebra.rankOne_ne_smul_one (norm_single_one i) (norm_single_one j) ?_ c
  rw [lp.inner_single_left, lp.single_apply_ne _ _ _ hij]
  simp

/-- A coordinate projection of `ℓ²(ι)` is a nonzero positive operator. -/
theorem coordProj_pos (i : ι) : 0 < coordProj ι i := by
  have hp : IsStarProjection (coordProj ι i) :=
    InnerProductSpace.isStarProjection_rankOne_self (norm_single_one i)
  refine lt_of_le_of_ne hp.nonneg fun h => ?_
  have h1 := congrArg
    (fun T : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 => T (lp.single 2 i (1 : ℂ)) i) h
  simp only [zero_apply, coordProj_apply, lp.single_apply_self] at h1
  simp at h1

/-- The centre of the diagonal operators on `ℓ²(ι)` is not the set of scalar operators when `ι`
has two distinct elements: the coordinate projections are central. -/
theorem inter_commutant_diagonal_ne {i j : ι} (hij : i ≠ j) :
    (diagonal ι : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) ∩
        ((diagonal ι).commutant : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) ≠
      Set.range (algebraMap ℂ (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) := by
  intro h
  have hmem : coordProj ι i ∈
      (diagonal ι : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) ∩
        ((diagonal ι).commutant : Set (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2)) := by
    refine ⟨coordProj_mem_diagonal i, ?_⟩
    rw [VonNeumannAlgebra.coe_commutant, centralizer_diagonal]
    exact coordProj_mem_diagonal i
  rw [h] at hmem
  obtain ⟨c, hc⟩ := hmem
  exact coordProj_ne_smul_one hij c (hc.symm.trans (Algebra.algebraMap_eq_smul_one c))

end DiagonalOperators
