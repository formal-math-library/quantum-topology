import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Basic constructions of von Neumann algebras

Mathlib's `VonNeumannAlgebra H` has no constructions beyond the commutant. This file provides

* `VonNeumannAlgebra.ofCommutant S`: the commutant of a set `S` of operators and their adjoints;
* `VonNeumannAlgebra.allOperators H`: all bounded operators on `H`;
* `VonNeumannAlgebra.scalarOperators H`: the scalar multiples of the identity;

and the fact that an operator commuting with all rank-one operators is a scalar.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A von Neumann algebra is closed under scalar multiplication. -/
theorem smul_mem (M : VonNeumannAlgebra H) (c : ℂ) {x : H →L[ℂ] H} (hx : x ∈ M) : c • x ∈ M :=
  M.toStarSubalgebra.smul_mem hx c

/-- A von Neumann algebra contains the scalar operators. -/
theorem smul_one_mem (M : VonNeumannAlgebra H) (c : ℂ) : c • (1 : H →L[ℂ] H) ∈ M :=
  M.smul_mem c (one_mem M)

/-- The commutant of a set `S` of operators together with their adjoints, as a von Neumann
algebra. -/
noncomputable def ofCommutant (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ S
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer ((StarSubalgebra.centralizer ℂ S :
      StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))) =
      ((StarSubalgebra.centralizer ℂ S : StarSubalgebra ℂ (H →L[ℂ] H)) : Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer, Set.centralizer_centralizer_centralizer]

/-- Membership in `ofCommutant S`: commuting with every element of `S` and with its adjoint. -/
theorem mem_ofCommutant {S : Set (H →L[ℂ] H)} {z : H →L[ℂ] H} :
    z ∈ ofCommutant S ↔ ∀ g ∈ S, g * z = z * g ∧ star g * z = z * star g :=
  StarSubalgebra.mem_centralizer_iff ℂ

/-- For a set closed under adjoints, membership in `ofCommutant S` is commuting with `S`. -/
theorem mem_ofCommutant_of_star_mem {S : Set (H →L[ℂ] H)} (hS : ∀ g ∈ S, star g ∈ S)
    {z : H →L[ℂ] H} : z ∈ ofCommutant S ↔ ∀ g ∈ S, g * z = z * g := by
  rw [mem_ofCommutant]
  exact ⟨fun h g hg => (h g hg).1, fun h g hg => ⟨h g hg, h _ (hS g hg)⟩⟩

variable (H) in
/-- The von Neumann algebra of all bounded operators on `H`. -/
noncomputable def allOperators : VonNeumannAlgebra H := ofCommutant ∅

/-- Every bounded operator belongs to `allOperators H`. -/
@[simp]
theorem mem_allOperators (x : H →L[ℂ] H) : x ∈ allOperators H := by
  rw [allOperators, mem_ofCommutant]
  intro g hg
  exact absurd hg (Set.notMem_empty g)

/-- Every von Neumann algebra on `H` is contained in `allOperators H`. -/
theorem le_allOperators (M : VonNeumannAlgebra H) : M ≤ allOperators H :=
  fun x _ => mem_allOperators x

omit [CompleteSpace H] in
/-- An operator that commutes with every rank-one operator is a scalar multiple of the
identity. -/
theorem exists_eq_smul_one_of_commute_rankOne (z : H →L[ℂ] H)
    (hz : ∀ x y : H, InnerProductSpace.rankOne ℂ x y * z = z * InnerProductSpace.rankOne ℂ x y) :
    ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  by_cases hH : ∀ u : H, u = 0
  · refine ⟨0, ?_⟩
    ext v
    rw [hH (z v), hH (((0 : ℂ) • (1 : H →L[ℂ] H)) v)]
  · simp only [not_forall] at hH
    obtain ⟨u, hu⟩ := hH
    refine ⟨inner ℂ u (z u) / inner ℂ u u, ?_⟩
    ext v
    have h := congrArg (fun T : H →L[ℂ] H => T u) (hz v u)
    simp only [mul_apply_eq_comp, InnerProductSpace.rankOne_apply] at h
    have huu : inner ℂ u u ≠ 0 := by
      simpa [inner_self_eq_zero] using hu
    simp only [smul_apply, one_apply_eq_self]
    rw [map_smul] at h
    rw [div_eq_mul_inv, mul_comm, mul_smul, h, smul_smul, inv_mul_cancel₀ huu, one_smul]

variable (H) in
/-- The von Neumann algebra of scalar multiples of the identity on `H`. -/
noncomputable def scalarOperators : VonNeumannAlgebra H := (allOperators H).commutant

/-- Membership in `scalarOperators H`. -/
theorem mem_scalarOperators {x : H →L[ℂ] H} :
    x ∈ scalarOperators H ↔ ∃ c : ℂ, x = c • (1 : H →L[ℂ] H) := by
  rw [scalarOperators, mem_commutant_iff]
  constructor
  · intro h
    exact exists_eq_smul_one_of_commute_rankOne x fun u v => h _ (mem_allOperators _)
  · rintro ⟨c, rfl⟩ g _
    rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The commutant of the scalars is everything. -/
theorem commutant_scalarOperators : (scalarOperators H).commutant = allOperators H := by
  rw [scalarOperators, commutant_commutant]

end VonNeumannAlgebra
