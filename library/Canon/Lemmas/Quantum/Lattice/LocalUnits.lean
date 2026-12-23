/-
Single-entry operators of volumes and faithfulness of representations of regions.
-/
import Canon.Lemmas.Quantum.Lattice.OnSiteAction

/-!
# Single-entry operators

The single-entry operators of a volume span it and reach a multiple of the identity from every
nonzero operator. Hence no element commuting with a volume other than zero annihilates a nonzero
operator of it, and a nontrivial representation of the algebra of a set of sites is isometric.

## Main results

* `Quantum.Lattice.matrixUnit`: the single-entry operators of a volume.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_norm_sub_apply_lt`: finite volumes are dense.
* `Quantum.Lattice.IsQuasiLocalAlgebra.injective_of_nontrivial`: representations are faithful.
-/

open Matrix

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ}

/-- The operator of a volume with the single nonzero entry `1` at `(u, v)`. -/
noncomputable def matrixUnit (X : Finset V) (u v : ∀ x : X, Fin (d x)) : VolumeOp d X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.single u v 1)

variable {X : Finset V}

/-- The matrix of a single-entry operator. -/
theorem opMatrix_matrixUnit (u v : ∀ x : X, Fin (d x)) :
    opMatrix (matrixUnit X u v) = Matrix.single u v 1 :=
  StarAlgEquiv.symm_apply_apply _ _

/-- Single-entry operators multiply as matrices do. -/
theorem matrixUnit_mul (u v u' v' : ∀ x : X, Fin (d x)) :
    matrixUnit X u v * matrixUnit X u' v' = if v = u' then matrixUnit X u v' else 0 := by
  rw [matrixUnit, matrixUnit, ← map_mul]
  split_ifs with h
  · subst h
    rw [Matrix.single_mul_single_same, mul_one]
    rfl
  · rw [Matrix.single_mul_single_of_ne (h := h), map_zero]

/-- The adjoint of a single-entry operator. -/
theorem star_matrixUnit (u v : ∀ x : X, Fin (d x)) :
    star (matrixUnit X u v) = matrixUnit X v u := by
  rw [matrixUnit, ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  rfl

/-- The diagonal single-entry operators sum to the identity. -/
theorem sum_matrixUnit_self (X : Finset V) : ∑ u, matrixUnit (d := d) X u u = 1 := by
  simp only [matrixUnit]
  rw [← map_sum, Matrix.sum_single_one, map_one]

/-- An operator is the combination of the single-entry operators with its entries. -/
theorem eq_sum_opMatrix_smul_matrixUnit (a : VolumeOp d X) :
    a = ∑ u, ∑ v, opMatrix a u v • matrixUnit X u v := by
  refine opMatrix_injective ?_
  rw [show opMatrix (∑ u, ∑ v, opMatrix a u v • matrixUnit X u v) =
    ∑ u, ∑ v, opMatrix a u v • opMatrix (matrixUnit X u v) by simp [opMatrix]]
  simp only [opMatrix_matrixUnit, Matrix.smul_single, smul_eq_mul, mul_one]
  exact Matrix.matrix_eq_sum_single _

/-- Every entry times the identity lies in the two-sided ideal of the operator. -/
theorem sum_matrixUnit_mul_mul (a : VolumeOp d X) (u v : ∀ x : X, Fin (d x)) :
    ∑ k, matrixUnit X k u * a * matrixUnit X v k = opMatrix a u v • 1 := by
  refine opMatrix_injective ?_
  rw [show opMatrix (∑ k, matrixUnit X k u * a * matrixUnit X v k) =
    ∑ k, opMatrix (matrixUnit X k u) * opMatrix a * opMatrix (matrixUnit X v k) by simp [opMatrix],
    show opMatrix (opMatrix a u v • (1 : VolumeOp d X)) = opMatrix a u v • 1 by simp [opMatrix],
    ← Matrix.sum_single_one, Finset.smul_sum]
  simp only [opMatrix_matrixUnit, Matrix.single_mul_mul_single, one_mul, mul_one,
    Matrix.smul_single, smul_eq_mul]

/-- A nonzero operator has a nonzero entry. -/
theorem exists_opMatrix_ne_zero {a : VolumeOp d X} (ha : a ≠ 0) : ∃ u v, opMatrix a u v ≠ 0 := by
  by_contra hn
  push Not at hn
  exact ha (opMatrix_injective (Matrix.ext fun u v => (hn u v).trans
    (by rw [show opMatrix (0 : VolumeOp d X) = 0 from map_zero _]; rfl)))

namespace IsQuasiLocalAlgebra

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- An element that commutes with a volume and annihilates a nonzero operator of it is zero. -/
theorem eq_zero_of_mul_apply_eq_zero {a : VolumeOp d X} (ha : a ≠ 0) {c : A}
    (hc : ∀ b, Commute c (ι X b)) (h : c * ι X a = 0) : c = 0 := by
  obtain ⟨u, v, huv⟩ := exists_opMatrix_ne_zero ha
  have h1 : c * ι X (opMatrix a u v • 1) = 0 := by
    rw [← sum_matrixUnit_mul_mul a u v, map_sum, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, (hc _).eq, mul_assoc _ c, h, mul_zero,
      zero_mul]
  rw [map_smul, map_one, mul_smul_comm, mul_one] at h1
  exact (smul_eq_zero.1 h1).resolve_left huv

/-- The finite volumes inside a set of sites are dense in its algebra. -/
theorem exists_norm_sub_apply_lt (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V} {x : A}
    (hx : x ∈ hι.regionAlgebra Γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : Finset V) (a : VolumeOp d X), (X : Set V) ⊆ Γ ∧ ‖x - ι X a‖ < ε := by
  let L : {X : Finset V // (X : Set V) ⊆ Γ} → StarSubalgebra ℂ A := fun X => localRange ι X.1
  have : Nonempty {X : Finset V // (X : Set V) ⊆ Γ} := ⟨⟨∅, by simp⟩⟩
  have hdir : Directed (· ≤ ·) L := fun X Y =>
    ⟨⟨X.1 ∪ Y.1, by rw [Finset.coe_union]; exact Set.union_subset X.2 Y.2⟩,
      hι.monotone_localRange Finset.subset_union_left,
      hι.monotone_localRange Finset.subset_union_right⟩
  have hle : hι.regionAlgebra Γ ≤ (⨆ X, L X).topologicalClosure :=
    hι.regionAlgebra_le (StarSubalgebra.isClosed_topologicalClosure _) fun X hX a =>
      StarSubalgebra.le_topologicalClosure _ (le_iSup L ⟨X, hX⟩ ⟨a, rfl⟩)
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hle hx) ε hε
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 ((StarSubalgebra.coe_iSup_of_directed hdir).subset hy)
  exact ⟨X.1, a, X.2, by simpa [dist_eq_norm] using hxy⟩

/-- A nontrivial representation of the algebra of a set of sites is injective. -/
theorem injective_of_nontrivial {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [Nontrivial K] (hι : IsQuasiLocalAlgebra d ι) {Γ : Set V}
    (ρ : hι.regionAlgebra Γ →⋆ₐ[ℂ] (K →L[ℂ] K)) : Function.Injective ρ := by
  let _ : CStarAlgebra (hι.regionAlgebra Γ) :=
    StarSubalgebra.cstarAlgebra _ (h_closed := hι.isClosed_regionAlgebra Γ)
  have hiso : ∀ x, ‖ρ x‖ = ‖x‖ := by
    intro x
    refine le_antisymm (NonUnitalStarAlgHom.norm_apply_le ρ x)
      (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨X, a, hX, hxa⟩ := hι.exists_norm_sub_apply_lt x.2 (half_pos hε)
    let j : VolumeOp d X →⋆ₐ[ℂ] hι.regionAlgebra Γ :=
      (ι X).codRestrict (hι.regionAlgebra Γ) fun b => hι.apply_mem_regionAlgebra hX b
    have hinj : Function.Injective (ρ.comp j) := by
      refine (injective_iff_map_eq_zero _).2 fun b hb => by_contra fun hne => ?_
      obtain ⟨u, v, huv⟩ := exists_opMatrix_ne_zero hne
      have h1 : ρ.comp j (opMatrix b u v • 1) = 0 := by
        simp [← sum_matrixUnit_mul_mul b u v, show ρ (j b) = 0 from hb]
      rw [map_smul, map_one] at h1
      exact one_ne_zero ((smul_eq_zero.1 h1).resolve_left huv)
    have h1 : ‖ρ (j a)‖ = ‖j a‖ :=
      (NonUnitalStarAlgHom.norm_map (ρ.comp j) hinj a).trans
        (hι.norm_apply X a).symm
    have h2 : ‖x - j a‖ < ε / 2 := hxa
    have h3 : ‖ρ x - ρ (j a)‖ ≤ ‖x - j a‖ := by
      rw [← map_sub]
      exact NonUnitalStarAlgHom.norm_apply_le ρ _
    calc ‖x‖ ≤ ‖j a‖ + ‖x - j a‖ := norm_le_norm_add_norm_sub' x (j a)
      _ ≤ ‖ρ x‖ + ‖ρ x - ρ (j a)‖ + ‖x - j a‖ := by
        rw [← h1]
        gcongr
        exact norm_le_norm_add_norm_sub _ _
      _ ≤ ‖ρ x‖ + ε := by linarith
  exact (injective_iff_map_eq_zero ρ).2 fun x hx => norm_eq_zero.1 (by rw [← hiso, hx, norm_zero])

end IsQuasiLocalAlgebra

end Quantum.Lattice
