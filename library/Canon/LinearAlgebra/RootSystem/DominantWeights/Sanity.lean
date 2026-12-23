import Canon.LinearAlgebra.RootSystem.DominantWeights
import Canon.Lemmas.RootSystem.SlTwoDatum
import Canon.RepresentationTheory.Categorification.TwoKacMoody.RootDatum
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Tests for dominant weights
-/

namespace LinearMap.DominantWeightsSanity

open RootDatumSl2

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- The zero weight is dominant. -/
theorem zero_mem (pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ) (simpleCoroot : I → Y) :
    (0 : X) ∈ dominantWeights pairing simpleCoroot := fun i => by simp

/-- A sum of dominant weights is dominant. -/
theorem add_mem (pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ) (simpleCoroot : I → Y) {μ ν : X}
    (hμ : μ ∈ dominantWeights pairing simpleCoroot)
    (hν : ν ∈ dominantWeights pairing simpleCoroot) :
    μ + ν ∈ dominantWeights pairing simpleCoroot := fun i => by
  rw [map_add]
  exact add_nonneg (hμ i) (hν i)

/-- A dominant weight pairs to a non-negative integer with every sum of simple coroots, so with
every positive coroot. -/
theorem pairing_nonneg_of_mem_closure (pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ) (simpleCoroot : I → Y)
    {μ : X} (hμ : μ ∈ dominantWeights pairing simpleCoroot) {y : Y}
    (hy : y ∈ AddSubmonoid.closure (Set.range simpleCoroot)) : 0 ≤ pairing y μ := by
  induction hy using AddSubmonoid.closure_induction with
  | mem z hz =>
    obtain ⟨i, rfl⟩ := hz
    exact hμ i
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact add_nonneg ha hb

/-- A weight and its negative are both dominant only if the weight pairs to zero with every simple
coroot. -/
theorem pairing_eq_zero_of_neg_mem (pairing : Y →ₗ[ℤ] X →ₗ[ℤ] ℤ) (simpleCoroot : I → Y) {μ : X}
    (hμ : μ ∈ dominantWeights pairing simpleCoroot)
    (hμ' : -μ ∈ dominantWeights pairing simpleCoroot) (i : I) :
    pairing (simpleCoroot i) μ = 0 := by
  have h := hμ' i
  rw [map_neg] at h
  exact le_antisymm (by linarith) (hμ i)

/-- For a root pairing of Mathlib with a base, over `ℤ`, the dominant weights are the weights on
which every simple coroot is non-negative. -/
theorem rootPairing_mem_iff {ι : Type*} (P : RootPairing ι ℤ X Y) (b : P.Base) (μ : X) :
    μ ∈ dominantWeights P.toLinearMap.flip (fun i : b.support => P.coroot i) ↔
      ∀ i ∈ b.support, 0 ≤ P.coroot' i μ :=
  ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩

/-- The dominant weights of `SL₂`, with weight lattice `ℤ` and simple coroot `1`, are the
non-negative integers. -/
theorem sl2_eq :
    dominantWeights sl2.toLinearMap.flip (fun i : sl2Base.support => sl2.coroot i) =
      {n : ℤ | 0 ≤ n} := by
  ext n
  rw [rootPairing_mem_iff]
  simp [sl2Base, sl2]

/-- The simple root `2` of `SL₂` is dominant and its negative is not. -/
theorem sl2_root :
    sl2.root 1 ∈ dominantWeights sl2.toLinearMap.flip (fun i : sl2Base.support => sl2.coroot i) ∧
      sl2.root (-1) ∉
        dominantWeights sl2.toLinearMap.flip (fun i : sl2Base.support => sl2.coroot i) := by
  rw [sl2_eq]
  simp [sl2]

/-- The pairing of `ℤ²` with itself by the dot product. -/
def dot : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ

/-- The dominant weights of `SL₃`, written in the basis of fundamental weights with the simple
coroots as dual basis, are the pairs of non-negative integers. -/
theorem sl3_mem_iff (μ : Fin 2 → ℤ) :
    μ ∈ dominantWeights dot (fun i : Fin 2 => Pi.single i 1) ↔ 0 ≤ μ 0 ∧ 0 ≤ μ 1 := by
  simp [dominantWeights, dot, dotProductBilin, Fin.forall_fin_two]

/-- For `SL₃` the sum `ρ` of the fundamental weights, which is the highest root, is dominant,
and the simple roots `(2, -1)` and `(-1, 2)` are not, although each pairs positively with one
simple coroot. -/
theorem sl3_values :
    ![1, 1] ∈ dominantWeights dot (fun i : Fin 2 => Pi.single i 1) ∧
      ![2, -1] ∉ dominantWeights dot (fun i : Fin 2 => Pi.single i 1) ∧
      ![-1, 2] ∉ dominantWeights dot (fun i : Fin 2 => Pi.single i 1) := by
  simp [sl3_mem_iff]

/-- The dominant weights of `GL₂`, with weight lattice `ℤ²` and simple coroot `(1, -1)`, are the
weakly decreasing pairs; so `(1, 1)` and its negative are both dominant. -/
theorem gl2_mem_iff (μ : Fin 2 → ℤ) :
    μ ∈ dominantWeights dot (fun _ : Unit => ![1, -1]) ↔ μ 1 ≤ μ 0 := by
  simp [dominantWeights, dot, dotProductBilin, dotProduct, Fin.sum_univ_two]

/-- The dominant weights of a root datum, in the form with a Cartan matrix, are these. -/
theorem matrix_rootDatum_eq {C : Matrix I I ℤ} (D : C.RootDatum X Y) :
    D.dominantWeights = dominantWeights D.pairing D.simpleCoroot :=
  rfl

end LinearMap.DominantWeightsSanity
