/-
Coordinates of the weights of a Cartan datum in a standard orthonormal basis.
-/
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.RootNorm
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Standard coordinates

The simple roots of the symplectic and of the orthogonal Lie algebras are vectors of the lattice
`ℤ ^ n` with its standard basis `ε_l` and the dot product, and the vectors of the lattice are
weights.

* `QuantumGroup.CartanDatum.StandardCoordinates`: the data of the simple roots as vectors and of
  the weights of all vectors.
* `StandardCoordinates.simpleReflection_weight`: the simple reflections act on the vectors by
  isometries.
* `StandardCoordinates.corootPairing_weight_mul`: the pairing with the coroot of any root in terms
  of the dot product.
* `StandardCoordinates.corootPairing_weight_le_one`: a unit vector has pairings at most `1` with the
  coroots, unless it is the root itself.
-/

open Matrix

/-- The unit vectors of the lattice `ℤ ^ n` are the `±ε_l`. -/
theorem dotProduct_self_eq_one_iff {n : ℕ} {v : Fin n → ℤ} :
    v ⬝ᵥ v = 1 ↔ ∃ (l : Fin n) (u : ℤˣ), v = Pi.single l (u : ℤ) := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ : ∃ l, v l ≠ 0 := by
      by_contra h0
      push Not at h0
      simp [dotProduct, h0] at h
    have hle : v l * v l + ∑ m ∈ Finset.univ.erase l, v m * v m = 1 := by
      rw [← h, dotProduct,
        Finset.add_sum_erase Finset.univ (fun m => v m * v m) (Finset.mem_univ l)]
    have h1 : 1 ≤ v l * v l := Int.add_one_le_iff.2 (mul_self_pos.2 hl)
    have h2 : 0 ≤ ∑ m ∈ Finset.univ.erase l, v m * v m :=
      Finset.sum_nonneg fun m _ => mul_self_nonneg _
    have h3 : IsUnit (v l) := IsUnit.of_mul_eq_one (v l) (by omega)
    refine ⟨l, h3.unit, funext fun m => ?_⟩
    by_cases hm : m = l
    · subst hm
      rw [Pi.single_eq_same, h3.unit_spec]
    · rw [Pi.single_eq_of_ne hm]
      exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun m _ => mul_self_nonneg _).1
        (by omega : ∑ m ∈ Finset.univ.erase l, v m * v m = 0) m
        (Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩))
  · rintro ⟨l, u, rfl⟩
    rw [single_dotProduct, Pi.single_eq_same, Int.units_coe_mul_self]

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C : CartanDatum I} {n : ℕ}

/-- Standard coordinates for a Cartan datum: vectors `root i` of the lattice `ℤ ^ n` that stand for
the simple roots, and an additive map that attaches a weight to every vector of the lattice, with
the pairings `⟨v, α_i^∨⟩ = 2 (α_i, v) / (α_i, α_i)` for the dot product of the lattice. -/
structure StandardCoordinates (C : CartanDatum I) (n : ℕ) where
  /-- The simple roots as vectors. -/
  root (i : I) : Fin n → ℤ
  /-- The weight of a vector, in the basis of fundamental weights. -/
  weight : (Fin n → ℤ) →+ (I → ℤ)
  /-- The weight of the vector of a simple root is the simple root. -/
  weight_root (i : I) : weight (root i) = C.simpleRoot i
  /-- The pairing of the weight of a vector with a simple coroot. -/
  weight_apply_mul (v : Fin n → ℤ) (i : I) :
    weight v i * (root i ⬝ᵥ root i) = 2 * (root i ⬝ᵥ v)

namespace StandardCoordinates

variable (K : C.StandardCoordinates n)

/-- The vector of a simple root has positive square length. -/
theorem root_dotProduct_pos (i : I) : 0 < K.root i ⬝ᵥ K.root i := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 => ?_
  have h1 : K.root i = 0 := dotProduct_self_eq_zero.1 h0.symm
  have h2 := congrFun (K.weight_root i) i
  rw [h1, map_zero, simpleRoot, C.cartan_diag, Pi.zero_apply] at h2
  exact absurd h2 (by decide)

/-- A simple reflection on the weights of the vectors. -/
theorem simpleReflection_weight (i : I) (v : Fin n → ℤ) :
    C.simpleReflection i (K.weight v) = K.weight (v - K.weight v i • K.root i) := by
  rw [map_sub, map_zsmul, K.weight_root, simpleReflection]

/-- The simple reflections preserve the dot product. -/
theorem dotProduct_sub_smul_root (i : I) (v : Fin n → ℤ) :
    (v - K.weight v i • K.root i) ⬝ᵥ (v - K.weight v i • K.root i) = v ⬝ᵥ v := by
  have h := K.weight_apply_mul v i
  simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_comm v (K.root i)]
  linear_combination K.weight v i * h

/-- The weight of a vector is dominant when the dot products with the simple roots are
nonnegative. -/
theorem isDominant_weight_iff {v : Fin n → ℤ} :
    C.IsDominant (K.weight v) ↔ ∀ i, 0 ≤ K.root i ⬝ᵥ v := by
  refine forall_congr' fun i => ?_
  have h1 := K.weight_apply_mul v i
  have h2 := K.root_dotProduct_pos i
  constructor
  · intro h
    have := mul_nonneg h h2.le
    omega
  · intro h
    exact nonneg_of_mul_nonneg_left (h1 ▸ by omega) h2

/-- A unit vector pairs to at least `-1` with the simple coroots, unless it is the negative of a
simple root. -/
theorem neg_one_le_weight {v : Fin n → ℤ} (hv : v ⬝ᵥ v = 1) (i : I) :
    -1 ≤ K.weight v i ∨ v = -K.root i := by
  by_contra! h
  have h1 := K.weight_apply_mul v i
  have h2 := K.root_dotProduct_pos i
  have h3 : (v + K.root i) ⬝ᵥ (v + K.root i) =
      1 + (K.weight v i + 1) * (K.root i ⬝ᵥ K.root i) := by
    simp only [add_dotProduct, dotProduct_add, dotProduct_comm v (K.root i), hv]
    linear_combination -h1
  have h4 : 0 < (v + K.root i) ⬝ᵥ (v + K.root i) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 =>
      h.2 (eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 h0.symm))
  nlinarith [h.1]

variable [Fintype I]

/-- The vector of an element of the root lattice. -/
def vector (β : I → ℤ) : Fin n → ℤ :=
  ∑ i, β i • K.root i

/-- The weight of the vector of an element of the root lattice. -/
theorem weight_vector (β : I → ℤ) : K.weight (K.vector β) = C.toWeight β := by
  rw [vector, map_sum, toWeight]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, K.weight_root]

/-- The symmetrizers of an indecomposable datum are proportional to the square lengths of the
vectors of the simple roots. -/
theorem d_mul_root_dotProduct (hI : C.IsIndecomposable) (i j : I) :
    (C.d i : ℤ) * (K.root j ⬝ᵥ K.root j) = C.d j * (K.root i ⬝ᵥ K.root i) := by
  have hD : ∀ i, ((K.root i ⬝ᵥ K.root i).toNat : ℤ) = K.root i ⬝ᵥ K.root i := fun i =>
    Int.toNat_of_nonneg (K.root_dotProduct_pos i).le
  have hc : ∀ i j, (K.root i ⬝ᵥ K.root i) * C.cartan i j = 2 * (K.root i ⬝ᵥ K.root j) :=
    fun i j => by
      rw [← K.weight_apply_mul (K.root j) i, K.weight_root, mul_comm]
      rfl
  have h : (C.d i : ℤ) * (K.root j ⬝ᵥ K.root j).toNat = C.d j * (K.root i ⬝ᵥ K.root i).toNat := by
    exact_mod_cast hI.d_mul_eq (fun i => (K.root i ⬝ᵥ K.root i).toNat) (fun i j => by
      rw [hD, hD, hc, hc, dotProduct_comm]) i j
  rwa [hD, hD] at h

/-- The invariant form in standard coordinates. -/
theorem root_dotProduct_mul_form (hI : C.IsIndecomposable) (β : I → ℤ) (v : Fin n → ℤ) (j : I) :
    (K.root j ⬝ᵥ K.root j) * C.form β (K.weight v) = 2 * C.d j * (K.vector β ⬝ᵥ v) := by
  rw [form, vector, sum_dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_dotProduct, smul_eq_mul]
  have h1 := K.d_mul_root_dotProduct hI i j
  have h2 := K.weight_apply_mul v i
  linear_combination β i * K.weight v i * h1 + β i * C.d j * h2

/-- The square lengths of the vectors of elements of the root lattice are in the order of the square
lengths of the elements. -/
theorem vector_dotProduct_le_iff (hI : C.IsIndecomposable) {β γ : I → ℤ} :
    K.vector β ⬝ᵥ K.vector β ≤ K.vector γ ⬝ᵥ K.vector γ ↔ C.rootNorm β ≤ C.rootNorm γ := by
  obtain ⟨j⟩ := hI.1
  have h1 := K.root_dotProduct_mul_form hI β (K.vector β) j
  have h2 := K.root_dotProduct_mul_form hI γ (K.vector γ) j
  rw [K.weight_vector] at h1 h2
  have hd : (0 : ℤ) < 2 * C.d j := by
    have := C.d_pos j
    positivity
  rw [← mul_le_mul_iff_right₀ hd, ← h1, ← h2, mul_le_mul_iff_right₀ (K.root_dotProduct_pos j)]
  rfl

/-- The vector of a root has the square length of the vector of a simple root. -/
theorem exists_vector_dotProduct_eq (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots) :
    ∃ i, K.vector β ⬝ᵥ K.vector β = K.root i ⬝ᵥ K.root i := by
  obtain ⟨i, hi⟩ := C.exists_rootNorm_eq_of_mem_roots hβ
  refine ⟨i, ?_⟩
  have h1 := K.root_dotProduct_mul_form hI β (K.vector β) i
  rw [K.weight_vector, show C.form β (C.toWeight β) = C.rootNorm β from rfl, hi] at h1
  have hd : (2 * C.d i : ℤ) ≠ 0 := by
    have := C.d_pos i
    positivity
  exact mul_left_cancel₀ hd (by linear_combination -h1)

/-- The pairing of the weight of a vector `v` with the coroot of a root `β`. -/
theorem corootPairing_weight_mul (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots)
    (v : Fin n → ℤ) :
    C.corootPairing β (K.weight v) * (K.vector β ⬝ᵥ K.vector β) = 2 * (K.vector β ⬝ᵥ v) := by
  obtain ⟨j⟩ := hI.1
  have h1 := C.corootPairing_mul_rootNorm hβ (K.weight v)
  have h2 := K.root_dotProduct_mul_form hI β v j
  have h3 := K.root_dotProduct_mul_form hI β (K.vector β) j
  rw [K.weight_vector, show C.form β (C.toWeight β) = C.rootNorm β from rfl] at h3
  have hd : (2 * C.d j : ℤ) ≠ 0 := by
    have := C.d_pos j
    positivity
  refine mul_left_cancel₀ hd ?_
  linear_combination (K.root j ⬝ᵥ K.root j) * h1 + 2 * h2 - C.corootPairing β (K.weight v) * h3

/-- The vector of a root has positive square length. -/
theorem vector_dotProduct_pos (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots) :
    0 < K.vector β ⬝ᵥ K.vector β := by
  obtain ⟨j⟩ := hI.1
  have h3 := K.root_dotProduct_mul_form hI β (K.vector β) j
  rw [K.weight_vector, show C.form β (C.toWeight β) = C.rootNorm β from rfl] at h3
  have h4 := mul_pos (K.root_dotProduct_pos j) (C.rootNorm_pos_of_mem_roots hβ)
  rw [h3] at h4
  have := C.d_pos j
  exact pos_of_mul_pos_right h4 (by positivity)

/-- A unit vector pairs to at most `1` with the coroots, unless it is the root itself. -/
theorem corootPairing_weight_le_one (hI : C.IsIndecomposable) {β : I → ℤ} (hβ : β ∈ C.roots)
    {v : Fin n → ℤ} (hv : v ⬝ᵥ v = 1) :
    C.corootPairing β (K.weight v) ≤ 1 ∨ v = K.vector β := by
  by_contra! h
  have h1 := K.corootPairing_weight_mul hI hβ v
  have h2 := K.vector_dotProduct_pos hI hβ
  have h3 : (v - K.vector β) ⬝ᵥ (v - K.vector β) =
      1 + (1 - C.corootPairing β (K.weight v)) * (K.vector β ⬝ᵥ K.vector β) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm v (K.vector β), hv]
    linear_combination h1
  have h4 : 0 < (v - K.vector β) ⬝ᵥ (v - K.vector β) :=
    lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 =>
      h.2 (sub_eq_zero.1 (dotProduct_self_eq_zero.1 h0.symm))
  nlinarith [h.1]

end StandardCoordinates

end QuantumGroup.CartanDatum
