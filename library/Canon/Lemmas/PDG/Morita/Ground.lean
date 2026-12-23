import Canon.Lemmas.PDG.Derived.ModCategory

/-!
# p-DG algebras that are their ground ring

When `algebraMap k B` is bijective the differential of `B` is zero (`PDG.Ground.d_eq_zero`), `B`
lies in degree zero (`PDG.Ground.smul_mem`), maps linear over `k` are linear over `B`
(`PDG.Ground.toLinear`) and homotopies over `k` are homotopies over `B`
(`PDG.Ground.isNullHomotopic`).
-/

noncomputable section

namespace PDG.Ground

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {B : Alg k p δ}
  (hB : Function.Bijective (algebraMap k B.carrier))

/-- The inverse of the algebra map. -/
def inverse : B.carrier ≃+* k :=
  (RingEquiv.ofBijective (algebraMap k B.carrier) hB).symm

/-- The inverse of the algebra map, on scalars. -/
@[simp]
theorem inverse_algebraMap (c : k) : inverse hB (algebraMap k B.carrier c) = c :=
  (RingEquiv.ofBijective (algebraMap k B.carrier) hB).symm_apply_apply c

include hB in
/-- The differential is zero. -/
theorem d_eq_zero (b : B.carrier) : B.d b = 0 := by
  obtain ⟨c, rfl⟩ := hB.2 b
  have h1 : B.d 1 = 0 := by
    have h := B.isPDGAlgebra.leibniz 1 1
    rw [one_mul, one_mul, mul_one] at h
    simpa using h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]

include hB in
/-- A non-zero element is homogeneous only in degree zero. -/
theorem eq_zero_of_mem {i : ℤ} (hi : i ≠ 0) {b : B.carrier} (hb : b ∈ B.grading i) :
    b = 0 := by
  obtain ⟨c, rfl⟩ := hB.2 b
  have h0 : algebraMap k B.carrier c ∈ B.grading 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c B.isPDGAlgebra.graded.one_mem
  exact Submodule.disjoint_def.1
    (B.isPDGAlgebra.isInternal.submodule_iSupIndep.pairwiseDisjoint hi) _ hb h0

include hB in
/-- The action keeps the pieces of a family of subspaces. -/
theorem smul_mem {M : Type*} [AddCommGroup M] [Module k M] [Module B.carrier M]
    [IsScalarTower k B.carrier M] (𝒱 : ℤ → Submodule k M) {i j : ℤ} {b : B.carrier} {m : M}
    (hb : b ∈ B.grading i) (hm : m ∈ 𝒱 j) : b • m ∈ 𝒱 (i + j) := by
  rcases eq_or_ne i 0 with rfl | hi
  · obtain ⟨c, rfl⟩ := hB.2 b
    rw [zero_add, algebraMap_smul]
    exact Submodule.smul_mem _ c hm
  · rw [eq_zero_of_mem hB hi hb, zero_smul]
    exact zero_mem _

/-- A map linear over the ground ring is linear over `B`. -/
def toLinear {M N : Type*} [AddCommGroup M] [Module k M] [Module B.carrier M]
    [IsScalarTower k B.carrier M] [AddCommGroup N] [Module k N] [Module B.carrier N]
    [IsScalarTower k B.carrier N] (f : M →ₗ[k] N) : M →ₗ[B.carrier] N where
  toFun := f
  map_add' := f.map_add
  map_smul' b m := by
    obtain ⟨c, rfl⟩ := hB.2 b
    rw [algebraMap_smul, map_smul, RingHom.id_apply, algebraMap_smul]

/-- The values of the map. -/
@[simp]
theorem toLinear_apply {M N : Type*} [AddCommGroup M] [Module k M] [Module B.carrier M]
    [IsScalarTower k B.carrier M] [AddCommGroup N] [Module k N] [Module B.carrier N]
    [IsScalarTower k B.carrier N] (f : M →ₗ[k] N) (m : M) : toLinear hB f m = f m := rfl

include hB in
/-- A homotopy over the ground ring is one over `B`. -/
theorem isNullHomotopic {M N : Mod B} {f : M.carrier → N.carrier}
    (hf : IsNullHomotopic k (M := M) (N := N) f) :
    IsNullHomotopic B.carrier (M := M) (N := N) f := by
  obtain ⟨h, hh, hf⟩ := hf
  exact ⟨toLinear hB h, hh, hf⟩

end PDG.Ground
