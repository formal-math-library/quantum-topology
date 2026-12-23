import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.Bundle
import Canon.Published3.Manifold3.TorusBundleGroup

/-!
# The listed presentation of the group of a torus bundle

The classification of torus bundles of Sol type works with a presentation of the group of the bundle
whose relators are lists of letters. There the columns of the monodromy matrix give the images of
the generators of the fibre; in the official presentation the rows do.

## Main results

* `Published3.Links.TorusBundleWords.bundlePresentation_iff`: the listed relators for a matrix are
  the official ones for the transposed matrix.
* `Published3.Links.TorusBundleWords.exists_mulEquiv_transpose`: the listed presentation for a
  matrix gives the official group for the transposed matrix, with the same generators.
* `Published3.Links.TorusBundleWords.exists_mulEquiv`: for a matrix of determinant `1` it also gives
  the official group for the matrix itself.
-/

open LowDimensionalTopology LowDimensionalTopology.Sol NormalSurfaces.Conjugacy
open scoped Matrix

namespace Published3.Links.TorusBundleWords

variable {H : Type*} [Group H] {A : Matrix (Fin 2) (Fin 2) ℤ}

/-- The official relators, written in the notation of the listed presentation. -/
theorem bundleRelations_iff {f : Fin 3 → H} :
    (∀ r ∈ torusBundleRelators A, FreeGroup.lift f r = 1) ↔
      BundleRelations Aᵀ (f 1) (f 2) (f 0) := by
  simp only [torusBundleRelators, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, map_mul, map_inv, map_zpow, FreeGroup.lift_apply_of, mul_inv_eq_one]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- **The two lists of relators.** Values of the generators `x`, `y` and `t` in a group satisfy the
listed relators for a matrix exactly when they satisfy, as values of `a`, `b` and `t`, the official
relators for the transposed matrix. -/
theorem bundlePresentation_iff {a : Quad} {f : ℕ → H} :
    (∀ r ∈ (bundlePresentation a).2, eval f r = 1) ↔
      ∀ r ∈ torusBundleRelators (matrixOf a)ᵀ, FreeGroup.lift ![f 2, f 0, f 1] r = 1 :=
  (bundle_relators_iff f).trans
    (bundleRelations_iff (A := (matrixOf a)ᵀ) (f := ![f 2, f 0, f 1])).symm

/-- The generators of the official group satisfy the relations. -/
theorem bundleRelations_of : BundleRelations Aᵀ (PresentedGroup.of 1 : TorusBundleGroup A)
    (PresentedGroup.of 2) (PresentedGroup.of 0) := by
  have h : FreeGroup.lift PresentedGroup.of = PresentedGroup.mk (torusBundleRelators A) := by
    ext i
    exact FreeGroup.lift_apply_of
  exact bundleRelations_iff.1 fun r hr => h ▸ PresentedGroup.one_of_mem hr

/-- **The two presentations of the group of a torus bundle.** The listed presentation for a matrix
gives the official group for the transposed matrix: the generators `x`, `y` and `t` are `a`, `b` and
`t`. -/
theorem exists_mulEquiv_transpose (a : Quad) :
    ∃ e : listedGroup (bundlePresentation a) ≃* TorusBundleGroup (matrixOf a)ᵀ,
      e (gen _ 0) = PresentedGroup.of 1 ∧ e (gen _ 1) = PresentedGroup.of 2 ∧
        e (gen _ 2) = PresentedGroup.of 0 := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_bundleHom (bundleRelations_of (A := (matrixOf a)ᵀ))
  let f : Fin 3 → listedGroup (bundlePresentation a) := ![gen _ 2, gen _ 0, gen _ 1]
  have hf : ∀ r ∈ torusBundleRelators (matrixOf a)ᵀ, FreeGroup.lift f r = 1 :=
    bundleRelations_iff.2 bundleRelations_gen
  refine ⟨φ.toMulEquiv (PresentedGroup.toGroup hf) (hom_ext_gen fun k hk => ?_)
    (PresentedGroup.ext fun k => ?_), h0, h1, h2⟩
  · change k < 3 at hk
    interval_cases k
    · exact (congrArg _ h0).trans (PresentedGroup.toGroup.of hf)
    · exact (congrArg _ h1).trans (PresentedGroup.toGroup.of hf)
    · exact (congrArg _ h2).trans (PresentedGroup.toGroup.of hf)
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of hf]
    fin_cases k
    exacts [h2, h0, h1]

/-- For a matrix of determinant `1`, relations by its rows give relations by its columns for the
inverse of `t`. -/
theorem bundleRelations_rotate {x y t : H} (h : BundleRelations Aᵀ x y t) (hA : A.det = 1) :
    BundleRelations A y x⁻¹ t⁻¹ := by
  have hpow (p q k : ℤ) : (x ^ p * y ^ q) ^ k = x ^ (p * k) * y ^ (q * k) := by
    rw [(h.comm.zpow_zpow p q).mul_zpow, ← zpow_mul, ← zpow_mul]
  have key (m n : ℤ) : t * (y ^ m * x⁻¹ ^ n) * t⁻¹ =
      x ^ (A 1 0 * m - A 0 0 * n) * y ^ (A 1 1 * m - A 0 1 * n) := by
    have hx : t * x⁻¹ ^ n * t⁻¹ = x ^ (A 0 0 * -n) * y ^ (A 0 1 * -n) := by
      rw [← hpow, ← Matrix.transpose_apply A, ← Matrix.transpose_apply A, ← h.conj_x, conj_zpow,
        inv_zpow']
    have hy : t * y ^ m * t⁻¹ = x ^ (A 1 0 * m) * y ^ (A 1 1 * m) := by
      rw [← hpow, ← Matrix.transpose_apply A, ← Matrix.transpose_apply A, ← h.conj_y, conj_zpow]
    rw [← conj_mul, hx, hy, (h.comm.symm.zpow_zpow _ _).mul_mul_mul_comm, ← zpow_add, ← zpow_add]
    congr 2 <;> ring
  have hinv {v w : H} (e : t * w * t⁻¹ = v) : t⁻¹ * v * t⁻¹⁻¹ = w := by
    rw [← e]
    group
  rw [Matrix.det_fin_two] at hA
  refine ⟨h.comm.symm.inv_right, hinv ((key _ _).trans ?_), hinv ((key _ _).trans ?_)⟩
  · rw [show A 1 0 * A 0 0 - A 0 0 * A 1 0 = 0 by ring,
      show A 1 1 * A 0 0 - A 0 1 * A 1 0 = 1 by linarith, zpow_zero, zpow_one, one_mul]
  · rw [show A 1 0 * A 0 1 - A 0 0 * A 1 1 = -1 by linarith,
      show A 1 1 * A 0 1 - A 0 1 * A 1 1 = 0 by ring, zpow_zero, zpow_neg_one, mul_one]

/-- The inverses of the generators of the fibre satisfy the same relations. -/
theorem bundleRelations_inv {x y t : H} (h : BundleRelations A x y t) :
    BundleRelations A x⁻¹ y⁻¹ t :=
  ⟨h.comm.inv_inv,
    by rw [← conj_inv, h.conj_x, (h.comm.zpow_zpow _ _).mul_inv, inv_zpow, inv_zpow],
    by rw [← conj_inv, h.conj_y, (h.comm.zpow_zpow _ _).mul_inv, inv_zpow, inv_zpow]⟩

/-- **Monodromy of determinant `1`.** The listed presentation for a matrix of determinant `1` gives
the official group for the same matrix: the generators `x`, `y` and `t` are `b`, `a⁻¹` and `t⁻¹`. -/
theorem exists_mulEquiv {a : Quad} (ha : (matrixOf a).det = 1) :
    ∃ e : listedGroup (bundlePresentation a) ≃* TorusBundleGroup (matrixOf a),
      e (gen _ 0) = PresentedGroup.of 2 ∧ e (gen _ 1) = (PresentedGroup.of 1)⁻¹ ∧
        e (gen _ 2) = (PresentedGroup.of 0)⁻¹ := by
  obtain ⟨φ, h0, h1, h2⟩ := exists_bundleHom (bundleRelations_rotate bundleRelations_of ha)
  let f : Fin 3 → listedGroup (bundlePresentation a) := ![(gen _ 2)⁻¹, (gen _ 1)⁻¹, gen _ 0]
  have hf : ∀ r ∈ torusBundleRelators (matrixOf a), FreeGroup.lift f r = 1 := by
    have h := bundleRelations_inv (bundleRelations_rotate (A := (matrixOf a)ᵀ)
      (bundleRelations_gen (a := a)) (by rwa [Matrix.det_transpose]))
    rw [inv_inv] at h
    exact bundleRelations_iff.2 h
  refine ⟨φ.toMulEquiv (PresentedGroup.toGroup hf) (hom_ext_gen fun k hk => ?_)
    (PresentedGroup.ext fun k => ?_), h0, h1, h2⟩
  · change k < 3 at hk
    interval_cases k
    · exact (congrArg _ h0).trans (PresentedGroup.toGroup.of hf)
    · rw [MonoidHom.comp_apply, h1, map_inv, PresentedGroup.toGroup.of hf]
      exact inv_inv _
    · rw [MonoidHom.comp_apply, h2, map_inv, PresentedGroup.toGroup.of hf]
      exact inv_inv _
  · rw [MonoidHom.comp_apply, PresentedGroup.toGroup.of hf]
    fin_cases k
    · exact (map_inv _ _).trans (h2 ▸ inv_inv _)
    · exact (map_inv _ _).trans (h1 ▸ inv_inv _)
    · exact h0

end Published3.Links.TorusBundleWords
