import Canon.Lemmas.TensorCat.CStar.Decomposition
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# C*-categories: diagonal form and square roots of self-adjoint endomorphisms

In a semisimple locally finite `ℂ`-linear category with a dagger that satisfies the two
positivity laws (`TensorCat.IsCStarCat`), a self-adjoint endomorphism `k` of an object `Y` is
diagonal in a suitable isometric decomposition of `Y`: every summand `v a` is an eigenvector,
`v a ≫ k = μ a • v a` with `μ a` real. When `k` is positive on the morphisms out of simple
objects, the `μ a` are non-negative and `k` has a self-adjoint square root, which is an
isomorphism when `k` is.

## Main results

* `TensorCat.exists_orthonormal_eigen_hom`: the morphisms from a simple object `S` to `Y` have an
  orthonormal basis of eigenvectors of a self-adjoint endomorphism of `Y`.
* `TensorCat.exists_isometricDecomposition_eigen`: the diagonal form.
* `TensorCat.exists_dagger_eq_self_and_comp_self_eq`: the self-adjoint square root.
* `TensorCat.exists_isIso_eq_comp_dagger_of_forall_simple`: when `k` is an isomorphism,
  `k = g ≫ g†` with `g` an isomorphism.
-/

universe v u

open CategoryTheory
open scoped ComplexOrder

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D] [IsCStarCat D]

omit [IsSemisimple D] in
/-- The morphisms from a simple object `S` to `Y` have an orthonormal basis of eigenvectors of a
self-adjoint endomorphism `k` of `Y`, with real eigenvalues. -/
theorem exists_orthonormal_eigen_hom (S : D) [Simple S] {Y : D} (k : Y ⟶ Y)
    (hk : dagger k = k) :
    ∃ (v : Fin (Module.finrank ℂ (S ⟶ Y)) → (S ⟶ Y)) (μ : Fin (Module.finrank ℂ (S ⟶ Y)) → ℝ),
      (∀ a b, v a ≫ dagger (v b) = if a = b then 𝟙 S else 0) ∧
      (∀ u : S ⟶ Y, ∑ a, (u ≫ dagger (v a)) ≫ v a = u) ∧
      ∀ a, v a ≫ k = (μ a : ℂ) • v a := by
  let core : InnerProductSpace.Core ℂ (S ⟶ Y) := homInnerCore S Y
  let _ : NormedAddCommGroup (S ⟶ Y) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℂ (S ⟶ Y) _ _ _ core
  let _ : InnerProductSpace ℂ (S ⟶ Y) := InnerProductSpace.ofCore _
  have : Module.Finite ℂ (S ⟶ Y) := IsLocallyFinite.finite_hom (k := ℂ) S Y
  have hinner : ∀ u w : S ⟶ Y, inner ℂ u w = daggerInner w u := fun _ _ => rfl
  have hT : (Linear.rightComp ℂ S k).IsSymmetric := by
    intro x y
    rw [hinner, hinner, Linear.rightComp_apply, Linear.rightComp_apply, daggerInner_comp_left,
      hk]
  let b : OrthonormalBasis (Fin (Module.finrank ℂ (S ⟶ Y))) ℂ (S ⟶ Y) :=
    hT.eigenvectorBasis rfl
  refine ⟨fun a => b a, hT.eigenvalues rfl, fun a a' => ?_, fun u => ?_, fun a => ?_⟩
  · rw [comp_dagger_eq_daggerInner_smul, ← hinner, orthonormal_iff_ite.mp b.orthonormal]
    by_cases h : a = a'
    · rw [if_pos h.symm, if_pos h, one_smul]
    · rw [if_neg (Ne.symm h), if_neg h, zero_smul]
  · have h := b.sum_repr' u
    simp only [hinner] at h
    simp only [comp_dagger_eq_daggerInner_smul, Linear.smul_comp, Category.id_comp]
    exact h
  · exact hT.apply_eigenvectorBasis rfl a

/-- The diagonal form of a self-adjoint endomorphism `k` of `Y`: an isometric decomposition of
`Y` whose summands are eigenvectors of `k`, with real eigenvalues. -/
theorem exists_isometricDecomposition_eigen {Y : D} (k : Y ⟶ Y) (hk : dagger k = k) :
    ∃ (d : IsometricDecomposition Y) (μ : d.J → ℝ), ∀ a, d.v a ≫ k = (μ a : ℂ) • d.v a := by
  choose w ν hw₁ hw₂ hw₃ using fun i : SimpleClass D => exists_orthonormal_eigen_hom i.out k hk
  obtain ⟨d, hd⟩ := exists_isometricDecomposition_of_orthonormal Y w hw₁ hw₂
  choose β hβ using hd
  exact ⟨d, fun a => ν (d.cls a) (β a), fun a => by rw [hβ a, hw₃]⟩

namespace IsometricDecomposition

variable {Y : D} (d : IsometricDecomposition Y)

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- The endomorphisms that are diagonal in an isometric decomposition compose entrywise. -/
theorem sum_smul_comp_sum_smul (c c' : d.J → ℂ) :
    (∑ a, c a • (dagger (d.v a) ≫ d.v a)) ≫ (∑ a, c' a • (dagger (d.v a) ≫ d.v a)) =
      ∑ a, (c a * c' a) • (dagger (d.v a) ≫ d.v a) := by
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Preadditive.comp_sum, Finset.sum_eq_single a]
  · rw [Linear.smul_comp, Linear.comp_smul, Category.assoc, reassoc_of% (d.comp_dagger_self a),
      smul_smul]
  · intro b _ hb
    rw [Linear.smul_comp, Linear.comp_smul, Category.assoc,
      reassoc_of% (d.comp_dagger_of_ne a b (Ne.symm hb)), Limits.zero_comp, Limits.comp_zero,
      smul_zero, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ a) h

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- The dagger of an endomorphism that is diagonal in an isometric decomposition. -/
theorem dagger_sum_smul (c : d.J → ℂ) :
    dagger (∑ a, c a • (dagger (d.v a) ≫ d.v a)) =
      ∑ a, starRingEnd ℂ (c a) • (dagger (d.v a) ≫ d.v a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dagger_smul, dagger_comp, dagger_dagger]

omit [IsLocallyFinite ℂ D] [IsSemisimple D] [IsCStarCat D] in
/-- An endomorphism whose eigenvectors are the summands of an isometric decomposition is
diagonal in it. -/
theorem eq_sum_smul_of_eigen {k : Y ⟶ Y} {c : d.J → ℂ} (h : ∀ a, d.v a ≫ k = c a • d.v a) :
    k = ∑ a, c a • (dagger (d.v a) ≫ d.v a) := by
  calc k = (∑ a, dagger (d.v a) ≫ d.v a) ≫ k := by rw [d.sum_dagger_comp, Category.id_comp]
    _ = ∑ a, c a • (dagger (d.v a) ≫ d.v a) := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun a _ => by rw [Category.assoc, h a, Linear.comp_smul]

end IsometricDecomposition

/-- A self-adjoint endomorphism `k` that is positive on the morphisms out of simple objects has a
self-adjoint square root `g`; when `k` is an isomorphism, so is `g`. -/
theorem exists_dagger_eq_self_and_comp_self_eq {d : D} (k : d ⟶ d) (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ d),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    ∃ g : d ⟶ d, dagger g = g ∧ g ≫ g = k ∧ (IsIso k → IsIso g) := by
  obtain ⟨dd, μ, hμ⟩ := exists_isometricDecomposition_eigen k hk
  -- the eigenvalues are non-negative
  have hμ0 : ∀ a, 0 ≤ μ a := by
    intro a
    obtain ⟨r, hr, hr'⟩ := hpos (dd.cls a).out (dd.v a)
    rw [← Category.assoc, hμ a, Linear.smul_comp, dd.comp_dagger_self] at hr'
    have h := smul_id_injective ℂ (id_nonzero (dd.cls a).out) hr'
    rw [Complex.ofReal_inj] at h
    rw [h]
    exact hr
  have hk' := dd.eq_sum_smul_of_eigen hμ
  have hsq : ∀ a, ((Real.sqrt (μ a) : ℝ) : ℂ) * ((Real.sqrt (μ a) : ℝ) : ℂ) = (μ a : ℂ) :=
    fun a => by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hμ0 a)]
  refine ⟨∑ a, ((Real.sqrt (μ a) : ℝ) : ℂ) • (dagger (dd.v a) ≫ dd.v a), ?_, ?_, fun hiso => ?_⟩
  · rw [dd.dagger_sum_smul]
    exact Finset.sum_congr rfl fun a _ => by rw [Complex.conj_ofReal]
  · rw [dd.sum_smul_comp_sum_smul, hk']
    exact Finset.sum_congr rfl fun a _ => by rw [hsq a]
  · -- the eigenvalues of an isomorphism are non-zero
    have hμne : ∀ a, ((Real.sqrt (μ a) : ℝ) : ℂ) ≠ 0 := by
      intro a h0
      have h1 : (μ a : ℂ) = 0 := by rw [← hsq a, h0, mul_zero]
      have h2 : dd.v a ≫ k = 0 := by rw [hμ a, h1, zero_smul]
      have h3 : dd.v a = 0 := by
        rw [← Category.comp_id (dd.v a), ← IsIso.hom_inv_id k, ← Category.assoc, h2,
          Limits.zero_comp]
      have h4 := dd.comp_dagger_self a
      rw [h3, Limits.zero_comp] at h4
      exact id_nonzero (dd.cls a).out h4.symm
    have hone : ∑ a, (1 : ℂ) • (dagger (dd.v a) ≫ dd.v a) = 𝟙 d := by
      simp only [one_smul]
      exact dd.sum_dagger_comp
    refine ⟨⟨∑ a, ((Real.sqrt (μ a) : ℝ) : ℂ)⁻¹ • (dagger (dd.v a) ≫ dd.v a), ?_, ?_⟩⟩
    · rw [dd.sum_smul_comp_sum_smul, ← hone]
      exact Finset.sum_congr rfl fun a _ => by rw [mul_inv_cancel₀ (hμne a)]
    · rw [dd.sum_smul_comp_sum_smul, ← hone]
      exact Finset.sum_congr rfl fun a _ => by rw [inv_mul_cancel₀ (hμne a)]

/-- A self-adjoint isomorphism `k` that is positive on the morphisms out of simple objects is of
the form `g ≫ g†` with `g` an isomorphism. -/
theorem exists_isIso_eq_comp_dagger_of_forall_simple {d : D} (k : d ⟶ d) [IsIso k]
    (hk : dagger k = k)
    (hpos : ∀ (S : D) [Simple S] (w : S ⟶ d),
      ∃ r : ℝ, 0 ≤ r ∧ w ≫ k ≫ dagger w = (r : ℂ) • 𝟙 S) :
    ∃ g : d ⟶ d, IsIso g ∧ k = g ≫ dagger g := by
  obtain ⟨g, hg, hgg, hiso⟩ := exists_dagger_eq_self_and_comp_self_eq k hk hpos
  exact ⟨g, hiso inferInstance, by rw [hg, hgg]⟩

end TensorCat
