/-
Eigenspaces of operators that are diagonal in a basis.
-/
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Diagonal operators

Let `b` be a basis of a vector space over a field and `T` an operator with `T (b i) = d i • b i`
for all `i`.  The lemmas below describe the eigenvalues of `T`, its eigenspaces, and the span of
the eigenvectors whose eigenvalue lies in a given set, together with the dimension of that span.
The index set may be infinite.  A last lemma says how a real diagonal entry that depends
continuously on a parameter meets an interval.
-/

open Module

namespace SpectralFlow

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Coordinates of the image of a vector under an operator that is diagonal in the basis `b`:
the `i`-th coordinate is multiplied by the `i`-th diagonal entry. -/
theorem repr_apply_of_diag (b : Basis ι K V) (T : End K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) (v : V) (i : ι) :
    b.repr (T v) i = d i * b.repr v i := by
  have : (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) ∘ₗ T
      = d i • (Finsupp.lapply i ∘ₗ b.repr.toLinearMap) := by
    apply b.ext
    intro j
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, h, map_smul,
      Basis.repr_self, Finsupp.lapply_apply, LinearMap.smul_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij]
  simpa using LinearMap.congr_fun this v

/-- The eigenspace for `μ` of an operator that is diagonal in the basis `b` is spanned by the
basis vectors whose diagonal entry is `μ`. -/
theorem eigenspace_eq_span_of_diag (b : Basis ι K V) (T : End K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) (μ : K) :
    T.eigenspace μ = Submodule.span K (b '' {i | d i = μ}) := by
  apply le_antisymm
  · intro v hv
    rw [End.mem_eigenspace_iff] at hv
    rw [Basis.mem_span_image]
    intro i hi
    have h1 := repr_apply_of_diag b T d h v i
    rw [hv] at h1
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul] at h1
    by_contra hne
    have hvi : b.repr v i ≠ 0 := by simpa using hi
    have : μ = d i := mul_right_cancel₀ hvi h1
    exact hne this.symm
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp only [SetLike.mem_coe, End.mem_eigenspace_iff]
    rw [h i, hi]

/-- For an operator that is diagonal in the basis `b`, the span of the eigenvectors with
eigenvalue in `s` is spanned by the basis vectors whose diagonal entry lies in `s`. -/
theorem iSup_eigenspace_eq_span_of_diag (b : Basis ι K V) (T : End K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) (s : Set K) :
    (⨆ μ ∈ s, T.eigenspace μ) = Submodule.span K (b '' {i | d i ∈ s}) := by
  simp_rw [eigenspace_eq_span_of_diag b T d h]
  rw [← Submodule.span_iUnion₂]
  congr 1
  ext v
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨μ, hμ, i, rfl, rfl⟩
    exact ⟨i, hμ, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨d i, hi, i, rfl, rfl⟩

/-- The eigenvalues of an operator that is diagonal in a basis are its diagonal entries. -/
theorem hasEigenvalue_iff_of_diag (b : Basis ι K V) (T : End K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) (μ : K) :
    T.HasEigenvalue μ ↔ ∃ i, d i = μ := by
  rw [End.hasEigenvalue_iff, eigenspace_eq_span_of_diag b T d h, Ne, Submodule.span_eq_bot]
  constructor
  · intro hne
    by_contra hall
    apply hne
    rintro _ ⟨i, hi, rfl⟩
    exact absurd ⟨i, hi⟩ hall
  · rintro ⟨i, hi⟩ hall
    exact b.ne_zero i (hall _ ⟨i, hi, rfl⟩)

/-- The number of eigenvalues in `s`, with multiplicity, of an operator that is diagonal in a
basis equals the number of diagonal entries in `s`; both sides are zero when infinitely many
entries lie in `s`. -/
theorem finrank_iSup_eigenspace_of_diag (b : Basis ι K V) (T : End K V) (d : ι → K)
    (h : ∀ i, T (b i) = d i • b i) (s : Set K) :
    finrank K ↥(⨆ μ ∈ s, T.eigenspace μ) = Set.ncard {i | d i ∈ s} := by
  rw [iSup_eigenspace_eq_span_of_diag b T d h]
  have hli : LinearIndepOn K b {i | d i ∈ s} := b.linearIndependent.linearIndepOn _
  have h := toENat_rank_span_set hli
  rw [Set.ncard, ← h, finrank]
  exact (Cardinal.toNat_toENat _).symm

/-- The span of the eigenvectors with eigenvalue in `s` of an operator that is diagonal in a
basis is finite-dimensional exactly when finitely many diagonal entries lie in `s`. -/
theorem finiteDimensional_iSup_eigenspace_iff_of_diag (b : Basis ι K V) (T : End K V)
    (d : ι → K) (h : ∀ i, T (b i) = d i • b i) (s : Set K) :
    FiniteDimensional K ↥(⨆ μ ∈ s, T.eigenspace μ) ↔ {i | d i ∈ s}.Finite := by
  rw [iSup_eigenspace_eq_span_of_diag b T d h]
  have hli : LinearIndepOn K b {i | d i ∈ s} := b.linearIndependent.linearIndepOn _
  have h := toENat_rank_span_set hli
  rw [FiniteDimensional, ← Module.rank_lt_aleph0_iff, ← Set.encard_lt_top_iff, ← h]
  exact Cardinal.toENat_lt_top.symm

/-- A real function that tends to `u` along a filter is eventually in the interval `[x, y]`
exactly when `u` is, provided `u` is neither `x` nor `y`: a continuously moving eigenvalue
enters or leaves an interval only through its ends. -/
theorem eventually_mem_Icc_iff_of_tendsto {β : Type*} {l : Filter β} {c : β → ℝ} {u x y : ℝ}
    (hc : Filter.Tendsto c l (nhds u)) (hx : u ≠ x) (hy : u ≠ y) :
    ∀ᶠ s in l, (c s ∈ Set.Icc x y ↔ u ∈ Set.Icc x y) := by
  by_cases hmem : u ∈ Set.Icc x y
  · have hmem' : u ∈ Set.Ioo x y := ⟨lt_of_le_of_ne hmem.1 hx.symm, lt_of_le_of_ne hmem.2 hy⟩
    filter_upwards [hc (isOpen_Ioo.mem_nhds hmem')] with s hs
    exact iff_of_true (Set.Ioo_subset_Icc_self hs) hmem
  · rcases not_and_or.mp hmem with h' | h'
    · filter_upwards [hc (isOpen_Iio.mem_nhds (not_le.mp h'))] with s hs
      exact iff_of_false (fun h'' => absurd h''.1 (not_le.mpr hs)) hmem
    · filter_upwards [hc (isOpen_Ioi.mem_nhds (not_le.mp h'))] with s hs
      exact iff_of_false (fun h'' => absurd h''.2 (not_le.mpr hs)) hmem

end SpectralFlow
