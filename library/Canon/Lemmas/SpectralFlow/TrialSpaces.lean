/-
Trial spaces for the eigenvalues of a regular operator near zero.
-/
import Canon.Lemmas.SpectralFlow.KernelPerturbation
import Canon.Lemmas.SpectralFlow.RegularHomotopy

/-!
# Trial spaces

A space on which the quadratic form of a regular operator `T` beats `‖T v‖ ^ 2 / a` bounds from
below the number of its eigenvalues of that sign of absolute value at most `a`: on the orthogonal
complement of the window `[-a, a]` the form is at most `‖T v‖ ^ 2 / a` in absolute value.

## Main results

* `SpectralFlow.isOrtho_spectralSubspace`: spectral subspaces of disjoint sets are orthogonal.
* `SpectralFlow.RegularOperator.finrank_le_eigenCount_Ico`,
  `SpectralFlow.RegularOperator.finrank_le_eigenCount_Ioc`: the trial spaces.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Spectral subspaces of a symmetric operator for disjoint sets are orthogonal. -/
theorem isOrtho_spectralSubspace {T : End ℝ S} (hT : T.IsSymmetric) {s u : Set ℝ}
    (h : Disjoint s u) : spectralSubspace (T.toPMap ⊤) s ⟂ spectralSubspace (T.toPMap ⊤) u := by
  simp only [spectralSubspace, Submodule.isOrtho_iSup_left, Submodule.isOrtho_iSup_right]
  intro μ hμ ν hν
  refine Submodule.isOrtho_iff_inner_eq.mpr fun x hx y hy => ?_
  have hs := hT x y
  rw [mem_eigenspace_toPMap_iff.mp hx, mem_eigenspace_toPMap_iff.mp hy, real_inner_smul_left,
    real_inner_smul_right, ← sub_eq_zero, ← sub_mul, mul_eq_zero] at hs
  exact hs.resolve_left (sub_ne_zero.mpr fun e => by
    subst e
    exact Set.disjoint_left.mp h hν hμ)

namespace RegularOperator

variable {T : End ℝ S} {a : ℝ} {X : Submodule ℝ S}

/-- A space on which `c • T` is below minus the square of `T` over the window meets the part of
the window `s` on whose rest `c • T` is non-negative. -/
private theorem finrank_le_eigenCount_aux (hT : RegularOperator T) (ha : 0 < a) {s u : Set ℝ}
    (hsu : s ∪ u = Set.Icc (-a) a) (hd : Disjoint s u) {c : ℝ} (hc : |c| ≤ 1)
    (hu : ∀ p ∈ spectralSubspace (T.toPMap ⊤) u, 0 ≤ c * ⟪T p, p⟫)
    (hX : ∀ v ∈ X, v ≠ 0 → a * (c * ⟪T v, v⟫) < -‖T v‖ ^ 2) :
    finrank ℝ X ≤ eigenCount (T.toPMap ⊤) s := by
  set Ws := spectralSubspace (T.toPMap ⊤) s
  set Wu := spectralSubspace (T.toPMap ⊤) u
  set W := spectralSubspace (T.toPMap ⊤) (Set.Icc (-a) a) with hW
  have := hT.finiteDimensional_spectralSubspace (-a) a
  have : FiniteDimensional ℝ Ws :=
    Submodule.finiteDimensional_of_le (spectralSubspace_mono _ (hsu ▸ Set.subset_union_left))
  have : FiniteDimensional ℝ Wu :=
    Submodule.finiteDimensional_of_le (spectralSubspace_mono _ (hsu ▸ Set.subset_union_right))
  obtain ⟨m, hm, -, hb⟩ := hT.exists_lt_norm_sub_of_orthogonal 0 a
  simp only [zero_sub, zero_add, zero_smul, sub_zero] at hb
  refine (finrank_le_of_forall_mem_orthogonal_eq_zero fun v hv hvs => ?_).2
  by_contra hv0
  obtain ⟨p, hp, r, hr, rfl⟩ := Wu.exists_add_mem_mem_orthogonal v
  have hrW : r ∈ Wᗮ := by
    rw [hW, ← hsu, spectralSubspace_union, ← Submodule.inf_orthogonal]
    refine Submodule.mem_inf.mpr ⟨?_, hr⟩
    have hp' : p ∈ Wsᗮ := (isOrtho_spectralSubspace hT.isSymmetric hd.symm).le hp
    simpa using sub_mem hvs hp'
  have hTp : T p ∈ Wu := apply_mem_spectralSubspace hp
  have h1 : ⟪T r, p⟫ = 0 := by
    rw [hT.isSymmetric]
    exact Submodule.inner_left_of_mem_orthogonal hTp hr
  have h2 : ⟪T p, r⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hTp hr
  have h3 : ⟪T p, T r⟫ = 0 := by
    rw [← hT.isSymmetric]
    exact Submodule.inner_right_of_mem_orthogonal (apply_mem_spectralSubspace hTp) hr
  have hlt := hX _ hv hv0
  rw [map_add, norm_add_sq_real, inner_add_left, inner_add_right, inner_add_right, h1, h2, h3,
    add_zero, zero_add, mul_zero, add_zero, mul_add c, mul_add a] at hlt
  have h4 : |c * ⟪T r, r⟫| ≤ ‖T r‖ * ‖r‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (abs_real_inner_le_norm _ _)
  have h5 : a * ‖r‖ ≤ ‖T r‖ :=
    (mul_le_mul_of_nonneg_right hm.le (norm_nonneg _)).trans (hb r hrW)
  nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp h4).1 ha.le,
    mul_le_mul_of_nonneg_left h5 (norm_nonneg (T r)), mul_nonneg ha.le (hu p hp),
    sq_nonneg ‖T p‖]

/-- **Negative trial spaces.** A space on which the quadratic form of `T` is below minus the
square of `T` over `a` gives as many negative eigenvalues from `-a` on. -/
theorem finrank_le_eigenCount_Ico (hT : RegularOperator T) (ha : 0 < a)
    (hX : ∀ v ∈ X, v ≠ 0 → a * ⟪T v, v⟫ < -‖T v‖ ^ 2) :
    finrank ℝ X ≤ eigenCount (T.toPMap ⊤) (Set.Ico (-a) 0) :=
  hT.finrank_le_eigenCount_aux ha (c := 1) (Set.Ico_union_Icc_eq_Icc (by linarith) ha.le)
    (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx.2)) (abs_one.le)
    (fun p hp => by
      rw [one_mul]
      exact inner_apply_nonneg_of_mem_spectralSubspace hT.isSymmetric ha subset_rfl hp)
    fun v hv hv0 => by rw [one_mul]; exact hX v hv hv0

/-- **Positive trial spaces.** A space on which the quadratic form of `T` exceeds the square of
`T` over `a` gives as many positive eigenvalues up to `a`. -/
theorem finrank_le_eigenCount_Ioc (hT : RegularOperator T) (ha : 0 < a)
    (hX : ∀ v ∈ X, v ≠ 0 → ‖T v‖ ^ 2 < a * ⟪T v, v⟫) :
    finrank ℝ X ≤ eigenCount (T.toPMap ⊤) (Set.Ioc 0 a) :=
  hT.finrank_le_eigenCount_aux ha (c := -1) (u := Set.Icc (-a) 0)
    (by rw [Set.union_comm]; exact Set.Icc_union_Ioc_eq_Icc (by linarith) ha.le)
    (Set.disjoint_left.mpr fun x hx hx' => absurd hx'.2 (not_le.mpr hx.1)) (by simp)
    (fun p hp => by
      have := inner_apply_nonpos_of_mem_spectralSubspace hT.isSymmetric ha subset_rfl hp
      linarith)
    fun v hv hv0 => by linarith [hX v hv hv0]

/-- A window splits into its negative part, zero and its positive part. -/
theorem eigenCount_Icc_eq_add_add (hT : RegularOperator T) (ha : 0 ≤ a) :
    eigenCount (T.toPMap ⊤) (Set.Icc (-a) a) =
        eigenCount (T.toPMap ⊤) (Set.Ico (-a) 0) + eigenCount (T.toPMap ⊤) (Set.Icc 0 a) ∧
      eigenCount (T.toPMap ⊤) (Set.Icc 0 a) =
        eigenCount (T.toPMap ⊤) {0} + eigenCount (T.toPMap ⊤) (Set.Ioc 0 a) := by
  refine ⟨hT.eigenCount_Icc_neg_eq_add ha ha, ?_⟩
  have h1 : ({0} : Set ℝ) ⊆ Set.Icc 0 a := Set.singleton_subset_iff.mpr ⟨le_rfl, ha⟩
  have := hT.finiteDimensional_spectralSubspace 0 a
  have := Submodule.finiteDimensional_of_le (spectralSubspace_mono (T.toPMap ⊤) h1)
  have := Submodule.finiteDimensional_of_le
    (spectralSubspace_mono (T.toPMap ⊤) (Set.Ioc_subset_Icc_self (a := (0 : ℝ)) (b := a)))
  rw [← eigenCount_union _ (by simp), Set.singleton_union, Set.Ioc_insert_left ha]

end RegularOperator

end SpectralFlow

end
