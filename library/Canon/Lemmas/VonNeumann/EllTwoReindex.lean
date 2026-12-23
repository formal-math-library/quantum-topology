/-
Reindexing and cutting down square-summable sequences.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Operators on `ℓ²` of an index set

The basis vectors of `ℓ²(ι)`, the unitary operator of a permutation of `ι` and the projection
onto the sequences supported in a subset of `ι`.
-/

open scoped ENNReal ComplexConjugate InnerProductSpace

namespace GroupVonNeumann

/-- The Hilbert space `ℓ²(G)` of square-summable complex functions on `G`. -/
noncomputable abbrev GroupL2 (G : Type*) : Type _ := lp (fun _ : G => ℂ) 2

section Reindex

variable {ι : Type*}

/-- Precomposition with the inverse of a permutation of the index set preserves
square-summability. -/
theorem memℓp_two_comp_equiv (σ : ι ≃ ι) (f : GroupL2 ι) :
    Memℓp (fun i => f (σ.symm i)) 2 := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := (lp.memℓp f).summable hp
  exact memℓp_gen ((Equiv.summable_iff σ.symm).mpr h)

/-- Reindexing of `ℓ²(ι)` along a permutation `σ` of the index set:
the sequence `f` is sent to `i ↦ f (σ⁻¹ i)`, so that the basis vector at `i` goes to the one
at `σ i`. -/
noncomputable def lpReindex (σ : ι ≃ ι) : GroupL2 ι ≃ₗᵢ[ℂ] GroupL2 ι where
  toFun f := ⟨fun i => f (σ.symm i), memℓp_two_comp_equiv σ f⟩
  invFun f := ⟨fun i => f (σ i), memℓp_two_comp_equiv σ.symm f⟩
  map_add' f g := by ext i; rfl
  map_smul' c f := by ext i; rfl
  left_inv f := by ext i; simp
  right_inv f := by ext i; simp
  norm_map' f := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hp f
    have h2 := lp.norm_rpow_eq_tsum hp
      (⟨fun i => f (σ.symm i), memℓp_two_comp_equiv σ f⟩ : GroupL2 ι)
    have h3 : (∑' i, ‖f (σ.symm i)‖ ^ (2 : ℝ≥0∞).toReal) = ∑' i, ‖f i‖ ^ (2 : ℝ≥0∞).toReal :=
      Equiv.tsum_eq σ.symm (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal)
    have h4 : ‖(⟨fun i => f (σ.symm i), memℓp_two_comp_equiv σ f⟩ : GroupL2 ι)‖
        ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
      rw [h2, h1]; exact h3
    exact Real.rpow_left_injOn (x := (2 : ℝ≥0∞).toReal) (by norm_num)
      (norm_nonneg _) (norm_nonneg _) h4

/-- The basis vector `δ_i` of `ℓ²(ι)`. -/
noncomputable def delta (i : ι) : GroupL2 ι := by
  classical exact lp.single 2 i (1 : ℂ)

/-- A basis vector has coordinate `1` at its own index. -/
theorem delta_apply_self (i : ι) : delta i i = 1 := by
  classical
  unfold delta
  rw [lp.single_apply_self]

/-- A basis vector has coordinate `0` away from its own index. -/
theorem delta_apply_ne {i j : ι} (hh : j ≠ i) : delta i j = 0 := by
  classical
  unfold delta
  rw [lp.single_apply_ne _ _ _ hh]

/-- Pairing with a basis vector reads off a coordinate. -/
theorem inner_delta_left (i : ι) (f : GroupL2 ι) : ⟪delta i, f⟫_ℂ = f i := by
  classical
  unfold delta
  rw [lp.inner_single_left]
  simp

/-- The basis vectors have norm one. -/
theorem norm_delta (i : ι) : ‖(delta i : GroupL2 ι)‖ = 1 := by
  classical
  unfold delta
  rw [lp.norm_single (by norm_num)]
  simp

/-- The basis vectors form an orthonormal family. -/
theorem orthonormal_delta : Orthonormal ℂ (delta : ι → GroupL2 ι) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_delta_left]
  by_cases h : i = j
  · subst h
    rw [delta_apply_self, if_pos rfl]
  · rw [delta_apply_ne h, if_neg h]

/-- Two bounded operators on `ℓ²(ι)` that agree on all basis vectors are equal. -/
theorem ext_delta {x y : GroupL2 ι →L[ℂ] GroupL2 ι} (h : ∀ i, x (delta i) = y (delta i)) :
    x = y := by
  classical
  refine lp.ext_continuousLinearMap (by norm_num) (fun i => ?_)
  refine ContinuousLinearMap.ext (fun c => ?_)
  have hc : (lp.single 2 i c : GroupL2 ι) = c • (delta i : GroupL2 ι) := by
    unfold delta
    rw [← lp.single_smul]
    simp
  show x (lp.single 2 i c) = y (lp.single 2 i c)
  rw [hc, map_smul, map_smul, h i]

/-- Cutting a square-summable sequence down to a set of indices keeps it square-summable. -/
theorem memℓp_two_indicator (S : Set ι) (f : GroupL2 ι) :
    Memℓp (S.indicator (fun i => f i)) 2 := by
  refine (lp.memℓp f).mono' ?_
  intro i
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi]; simp

/-- Cutting a sequence down to a set of indices, as a linear map. -/
noncomputable def restrictLin (S : Set ι) : GroupL2 ι →ₗ[ℂ] GroupL2 ι where
  toFun f := ⟨S.indicator (fun i => f i), memℓp_two_indicator S f⟩
  map_add' f g := by
    ext i
    show S.indicator (fun i => (f + g) i) i
      = S.indicator (fun i => f i) i + S.indicator (fun i => g i) i
    by_cases hi : i ∈ S
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]
  map_smul' c f := by
    ext i
    show S.indicator (fun i => (c • f) i) i = c • S.indicator (fun i => f i) i
    by_cases hi : i ∈ S
    · simp [Set.indicator_of_mem hi]
    · simp [Set.indicator_of_notMem hi]

/-- Cutting down to a set of indices does not increase the norm. -/
theorem norm_restrictLin_le (S : Set ι) (f : GroupL2 ι) : ‖restrictLin S f‖ ≤ 1 * ‖f‖ := by
  rw [one_mul]
  refine lp.norm_mono (by norm_num) ?_
  intro i
  show ‖S.indicator (fun i => f i) i‖ ≤ ‖f i‖
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi]; simp

/-- Cutting a sequence down to a set of indices: the orthogonal projection of `ℓ²(ι)` onto
the sequences supported in `S`. -/
noncomputable def restrictProj (S : Set ι) : GroupL2 ι →L[ℂ] GroupL2 ι :=
  (restrictLin S).mkContinuous 1 (norm_restrictLin_le S)

/-- Coordinates of a sequence cut down to a set of indices. -/
theorem restrictProj_apply (S : Set ι) (f : GroupL2 ι) (i : ι) :
    restrictProj S f i = S.indicator (fun i => f i) i := rfl

/-- Cutting down to `S` keeps the coordinates in `S`. -/
theorem restrictProj_apply_of_mem {S : Set ι} (f : GroupL2 ι) {i : ι} (hi : i ∈ S) :
    restrictProj S f i = f i := by
  rw [restrictProj_apply, Set.indicator_of_mem hi]

/-- Cutting down to `S` kills the coordinates outside `S`. -/
theorem restrictProj_apply_of_notMem {S : Set ι} (f : GroupL2 ι) {i : ι} (hi : i ∉ S) :
    restrictProj S f i = 0 := by
  rw [restrictProj_apply, Set.indicator_of_notMem hi]

end Reindex

end GroupVonNeumann
