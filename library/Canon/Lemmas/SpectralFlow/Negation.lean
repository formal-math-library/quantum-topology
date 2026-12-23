/-
The spectral flow of the negatives of a family of operators.
-/
import Canon.Lemmas.SpectralFlow.Flow

/-!
# The spectral flow of the negative family

The eigenvalues of `-T` are the negatives of those of `T`.  For a family `D` with a spectral flow
`n`, counted with an eigenvalue zero non-negative at both ends, the family `t ↦ -D t` has the
spectral flow `-n` plus the multiplicity of zero at the end minus that at the start: passing to
the negatives turns "non-negative" into "non-positive", and the eigenvalue zero at the two ends
accounts for the difference.
-/

open Module

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The eigenvectors of `-T` for `μ` are those of `T` for `-μ`. -/
theorem eigenspace_neg (T : V →ₗ.[ℝ] V) (μ : ℝ) : eigenspace (-T) μ = eigenspace T (-μ) := by
  ext x
  rw [mem_eigenspace, mem_eigenspace]
  refine ⟨fun ⟨hx, h⟩ => ⟨hx, ?_⟩, fun ⟨hx, h⟩ => ⟨hx, ?_⟩⟩
  · have h1 : -T ⟨x, hx⟩ = μ • x := h
    rw [neg_smul, ← h1, neg_neg]
  · have h1 : (-T) ⟨x, hx⟩ = -T ⟨x, hx⟩ := rfl
    rw [h1, h, neg_smul, neg_neg]

/-- The spectral subspace of `-T` for `[x, y]` is that of `T` for `[-y, -x]`. -/
theorem spectralSubspace_neg_Icc (T : V →ₗ.[ℝ] V) (x y : ℝ) :
    spectralSubspace (-T) (Set.Icc x y) = spectralSubspace T (Set.Icc (-y) (-x)) := by
  unfold spectralSubspace
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (iSup₂_le fun μ hμ => ?_)
  · rw [eigenspace_neg]
    exact le_iSup₂_of_le (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ le_rfl
  · have h := eigenspace_neg T (-μ)
    rw [neg_neg] at h
    rw [← h]
    exact le_iSup₂_of_le (-μ) ⟨by linarith [hμ.2], by linarith [hμ.1]⟩ le_rfl

/-- The number of eigenvalues of `-T` in `[x, y]` is that of `T` in `[-y, -x]`. -/
theorem eigenCount_neg_Icc (T : V →ₗ.[ℝ] V) (x y : ℝ) :
    eigenCount (-T) (Set.Icc x y) = eigenCount T (Set.Icc (-y) (-x)) := by
  unfold eigenCount
  rw [spectralSubspace_neg_Icc]

/-- The multiplicity of the eigenvalue zero is the same for `-T` and `T`. -/
theorem eigenCount_neg_singleton_zero (T : V →ₗ.[ℝ] V) :
    eigenCount (-T) {0} = eigenCount T {0} := by
  unfold eigenCount spectralSubspace
  rw [iSup_singleton, iSup_singleton, eigenspace_neg, neg_zero]

variable {D : ℝ → (V →ₗ.[ℝ] V)} {α β σ τ a : ℝ} {n : ℤ}

/-- A gap level of a family is a gap level of the family of the negatives. -/
theorem IsGapLevel.neg_family (h : IsGapLevel D σ τ a) : IsGapLevel (fun t => -D t) σ τ a := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h.2 t ht
  refine ⟨?_, ?_, ?_, fun x hx y hy hxe hye => ?_⟩
  · rw [eigenspace_neg]
    exact h2
  · rw [eigenspace_neg, neg_neg]
    exact h1
  · rw [spectralSubspace_neg_Icc, neg_neg]
    exact h3
  · rw [eigenspace_neg] at hxe hye
    have key := h4 (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩ (-x)
      ⟨by linarith [hx.2], by linarith [hx.1]⟩ hye hxe
    filter_upwards [key] with s hs
    rw [eigenCount_neg_Icc, eigenCount_neg_Icc, hs]

/-- At a point of an interval with the gap level `a`, the eigenvalues in `[-a, 0]` and those in
`[0, a]` are together those in `[-a, a]`, the eigenvalue zero being counted twice. -/
theorem IsGapLevel.eigenCount_add_eigenCount (h : IsGapLevel D σ τ a) {t : ℝ}
    (ht : t ∈ Set.Icc σ τ) :
    eigenCount (D t) (Set.Icc (-a) 0) + eigenCount (D t) (Set.Icc 0 a) =
      eigenCount (D t) (Set.Icc (-a) a) + eigenCount (D t) {0} := by
  have ha : 0 < a := h.1
  have hfin : FiniteDimensional ℝ (spectralSubspace (D t) (Set.Icc (-a) a)) := (h.2 t ht).2.2.1
  have hsub : ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      FiniteDimensional ℝ (spectralSubspace (D t) s) := fun s hs =>
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D t) hs)
  have f1 := hsub (Set.Ico (-a) 0) fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have f2 := hsub (Set.Icc 0 a) fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have f3 := hsub {0} fun x hx => by
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨by linarith, ha.le⟩
  have e1 : Set.Icc (-a) a = Set.Ico (-a) 0 ∪ Set.Icc 0 a :=
    (Set.Ico_union_Icc_eq_Icc (by linarith) ha.le).symm
  have e2 : Set.Icc (-a) 0 = Set.Ico (-a) 0 ∪ {0} :=
    (Set.Ico_union_right (by linarith)).symm
  have d1 : Disjoint (Set.Ico (-a) 0) (Set.Icc 0 a) :=
    Set.disjoint_left.mpr fun x hx hx' => absurd hx'.1 (not_le.mpr hx.2)
  have d2 : Disjoint (Set.Ico (-a) 0) ({0} : Set ℝ) :=
    Set.disjoint_left.mpr fun x hx hx' => by
      rw [Set.mem_singleton_iff] at hx'
      exact absurd hx.2 (by rw [hx']; exact lt_irrefl 0)
  rw [e1, e2, eigenCount_union (D t) d1, eigenCount_union (D t) d2]
  ring

/-- **The partition count of the negative family.** If a partition counts `n` for the family
`D`, it counts `-n`, plus the multiplicity of the eigenvalue zero at the end, minus that at the
start, for the family of the negatives. -/
theorem IsPartitionCount.neg_family (h : IsPartitionCount D α β n) :
    IsPartitionCount (fun t => -D t) α β
      (-n + (eigenCount (D β) {0} : ℤ) - (eigenCount (D α) {0} : ℤ)) := by
  induction h using IsPartitionCount.induction with
  | refl =>
    have h0 := IsPartitionCount.refl (fun t => -D t) α
    convert h0 using 1
    ring
  | step β γ n a h ih hle ha =>
    have hβ : β ∈ Set.Icc β γ := ⟨le_rfl, hle⟩
    have hγ : γ ∈ Set.Icc β γ := ⟨hle, le_rfl⟩
    have key := ih.snoc hle ha.neg_family
    have c1 := ha.eigenCount_add_eigenCount hβ
    have c2 := ha.eigenCount_add_eigenCount hγ
    have w := ha.eigenCount_window_eq hβ hγ
    have n1 : eigenCount (-D γ) (Set.Icc 0 a) = eigenCount (D γ) (Set.Icc (-a) 0) := by
      rw [eigenCount_neg_Icc, neg_zero]
    have n2 : eigenCount (-D β) (Set.Icc 0 a) = eigenCount (D β) (Set.Icc (-a) 0) := by
      rw [eigenCount_neg_Icc, neg_zero]
    simp only [n1, n2] at key
    convert key using 1
    zify at c1 c2 w
    linarith

/-- **The spectral flow of the negative family.** If the family `D` has the spectral flow `n`
over `[α, β]`, the family of the negatives has the spectral flow `-n`, plus the multiplicity of
the eigenvalue zero of `D β`, minus that of `D α`. -/
theorem IsSpectralFlow.neg_family (h : IsSpectralFlow D α β n) :
    IsSpectralFlow (fun t => -D t) α β
      (-n + (eigenCount (D β) {0} : ℤ) - (eigenCount (D α) {0} : ℤ)) :=
  h.isPartitionCount.neg_family.isSpectralFlow

end SpectralFlow
