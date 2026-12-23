/-
Spectral flows of a summand of a direct sum.
-/
import Canon.Lemmas.SpectralFlow.DirectSum

/-!
# A summand of a direct sum

When the second summand of a direct sum of two families is constant, the gap levels of the sum
are gap levels of the first summand, so a spectral flow of the sum gives one of the first summand.
An end of a window that is an eigenvalue of the constant summand only is moved a little, which
changes the count of neither summand.

## Main results

* `SpectralFlow.IsGapLevel.left_of_directSum_const`: the levels.
* `SpectralFlow.IsSpectralFlow.exists_left_of_directSum_const`: the flow.
-/

namespace SpectralFlow

open Module Filter Topology

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {D : ℝ → (V →ₗ.[ℝ] V)} {T : W →ₗ.[ℝ] W} {α β σ τ a : ℝ} {n : ℤ}

/-- A gap level of the sum with a constant family is a gap level of the first summand. -/
theorem IsGapLevel.left_of_directSum_const
    (h : IsGapLevel (fun t => SpectralFlow.directSum (D t) T) σ τ a) : IsGapLevel D σ τ a := by
  classical
  have hfin : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      FiniteDimensional ℝ (spectralSubspace (D t) s) ∧
        FiniteDimensional ℝ (spectralSubspace T s) := fun t ht s hs => by
    have hf : FiniteDimensional ℝ ↥((spectralSubspace (D t) (Set.Icc (-a) a)).prod
        (spectralSubspace T (Set.Icc (-a) a))) := spectralSubspace_directSum (D t) T _ ▸
      (h.2 t ht).2.2.1
    have hf' : FiniteDimensional ℝ (↥(spectralSubspace (D t) (Set.Icc (-a) a)) ×
        ↥(spectralSubspace T (Set.Icc (-a) a))) :=
      LinearEquiv.finiteDimensional (prodSubmoduleEquiv _ _)
    have h1 : FiniteDimensional ℝ (spectralSubspace (D t) (Set.Icc (-a) a)) :=
      FiniteDimensional.of_injective (LinearMap.inl ℝ _ ↥(spectralSubspace T (Set.Icc (-a) a)))
        LinearMap.inl_injective
    have h2 : FiniteDimensional ℝ (spectralSubspace T (Set.Icc (-a) a)) :=
      FiniteDimensional.of_injective (LinearMap.inr ℝ ↥(spectralSubspace (D t) (Set.Icc (-a) a)) _)
        LinearMap.inr_injective
    exact ⟨Submodule.finiteDimensional_of_le (spectralSubspace_mono _ hs),
      Submodule.finiteDimensional_of_le (spectralSubspace_mono _ hs)⟩
  have hsum : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      eigenCount (SpectralFlow.directSum (D t) T) s = eigenCount (D t) s + eigenCount T s :=
    fun t ht s hs => by
      have := (hfin t ht s hs).1
      have := (hfin t ht s hs).2
      exact eigenCount_directSum _ _ _
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 t ht
  rw [eigenspace_directSum, Submodule.prod_eq_bot_iff] at e1 e2
  refine ⟨e1.1, e2.1, (hfin t ht _ subset_rfl).1, fun x hx y hy hxe hye => ?_⟩
  by_cases hxy : y < x
  · refine Eventually.of_forall fun s => ?_
    have h0 : ∀ S : V →ₗ.[ℝ] V, spectralSubspace S (Set.Icc x y) = ⊥ := fun S =>
      iSup₂_eq_bot.2 fun μ hμ => absurd (hμ.1.trans hμ.2) (not_le.2 hxy)
    rw [eigenCount, eigenCount, h0, h0]
  have hxy := not_lt.1 hxy
  -- the eigenvalues of the sum other than `z` keep away from it
  have := e3
  obtain ⟨B, hB⟩ : ∃ B : Set ℝ, B = {μ ∈ Set.Icc (-a) a |
      eigenspace (SpectralFlow.directSum (D t) T) μ ≠ ⊥} := ⟨_, rfl⟩
  have hBf : B.Finite := hB ▸ finite_setOf_eigenspace_ne_bot _ _
  have hoff : ∀ z ∈ Set.Icc (-a) a, eigenspace (D t) z = ⊥ → ∃ δ > (0 : ℝ),
      ∀ μ ∈ Set.Icc (-a) a, |μ - z| ≤ δ → eigenspace (D t) μ = ⊥ ∧
        (μ ≠ z → eigenspace (SpectralFlow.directSum (D t) T) μ = ⊥) := by
    intro z _ hze
    obtain ⟨δ, hδ, hBδ⟩ : ∃ δ > (0 : ℝ), ∀ μ ∈ B \ {z}, δ < |μ - z| := by
      rcases (B \ {z}).eq_empty_or_nonempty with h0 | h0
      · exact ⟨1, one_pos, by simp [h0]⟩
      obtain ⟨m, hm, hmin⟩ := (hBf.sdiff (t := {z})).exists_minimalFor (fun μ => |μ - z|) _ h0
      have hm0 : 0 < |m - z| := abs_pos.2 (sub_ne_zero.2 hm.2)
      refine ⟨|m - z| / 2, half_pos hm0, fun μ hμ => ?_⟩
      rcases le_total |m - z| |μ - z| with h' | h'
      · linarith
      · linarith [hmin hμ h']
    refine ⟨δ, hδ, fun μ hμ hμz => ?_⟩
    have hbot : μ ≠ z → eigenspace (SpectralFlow.directSum (D t) T) μ = ⊥ := fun hne =>
      by_contra fun hcon => (hBδ μ ⟨hB ▸ ⟨hμ, hcon⟩, hne⟩).not_ge hμz
    refine ⟨?_, hbot⟩
    by_cases hne : μ = z
    · rwa [hne]
    · have := hbot hne
      rw [eigenspace_directSum, Submodule.prod_eq_bot_iff] at this
      exact this.1
  -- the moved ends
  have hmove : ∀ z ∈ Set.Icc (-a) a, eigenspace (D t) z = ⊥ → ∃ u v, u ≤ z ∧ z ≤ v ∧
      u ∈ Set.Icc (-a) a ∧ v ∈ Set.Icc (-a) a ∧
      eigenspace (SpectralFlow.directSum (D t) T) u = ⊥ ∧
      eigenspace (SpectralFlow.directSum (D t) T) v = ⊥ ∧
      (∀ μ ∈ Set.Icc u v, eigenspace (D t) μ = ⊥) := by
    intro z hz hze
    obtain ⟨δ, hδ, hd⟩ := hoff z hz hze
    have hu : max (-a) (z - δ) ≤ z := max_le hz.1 (by linarith)
    have hv : z ≤ min a (z + δ) := le_min hz.2 (by linarith)
    have hbot : ∀ w ∈ Set.Icc (-a) a, |w - z| ≤ δ → (w = z → w = a ∨ w = -a) →
        eigenspace (SpectralFlow.directSum (D t) T) w = ⊥ := fun w hw hwz hend => by
      by_cases hne : w = z
      · rcases hend hne with rfl | rfl
        · rw [eigenspace_directSum, e1.1, e1.2, Submodule.prod_bot]
        · rw [eigenspace_directSum, e2.1, e2.2, Submodule.prod_bot]
      · exact (hd w hw hwz).2 hne
    refine ⟨max (-a) (z - δ), min a (z + δ), hu, hv, ⟨le_max_left _ _, hu.trans hz.2⟩,
      ⟨hz.1.trans hv, min_le_left _ _⟩, ?_, ?_, fun μ hμ => ?_⟩
    · refine hbot _ ⟨le_max_left _ _, hu.trans hz.2⟩ ?_ fun he => Or.inr ?_
      · rw [abs_le]; constructor <;> linarith [le_max_right (-a) (z - δ)]
      · rcases max_choice (-a) (z - δ) with h' | h' <;> linarith
    · refine hbot _ ⟨hz.1.trans hv, min_le_left _ _⟩ ?_ fun he => Or.inl ?_
      · rw [abs_le]; constructor <;> linarith [min_le_right a (z + δ)]
      · rcases min_choice a (z + δ) with h' | h' <;> linarith
    · refine (hd μ ⟨(le_max_left _ _).trans hμ.1, hμ.2.trans (min_le_left _ _)⟩ ?_).1
      rw [abs_le]
      constructor <;> linarith [hμ.1, hμ.2, le_max_right (-a) (z - δ), min_le_right a (z + δ)]
  obtain ⟨x₁, x₂, hx₁, hx₂, hx₁a, hx₂a, hx₁e, hx₂e, hxn⟩ := hmove x hx hxe
  obtain ⟨y₁, y₂, hy₁, hy₂, hy₁a, hy₂a, hy₁e, hy₂e, hyn⟩ := hmove y hy hye
  have hzero : ∀ u v, u ∈ Set.Icc (-a) a → v ∈ Set.Icc (-a) a →
      (∀ μ ∈ Set.Icc u v, eigenspace (D t) μ = ⊥) → eigenCount (D t) (Set.Icc u v) = 0 :=
    fun u v _ _ hn => by
      rw [eigenCount, show spectralSubspace (D t) (Set.Icc u v) = ⊥ from
        iSup₂_eq_bot.2 hn, finrank_bot]
  have hsub : ∀ {u v}, u ∈ Set.Icc (-a) a → v ∈ Set.Icc (-a) a →
      Set.Icc u v ⊆ Set.Icc (-a) a := fun hu hv => Set.Icc_subset_Icc hu.1 hv.2
  filter_upwards [e4 x₁ hx₁a y₂ hy₂a hx₁e hy₂e, e4 x₁ hx₁a x₂ hx₂a hx₁e hx₂e,
    e4 y₁ hy₁a y₂ hy₂a hy₁e hy₂e, self_mem_nhdsWithin] with s hs hsx hsy hsI
  rw [hsum s hsI _ (hsub hx₁a hy₂a), hsum t ht _ (hsub hx₁a hy₂a), add_left_inj] at hs
  rw [hsum s hsI _ (hsub hx₁a hx₂a), hsum t ht _ (hsub hx₁a hx₂a), add_left_inj,
    hzero _ _ hx₁a hx₂a hxn] at hsx
  rw [hsum s hsI _ (hsub hy₁a hy₂a), hsum t ht _ (hsub hy₁a hy₂a), add_left_inj,
    hzero _ _ hy₁a hy₂a hyn] at hsy
  have hnone : ∀ {u v}, u ∈ Set.Icc (-a) a → v ∈ Set.Icc (-a) a →
      eigenCount (D s) (Set.Icc u v) = 0 → ∀ μ ∈ Set.Icc u v, eigenspace (D s) μ = ⊥ :=
    fun hu hv h0 μ hμ => le_bot_iff.1 <| by
      have := (hfin s hsI _ (hsub hu hv)).1
      rw [← Submodule.finrank_eq_zero.1 h0]
      exact eigenspace_le_spectralSubspace _ hμ
  have hsame : ∀ S : V →ₗ.[ℝ] V, (∀ μ ∈ Set.Icc x₁ x₂, eigenspace S μ = ⊥) →
      (∀ μ ∈ Set.Icc y₁ y₂, eigenspace S μ = ⊥) →
      eigenCount S (Set.Icc x₁ y₂) = eigenCount S (Set.Icc x y) := fun S hSx hSy => by
    rw [eigenCount, eigenCount, spectralSubspace_eq_of_subset S
      (Set.Icc_subset_Icc hx₁ hy₂) fun μ hμ hn => ?_]
    rcases lt_or_ge μ x with h' | h'
    · exact hSx μ ⟨hμ.1, h'.le.trans hx₂⟩
    · exact hSy μ ⟨hy₁.trans (not_le.1 fun hle => hn ⟨h', hle⟩).le, hμ.2⟩
  rw [← hsame _ (hnone hx₁a hx₂a hsx) (hnone hy₁a hy₂a hsy), ← hsame _ hxn hyn, hs]

/-- A spectral flow of the sum with a constant family gives one of the first summand. -/
theorem IsSpectralFlow.exists_left_of_directSum_const
    (h : IsSpectralFlow (fun t => SpectralFlow.directSum (D t) T) α β n) :
    ∃ m, IsSpectralFlow D α β m := by
  obtain ⟨k, t, a, h0, hk, hgap, -⟩ := h.isPartitionCount
  exact ⟨_, IsPartitionCount.isSpectralFlow
    ⟨k, t, a, h0, hk, fun i hi => ⟨(hgap i hi).1, (hgap i hi).2.left_of_directSum_const⟩, rfl⟩⟩

end SpectralFlow
