/-
The spectral flow of a continuous family of regular operators exists.
-/
import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Topology.UnitInterval

/-!
# Spectral flow of a family of regular operators

A family of regular operators that is continuous for relative bounds has gap levels near every
parameter, so it has a spectral flow over every compact interval, as has every family of partially
defined operators whose eigenspaces are images of its eigenspaces under an injective map.

## Main results

* `SpectralFlow.isGapLevel_of_regularOperator`: a level off the spectrum is a gap level.
* `SpectralFlow.exists_isSpectralFlow_of_regularOperator`: the spectral flow exists.
-/

open Module Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]
  {V : Type*} [AddCommGroup V] [Module ℝ V] {T : ℝ → End ℝ S} {α β : ℝ}

/-- In a family of regular operators that is continuous for relative bounds, a level that is an
eigenvalue of no operator over the interval, with either sign, is a gap level. -/
theorem isGapLevel_of_regularOperator {σ τ a : ℝ} (ha : 0 < a)
    (hreg : ∀ t ∈ Set.Icc σ τ, RegularOperator (T t))
    (hcont : ∀ t ∈ Set.Icc σ τ, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc σ τ] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖))
    (hgap : ∀ t ∈ Set.Icc σ τ, eigenspace ((T t).toPMap ⊤) a = ⊥ ∧
      eigenspace ((T t).toPMap ⊤) (-a) = ⊥) :
    IsGapLevel (fun t => (T t).toPMap ⊤) σ τ a := by
  refine ⟨ha, fun t ht => ⟨(hgap t ht).1, (hgap t ht).2,
    (hreg t ht).finiteDimensional_spectralSubspace _ _, fun x _ y _ hx hy => ?_⟩⟩
  obtain ⟨ε, hε, h⟩ := (hreg t ht).exists_pos_eigenCount_eq hx hy
  filter_upwards [hcont t ht ε hε, self_mem_nhdsWithin] with s hs hsI
  exact h _ (hreg s hsI) hs

/-- Near every parameter a continuous family of regular operators has a level that is, with either
sign, an eigenvalue of none of its operators. -/
theorem exists_pos_eventually_eigenspace_eq_bot {I : Set ℝ} {t : ℝ} (ht : RegularOperator (T t))
    (hcont : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[I] t, ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖)) :
    ∃ a, 0 < a ∧ ∀ᶠ s in 𝓝[I] t,
      eigenspace ((T s).toPMap ⊤) a = ⊥ ∧ eigenspace ((T s).toPMap ⊤) (-a) = ⊥ := by
  have := ht.finiteDimensional_spectralSubspace (-1) 1
  obtain ⟨a, ha, -, h1, h2, -⟩ :=
    exists_pos_le_forall_eigenspace_eq_bot ((T t).toPMap ⊤) ((T t).toPMap ⊤) (one_pos (α := ℝ))
  obtain ⟨ε, hε, hp⟩ := ht.exists_pos_eigenspace_eq_bot h1
  obtain ⟨δ, hδ, hn⟩ := ht.exists_pos_eigenspace_eq_bot h2
  refine ⟨a, ha, ?_⟩
  filter_upwards [hcont ε hε, hcont δ hδ] with s hs1 hs2
  exact ⟨hp _ hs1, hn _ hs2⟩

/-- **Existence of the spectral flow.** Let the eigenspaces of `D t`, for `t` in a compact
interval, be the images under an injective linear map of those of regular operators `T t` that
depend continuously on `t` for relative bounds. Then the family `D` has a spectral flow over the
interval. -/
theorem exists_isSpectralFlow_of_regularOperator (hαβ : α ≤ β) (e : S →ₗ[ℝ] V)
    (he : Function.Injective e) {D : ℝ → (V →ₗ.[ℝ] V)}
    (hD : ∀ t ∈ Set.Icc α β, ∀ μ, eigenspace (D t) μ = (eigenspace ((T t).toPMap ⊤) μ).map e)
    (hreg : ∀ t ∈ Set.Icc α β, RegularOperator (T t))
    (hcont : ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc α β] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖)) :
    ∃ n, IsSpectralFlow D α β n := by
  have key : ∀ t : Set.Icc α β, ∃ U : Set ℝ, ∃ a, IsOpen U ∧ (t : ℝ) ∈ U ∧ 0 < a ∧
      ∀ s ∈ U ∩ Set.Icc α β,
        eigenspace ((T s).toPMap ⊤) a = ⊥ ∧ eigenspace ((T s).toPMap ⊤) (-a) = ⊥ := by
    rintro ⟨t, ht⟩
    obtain ⟨a, ha, h⟩ := exists_pos_eventually_eigenspace_eq_bot (hreg t ht) (hcont t ht)
    obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp h
    exact ⟨U, a, hU, htU, ha, fun s hs => hsub hs⟩
  choose U a hU hmem ha hgap using key
  obtain ⟨u, hu0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  choose i hi using hsub
  have hgl : ∀ j, IsGapLevel D (u j : ℝ) (u (j + 1) : ℝ) (a (i j)) := fun j => by
    have hIcc : Set.Icc (u j : ℝ) (u (j + 1) : ℝ) ⊆ Set.Icc α β :=
      Set.Icc_subset_Icc (u j).2.1 (u (j + 1)).2.2
    refine IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD s (hIcc hs) μ)
      (isGapLevel_of_regularOperator (ha _) (fun s hs => hreg s (hIcc hs))
        (fun s hs ε hε => (hcont s (hIcc hs) ε hε).filter_mono (nhdsWithin_mono _ hIcc))
        fun s hs => hgap _ s ⟨?_, hIcc hs⟩)
    exact hi j (show (⟨s, hIcc hs⟩ : Set.Icc α β) ∈ Set.Icc (u j) (u (j + 1)) from hs)
  exact ⟨_, k, fun j => (u j : ℝ), fun j => a (i j), hu0, by simp [hk k le_rfl],
    fun j _ => ⟨hmono j.le_succ, hgl j⟩, rfl⟩

end SpectralFlow
