/-
Families of open embeddings prescribed on coordinate hyperplanes.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Kan.Step
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Families prescribed on coordinate hyperplanes

Families of open embeddings given on the coordinate hyperplanes of `ι → ℝ`, agreeing where two of
them meet, are the restrictions of one family: the hyperplanes are filled one after the other.

## Main definitions

* `Topology.hyperplaneProj i`: the projection which sets the coordinate `i` to zero.

## Main results

* `Topology.IsotopyExtensionIn.exists_family_on_hyperplanes`.
-/

open Set

noncomputable section

namespace Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The projection which sets one coordinate to zero. -/
def hyperplaneProj (i : ι) : (ι → ℝ) →L[ℝ] ι → ℝ :=
  ContinuousLinearMap.pi fun j => if j = i then 0 else ContinuousLinearMap.proj j

omit [Fintype ι] in
theorem hyperplaneProj_apply (i : ι) (u : ι → ℝ) (j : ι) :
    hyperplaneProj i u j = if j = i then 0 else u j := by
  simp only [hyperplaneProj, ContinuousLinearMap.pi_apply]
  split_ifs <;> simp

omit [Fintype ι] in
@[simp] theorem hyperplaneProj_self (i : ι) (u : ι → ℝ) : hyperplaneProj i u i = 0 := by
  simp [hyperplaneProj_apply]

omit [Fintype ι] in
theorem hyperplaneProj_eq_self {i : ι} {u : ι → ℝ} (h : u i = 0) : hyperplaneProj i u = u := by
  funext j
  rw [hyperplaneProj_apply]
  split_ifs with hj
  · rw [hj, h]
  · rfl

theorem norm_hyperplaneProj_le (i : ι) (u : ι → ℝ) : ‖hyperplaneProj i u‖ ≤ ‖u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 fun j => ?_
  rw [hyperplaneProj_apply]
  split_ifs
  · simp
  · exact norm_le_pi_norm u j

variable {X Y : ConicallySmoothStratifiedSpace}

/-- Compatible families on coordinate hyperplanes are the restrictions of one family. -/
theorem IsotopyExtensionIn.exists_family_on_hyperplanes [SigmaCompactSpace X.carrier]
    [Nonempty ι] (hY : IsotopyExtensionIn Y univ) {D : ι → (ι → ℝ) × X.carrier → Y.carrier}
    (hD : ∀ i, IsOpenEmbeddingFamily (ι → ℝ) (D i))
    (hDπ : ∀ i u x, D i (hyperplaneProj i u, x) = D i (u, x))
    (hcompat : ∀ i k u x, u i = 0 → u k = 0 → D i (u, x) = D k (u, x)) :
    ∃ F, IsOpenEmbeddingFamily (ι → ℝ) F ∧ ∀ i u x, u i = 0 → F (u, x) = D i (u, x) := by
  classical
  suffices h : ∀ s : Finset ι, ∃ F, IsOpenEmbeddingFamily (ι → ℝ) F ∧
      ∀ i u x, u = 0 ∨ (i ∈ s ∧ u i = 0) → F (u, x) = D i (u, x) by
    obtain ⟨F, hF, hFD⟩ := h Finset.univ
    exact ⟨F, hF, fun i u x hu => hFD i u x (Or.inr ⟨Finset.mem_univ i, hu⟩)⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨fun z => D i₀ (0, z.2), (hD i₀).pullback (A := fun _ => (0 : ι → ℝ)) contDiff_const,
      fun i u x hu => ?_⟩
    obtain rfl : u = 0 := hu.resolve_right fun h => Finset.notMem_empty i h.1
    exact hcompat i₀ i 0 x rfl rfl
  | insert a s _ ih =>
    obtain ⟨F, hF, hFD⟩ := ih
    let O : Set (ι → ℝ) := {u | u = 0 ∨ ∃ i ∈ s, u i = 0}
    have hO : ∀ u ∈ O, ∀ τ : ℝ, τ • u ∈ O := fun u hu τ => by
      rcases hu with rfl | ⟨i, hi, hu⟩
      exacts [Or.inl (smul_zero τ), Or.inr ⟨i, hi, by simp [hu]⟩]
    have hOπ : ∀ u ∈ O, hyperplaneProj a u ∈ O := fun u hu => by
      rcases hu with rfl | ⟨i, hi, hu⟩
      exacts [Or.inl (map_zero _), Or.inr ⟨i, hi, by simp [hyperplaneProj_apply, hu]⟩]
    obtain ⟨G, hG, hGO, hGD⟩ := hF.exists_correct hY (hD a) (fun u =>
      hyperplaneProj_eq_self (hyperplaneProj_self a u)) (norm_hyperplaneProj_le a) (hDπ a)
      (O := O) (Or.inl rfl) hO hOπ fun u hu x => by
        rcases hu with rfl | ⟨i, hi, hu⟩
        · rw [map_zero, hFD a 0 x (Or.inl rfl)]
        · have hu' : hyperplaneProj a u i = 0 := by simp [hyperplaneProj_apply, hu]
          rw [hFD i _ x (Or.inr ⟨hi, hu'⟩), hcompat i a _ x hu' (hyperplaneProj_self a u), hDπ]
    refine ⟨G, hG, fun i u x hu => ?_⟩
    rcases hu with rfl | ⟨hi, hu⟩
    · rw [hGO 0 (Or.inl rfl), hFD i 0 x (Or.inl rfl)]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [← hGD u x, hyperplaneProj_eq_self hu]
      · rw [hGO u (Or.inr ⟨i, hi, hu⟩), hFD i u x (Or.inr ⟨hi, hu⟩)]

end Topology
