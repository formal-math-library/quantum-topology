import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# A lower bound for the index, face by face

A face with several essential curves costs no more in the index than their crossings, and one with
a single essential curve two more, so lower bounds for the crossings give one for the index.

## Main results

* `Canon.Sutured.Piece.two_mul_finsum_le_levelIndex`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [T2Space N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {P : Piece N} {z : N → ℝ} {r : ℝ}

/-- Twice a weight of the essential curves is no more than the index, if each curve crosses twice
its weight and one that is alone in its face twice more. -/
theorem two_mul_finsum_le_levelIndex (hl : P.IsRegularLevel z r)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (w : Set N → ℕ)
    (hw : ∀ c ∈ P.essentialCurves z r, 2 * w c ≤ P.minCrossing c)
    (hone : ∀ F ∈ P.pattern.kept (z ⁻¹' {r}), ∀ c ∈ P.essentialCurves z r, c ⊆ F →
      (∀ c' ∈ P.essentialCurves z r, c' ⊆ F → c' = c) → 2 * w c + 2 ≤ P.minCrossing c) :
    2 * (∑ᶠ c ∈ P.essentialCurves z r, (w c : ℤ)) ≤ P.levelIndex z r := by
  classical
  have hE := hl.finite_essentialCurves hz
  have hK := hl.finite_keptFaces hz
  have hface : ∀ c ∈ P.essentialCurves z r, ∃ F ∈ P.pattern.kept (z ⁻¹' {r}), c ⊆ F := fun c hc =>
    let ⟨F, hF, hcF⟩ := Pattern.exists_face_superset (p := P.pattern) (L := z ⁻¹' {r})
      (fun x (hx : P.height x = 0) => hx.ge) hc.1
    ⟨F, ⟨hF, c, hc, hcF⟩, hcF⟩
  choose! face hfK hfc using hface
  have huniq : ∀ F ∈ P.pattern.kept (z ⁻¹' {r}), ∀ c ∈ P.essentialCurves z r, c ⊆ F → face c = F :=
    fun F hF c hc hcF => by
      obtain ⟨γ, -, hγ⟩ := hl.exists_circle hz hc.1
      exact Pattern.eq_of_mem_faces (L := z ⁻¹' {r}) (hfK c hc).1 hF.1
        (hfc c hc (hγ ▸ mem_range_self 1))
        (hcF (hγ ▸ mem_range_self 1))
  have hcard : ∀ F ∈ hK.toFinset, 4 ≤ ∑ c ∈ hE.toFinset with face c = F,
      ((P.minCrossing c : ℤ) + 2 - 2 * w c) := by
    intro F hF
    rw [Finite.mem_toFinset] at hF
    obtain ⟨c, hc, hcF⟩ := hF.2
    have hmem : ∀ {c'}, c' ∈ {c ∈ hE.toFinset | face c = F} ↔
        c' ∈ P.essentialCurves z r ∧ c' ⊆ F := fun {c'} => by
      simp only [Finset.mem_filter, Finite.mem_toFinset]
      exact ⟨fun h => ⟨h.1, h.2 ▸ hfc c' h.1⟩, fun h => ⟨h.1, huniq F hF c' h.1 h.2⟩⟩
    have hnn : ∀ c' ∈ {c ∈ hE.toFinset | face c = F},
        (2 : ℤ) ≤ (P.minCrossing c' : ℤ) + 2 - 2 * w c' := fun c' h => by
      have := hw c' (hmem.1 h).1
      omega
    rcases Finset.eq_singleton_or_nontrivial (hmem.2 ⟨hc, hcF⟩) with h | h
    · rw [h, Finset.sum_singleton]
      have := hone F hF c hc hcF fun c' h₁ h₂ =>
        Finset.mem_singleton.1 (h.subset (hmem.2 ⟨h₁, h₂⟩))
      omega
    · have h2 := Finset.one_lt_card_iff_nontrivial.2 h
      have h3 := Finset.card_nsmul_le_sum _ _ 2 hnn
      rw [nsmul_eq_mul] at h3
      have : (2 : ℤ) ≤ (({c ∈ hE.toFinset | face c = F} : Finset _).card : ℤ) := by
        exact_mod_cast h2
      linarith
  have hsum := Finset.sum_le_sum hcard
  rw [Finset.sum_fiberwise_of_maps_to
      (fun c hc => hK.mem_toFinset.2 (hfK c (hE.mem_toFinset.1 hc))),
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [levelIndex, Pattern.index, finsum_mem_eq_finite_toFinset_sum _ hE,
    finsum_mem_eq_finite_toFinset_sum _ hE,
    Set.ncard_eq_toFinset_card _ hK]
  linarith

end Canon.Sutured.Piece

end
