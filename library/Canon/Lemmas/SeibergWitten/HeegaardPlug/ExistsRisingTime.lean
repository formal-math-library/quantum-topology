/-
Functions that grow along aligned fields, off some closed pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedTime

/-!
# Functions that grow along aligned fields

An aligned field is a field with turned handles: no point of a handle is turned. So the functions
that grow along all fields with turned handles grow along it.

## Main result

* `SeibergWitten.HeegaardPlug.IsThinning.exists_rising`: the functions.
-/

open Manifold Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w d : ℝ}

/-- **A function that grows along an aligned field** everywhere but on some closed pages. -/
theorem IsThinning.exists_rising {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} (hF : IsThinning F) (hD : IsPlugDiagram a b c T)
    (ht : (F 0).HasTime) (hd : ∀ x, (F 0).field x ≠ 0 → 0 < (F 0).density x) (_hw : 0 < w)
    (H : Handle w d) {B : ℝ} (hB : H.core < B) :
    ∀ᶠ μ in 𝓝[>] (0 : ℝ), ∀ (n : ℕ) (A : Set M) (P : Fin g ⊕ Fin g → ℂ → S)
      (ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ) (ε δ : ℝ) (N : AlignedField (F n) A H P ν ε δ μ B),
      N.IsFlat (F 0).scale (Sum.elim (F 0).lower (F 0).upper) → ∃ τ : M → ℝ,
        ContMDiff (𝓡 3) 𝓘(ℝ) ∞ τ ∧
          ∀ x ∉ interior (F n).screen, N.field x ≠ 0 → 0 < N.gradient τ x ⬝ᵥ N.field x := by
  refine (hF.exists_rising_of_hasTurnedHandles hD ht hd H (lt_add_one H.core) hB
    (H.core_pos.trans hB)).mono fun μ h n A P ν ε δ N hN => ?_
  obtain ⟨τ, hτ, h⟩ := h n A P ν ε δ N hN
  refine ⟨τ, hτ, h N.toExactField N.toExactField ⟨rfl, fun x _ => by simp, fun j p hp => ?_,
    fun j p hp => ?_⟩ rfl⟩
  all_goals
    obtain rfl := norm_le_zero_iff.1 hp.1
    obtain h1 | h1 := hp.2
    · simp [(H.radius_pos zero_le_one).not_ge] at h1
    · simp only [PiLp.zero_apply, abs_zero] at h1
      linarith [H.core_pos]

end SeibergWitten.HeegaardPlug
