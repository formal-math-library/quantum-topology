/-
The directions along the copies in one turn about a handle.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugDirections
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StraightStops

/-!
# Directions along copies

In one turn about a handle a fine field moves through copies of itself.  Its directions are turned
to those of the field of the plug, and these to the directions of the aligned field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.exists_copyDirections`
-/

open Manifold FurtherProofs.MonopoleKnot Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G₀ Z₀ Z₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}

/-- **The directions along the copies** and those of the field of the plug and of the aligned field
are smooth, and those which follow each other are nowhere opposite.  At the ends the field of the
way or that of the plug has the direction of the aligned field. -/
theorem AlignedField.IsTurnWay.exists_copyDirections (h : N.IsTurnWay y x j ζ G₀ Z₀ Z₁ Θ K K')
    (h₁ : N.HasBentNecks Z₁)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hH : H.core < B) (hB' : 1 / 10 < B) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hψ₁ : ∀ v, ψ v ∈ Icc (0 : ℝ) 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1) :
    let k (v : ℝ) := N.exchangeUnit (K (3 + ψ v, 0)).field
    let f (v : ℝ) := N.exchangeUnit (F.inFrame (K (3 + ψ v, 0))).field
    let n (v : ℝ) := N.exchangeUnit (N.inFrame (K (3 + ψ v, 0))).field
    (IsSmoothFunctionFamily k ∧ IsSmoothFunctionFamily f ∧ IsSmoothFunctionFamily n) ∧
      (∀ v : ℝ, v = 0 ∨ v = 1 → ∀ q, k v q = n v q ∨ f v q = n v q) ∧
      ∃ κ > 0, (∀ v q, κ ≤ 1 + f v q ⬝ᵥ k v q ∧ κ ≤ 1 + n v q ⬝ᵥ f v q) ∧
        ∀ v : ℝ, v = 0 ∨ v = 1 → ∀ q, κ ≤ 1 + n v q ⬝ᵥ k v q := by
  intro k f n
  have h2 {X : ℝ → M → Fin 3 → ℝ} (hX : IsSmoothFunctionFamily X) :
      IsSmoothFunctionFamily fun v => X (3 + ψ v) :=
    hX.comp (((contDiff_const.add hψ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨h3, h4, h5⟩ := h.isSmoothFunctionFamily_exchangeUnit hH hB'
  obtain ⟨κ, hκ, h6⟩ := h.exists_le_exchangeUnit_plug hH
  have h7 (v : ℝ) (hv : v = 0 ∨ v = 1) (q) : k v q = n v q ∨ f v q = n v q :=
    h.exchangeUnit_eq_or h₁ hB (hv.imp (by rintro rfl; rw [hψ0, add_zero]) (by
      rintro rfl; rw [hψ1]; norm_num)) q
  have h8 (v : ℝ) (q) := h6 (3 + ψ v) ⟨by linarith [(hψ₁ v).1], by linarith [(hψ₁ v).2]⟩ q
  refine ⟨⟨h2 h3, h2 h4, h2 h5⟩, h7, min κ 1, lt_min hκ one_pos, fun v q =>
    ⟨(min_le_left _ _).trans (h8 v q).1, (min_le_left _ _).trans (h8 v q).2⟩, fun v hv q => ?_⟩
  rcases h7 v hv q with h9 | h9
  · rw [h9]
    refine (min_le_right _ _).trans (le_add_of_nonneg_right ?_)
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  · rw [← h9]
    exact (min_le_left _ _).trans (h8 v q).1

end SeibergWitten.HeegaardPlug
