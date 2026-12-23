/-
The frames of the normal planes along lines that do not move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength

/-!
# Frames along still lines

Behind the pages a moving field follows given curves, and along them there is a frame of the normal
planes. If a curve does not move, then its frame does not, either.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.guideFrame_still`: **the frame does not move.**
-/

open HeegaardFloer Manifold Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- **The frame of the normal planes along a line that does not move** does not move, either. -/
theorem AlignedField.IsGuided.guideFrame_still {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
    {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ} (h : N.IsGuided K κ ℓ η q G ξ V) {j : Fin g ⊕ Fin g}
    (hξ : ∀ p, ξ j p = ξ j (0, p.2)) {t : ℝ} (ht : t < N.delay j) (s s' : ℝ) :
    let V₁ (x : ℝ × ℂ × ℝ) : ℂ × ℝ := if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x
    guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (s, t) =
      guideFrame (zeroSign j) (N.turn j) (ξ j) V₁ (s', t) := by
  intro V₁
  have h1 : ξ j (s, t) = ξ j (s', t) := (hξ _).trans (hξ (s', t)).symm
  have h2 : fderiv ℝ (ξ j) (s, t) = fderiv ℝ (ξ j) (s', t) := by
    have h3 := fderiv_comp_add_right (𝕜 := ℝ) (f := ξ j) (x := (s', t)) (s - s', 0)
    rw [show (fun p : ℝ × ℝ => ξ j (p + (s - s', 0))) = ξ j from funext fun p => by
      rw [hξ, hξ p, Prod.snd_add, add_zero]] at h3
    rw [h3, Prod.mk_add_mk, add_sub_cancel, add_zero]
  have h3 : guideField (ξ j) V₁ (s, t) = guideField (ξ j) V₁ (s', t) := by
    simp only [guideField, V₁]
    split_ifs with h0
    · rfl
    have ht : t ∈ Ioo 0 (N.delay j) := ⟨not_le.1 h0, ht⟩
    obtain ⟨k, hk, h4⟩ := (h.isGuide j).exists_smul_eq s t ht
    obtain ⟨k', hk', h5⟩ := (h.isGuide j).exists_smul_eq s' t ht
    have h6 := (h.isGuide j).turnSq_eq_one s t ht
    have h7 := (h.isGuide j).turnSq_eq_one s' t ht
    rw [h1, h2, ← h5] at h4
    rw [h1] at h6 ⊢
    have h8 := congrArg (turnSq (N.turn j (ξ j (s', t), t))) h4
    rw [turnSq_smul, turnSq_smul, h6, h7, mul_one, mul_one,
      pow_left_inj₀ hk.le hk'.le two_ne_zero] at h8
    rw [h8] at h4
    rw [h6, h7, smul_right_injective _ hk'.ne' h4]
  simp only [guideFrame, guidePart, guideSpeed, guideTurn, h1, h2, h3]

end SeibergWitten.HeegaardPlug
