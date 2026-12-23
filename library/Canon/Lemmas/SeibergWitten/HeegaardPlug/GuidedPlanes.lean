/-
The holomorphic surface behind the pages of an aligned field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinePlane

/-!
# Planes along guides

A moving field that follows a disc turns the lines behind the pages. The curves of the disc stay in
the strips in which this happens, the field has length one along them, and their surface is
holomorphic.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.mem_strip`: the curves stay in the strips.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_leftMul_eq`: the surface is holomorphic.
-/

open Complex Manifold Set SeibergWitten.VortexSurface HeegaardFloer
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.IsGuided

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- The curves stay in the strips. -/
theorem mem_strip (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (j : Fin g ⊕ Fin g) (s : ℝ) {t : ℝ}
    (ht : t ∈ Ioo 0 (N.delay j)) : (ξ j (s, t), t) ∈ N.strip η j := by
  have h1 := ((h.isGuide j).norm_curve_le s t ⟨ht.1.le, ht.2⟩).1
  have h2 : 0 < N.height j t := mul_pos (pow_pos hμ 2) (pow_pos (H.stretch_pos _) 2)
  have h3 := mul_lt_mul_of_pos_right h.mul_lt h2
  exact ⟨ht, by linarith [abs_nonneg (ξ j (s, t)).im, abs_nonneg (fderiv ℝ (ξ j) (s, t) (1, 0)).im]⟩

/-- **The surface behind the pages is holomorphic.** -/
theorem exists_leftMul_eq (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (j : Fin g ⊕ Fin g)
    (s t : ℝ) (ht : t ∈ Ioo 0 (N.delay j)) :
    let p := (ξ j (s, t), t)
    let ξ' := fderiv ℝ (ξ j) (s, t)
    let D (u : ℂ × ℝ) : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p u
    (G s).field (N.line j p) ⬝ᵥ (G s).field (N.line j p) = 1 ∧
      ∃ x y : ℝ, leftMul (G s).isFrame (G s).field (N.line j p) (0, D (ξ' (0, 1), 1)) =
        x • ((1, D (ξ' (1, 0), 0)) : ℝ × EuclideanSpace ℝ (Fin 3)) +
          y • (0, D (ξ' (0, 1), 1)) := by
  intro p ξ' D
  have hp := h.mem_strip hμ j s ht
  have hτ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have h1 := h.isLineMap j p hp
  have h2 := h.im_turn_pos j p hp
  obtain ⟨c, hc, hcv⟩ := (h.isGuide j).exists_smul_eq s t ht
  refine ⟨(h1.dotProduct_eq_turnSq (h.frame_eq s) hτ h2 (h.vector_field j s p hp)).trans
    ((h.isGuide j).turnSq_eq_one s t ht), h1.exists_leftMul_eq (h.frame_eq s) hτ h2
      (h.vector_field j s p hp) hc (hcv.trans ?_)⟩
  simp only [ofReal_neg, neg_mul, neg_neg, sub_eq_add_neg]
  rfl

end SeibergWitten.HeegaardPlug.AlignedField.IsGuided
