/-
The two slides of the closed way of a turn.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnWay

/-!
# The slides of a turn

In two parts of the closed way a line slides in a neck. Both slides have the same properties, and we
state them at once. A slide of variants of the field of the plug is a smooth family.

## Main definitions

* `SeibergWitten.HeegaardPlug.turnSlide`: the slides.
* `SeibergWitten.HeegaardPlug.turnPart`: the fields of the closed way along a slide.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsSlide.isVariantFamily`
* `SeibergWitten.HeegaardPlug.AlignedField.IsTurnWay.isSlide`
-/

open HeegaardFloer Manifold Set Topology
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The two slides of a turn that begins with the line of the point `x`. -/
def turnSlide (w x : ℝ) (u : Fin 2) (d : ℝ) : Slide := ![outSlide w d x, backSlide w d x] u

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}

/-- The fields of the closed way `K` along its slide `u`. -/
def turnPart (K : ℝ × ℝ → ExactField o) (u : Fin 2) : ℝ → ExactField o := partOfWay K (![1, 4] u)

theorem turnPart_of_mem {K : ℝ × ℝ → ExactField o} {u : Fin 2} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    turnPart K u s = K (![1, 4] u + s, 0) := by
  rw [turnPart, partOfWay, projIcc_of_mem _ hs]

namespace AlignedField

/-- **Slides of variants** are families of variants. -/
theorem IsSlide.isVariantFamily [T2Space M] [CompactSpace M] {j : Fin g ⊕ Fin g} {E : Slide}
    {Θ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K : ℝ → ExactField o} (h : N.IsSlide j E Θ K) {l ζ : ℝ}
    (hK : ∀ s, F.IsVariant A (K s) l ζ) : F.IsVariantFamily A l ζ K := by
  have h1 {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) : IsMildPath (K ∘ γ) := by
    have h2 := h.isIsotopy.1.comp (hγ.contMDiff.prodMap contMDiff_id)
    exact (hK 0).hasMildZeros.isMildPath_const.of_pullback_eq (Φ := Θ ∘ γ) h2
      (fun s => o.preserves_of_diffeomorph_family Θ h.isIsotopy.1 h.isIsotopy.2.1 (γ s))
      (by simpa only [Function.comp, h.frame_eq] using isFrameFamily_const (K 0).isFrame)
      fun s => h.pullback_form (γ s)
  refine ⟨hK, fun i k => ?_, fun i => ?_, h1⟩
  · simp only [h.frame_eq]
    exact (contMDiff_frameMatrix F.isFrame (K 0).isFrame i k).comp contMDiff_snd
  · have h2 := contMDiff_pi_space.1 (h1 contDiff_id).isSmoothFunctionFamily_form
    have h3 (k : Fin 3) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix (K 0).isFrame F.frame p.2 i k :=
      (contMDiff_frameMatrix (K 0).isFrame F.isFrame i k).comp contMDiff_snd
    refine (contMDiff_finsetSum (t := Finset.univ) fun k _ => (h2 k).mul (h3 k)).congr fun p => ?_
    rw [← sum_frameMatrix_smul (K 0).isFrame F.frame i p.2, form_sum_smul]
    simp only [dotProduct, Function.comp, h.frame_eq]
    rfl

namespace IsTurnWay

variable {y : SymmetricProductSpace S g} {x : Fin g ⊕ Fin g → ℝ} {j : Fin g ⊕ Fin g} {ζ : ℝ}
  {G G₀ G₁ : ExactField o} {Θ : Fin 3 → ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
  (h : N.IsTurnWay y x j ζ G G₀ G₁ Θ K K') (u : Fin 2)

include h

theorem isSlide : N.IsSlide j (turnSlide w (x j + w) u d) (Θ u.succ) (turnPart K u) := by
  fin_cases u
  exacts [h.isSlide_out, h.isSlide_back]

/-- The first slide begins with the lines of a still field, and the second one ends with such
lines. -/
theorem isStillAt : N.IsStillAt j (turnSlide w (x j + w) u d) (turnPart K u) y
    (![Function.update x j (x j + w), x] u) (![G₁, G₀] u) (![0, 1] u) := by
  fin_cases u
  exacts [h.isStillAt_out, h.isStillAt_back]

theorem exists_leadsToSlide : ∃ Ψ, N.LeadsToSlide j (turnSlide w (x j + w) u d) (x j + w) G₁
    (turnPart K u 0) Ψ := by
  fin_cases u
  exacts [h.exists_leadsToSlide_out, h.exists_leadsToSlide_back]

theorem exists_rising_slide : ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧ ∀ s,
    ∀ z ∉ interior F.screen, (turnPart K u s).field z ≠ 0 →
      0 < (turnPart K u s).gradient f z ⬝ᵥ (turnPart K u s).field z := by
  obtain ⟨f, hf, h⟩ := h.exists_rising
  refine ⟨f, hf, fun s => h s _ ?_⟩
  fin_cases u
  exacts [.inl rfl, .inr (.inl rfl)]

theorem isVariant_slide (s : ℝ) : F.IsVariant A (turnPart K u s) L ζ :=
  h.isVariantFamily.isVariant _

theorem isVariantFamily_slide [T2Space M] [CompactSpace M] :
    F.IsVariantFamily A L ζ (turnPart K u) :=
  (h.isSlide u).isVariantFamily (h.isVariant_slide u)

theorem isMildPath_slide [T2Space M] [CompactSpace M] : IsMildPath (turnPart K u) :=
  (h.isVariantFamily_slide u).isMildPath contDiff_id

end IsTurnWay

end AlignedField

end SeibergWitten.HeegaardPlug
