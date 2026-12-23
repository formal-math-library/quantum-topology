import Canon.Braid.LabelledClosure
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.Soergel.Singular.Outer.Invariance
import Canon.QuantumInvariant.ClosureSurgery

/-!
# A closable coloured word and the framed closure of its labelled closure

A labelled closure of a word, with the writhes of its components as framings, is the framed
closure of the word; the components are labelled by the cycles of the permutation, and the colour
of a slot is that of the base slot of its component.

## Main results

* `Soergel.Singular.exists_isFramedClosure_of_isLabelledClosure`.
-/

noncomputable section

open scoped Manifold

namespace Soergel.Singular

/-- **A labelled closure as a framed closure**, with the colours of the slots read from the
components. -/
theorem exists_isFramedClosure_of_isLabelledClosure {n m : ℕ} {μ : Fin n → ℕ}
    {w : List (Fin (n - 1) × Bool)} (h : endColours w μ = μ) {f : Fin m → Fin n}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : Braid.IsLabelledClosure w f L) :
    ∃ (φ : Fin m → ℤ) (lab : Fin n → Fin m) (e : Fin m → ReshetikhinTuraev.Component w),
      Braid.IsFramedClosure w ⟨L.toSphere, φ⟩ e ∧
        (∀ x, e (lab x) = ReshetikhinTuraev.Component.mk w x) ∧
          ∀ x, μ x = μ (f (lab x)) := by
  obtain ⟨C, hC, hCL⟩ := hL
  obtain ⟨lab, -, -, hcyc⟩ := exists_label hC
  refine ⟨fun c => ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
      (ReshetikhinTuraev.Component.mk w (f c)), lab,
    fun c => ReshetikhinTuraev.Component.mk w (f c),
    ⟨f, C, hC, hCL.symm.toSphere, fun c => rfl, fun c => rfl⟩,
    fun x => (ReshetikhinTuraev.Component.mk_eq_mk_iff w _ _).2 (hcyc x),
    fun x => eq_of_sameCycle (colour_strandPerm_of_endColours_eq h) (hcyc x)⟩

end Soergel.Singular
