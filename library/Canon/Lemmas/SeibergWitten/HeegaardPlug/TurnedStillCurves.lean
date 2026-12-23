/-
The curves of lines that do not move, in other frames over the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EndTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StillCurves
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# Curves of lines at rest in other frames

Over the pages, the functions on the wide strip of a curve can be read in other unitary frames. We
show that the curves of lines at rest remain such curves, with other frames for the motions of the
points in the pages.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.turned`: **curves in other frames.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsStillCurve.turned_wholeTurn`: whole turns.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation HeegaardFloer Manifold Set
open SeibergWitten.VortexSurface
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {G : ExactField o} {x : SymmetricProductSpace S g}
  {W : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x} {ξ h : Fin g ⊕ Fin g → ℝ → ℝ}
  {X : WideCurve M g}

/-- **Curves of lines at rest in other frames** `l`, which are unitary and one off the pages. -/
theorem IsStillCurve.turned (hX : N.IsStillCurve s G x W ξ h X) (hε : ε < 1 / 2) (hμ : 0 < μ)
    (hd : 0 ≤ d) {l : ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hl : IsUnitaryFrame l)
    {W' : ℝ → (Fin g → ℂ) → TangentSpace 𝓘(ℝ, Fin g → ℂ) x}
    (hW : ∀ z ∈ Icc (0 : ℝ) 1, ∀ v, W' (discPlace ε μ z).re v = W (discPlace ε μ z).re (l z v)) :
    N.IsStillCurve s G x W' ξ h (X.turned l) := by
  have h1 {y : M} {z : ℝ} (h : X.π (0, y) = z) (b : EuclideanSpace ℂ (Fin g)) :
      (X.turned l).L (0, y) b = X.L (0, y) (onHermitian (l z) b) := by
    change X.L (0, y) (onHermitian (l (X.π (0, y)).re) b) = _
    rw [h, ofReal_re]
  have h2 {j : Fin g ⊕ Fin g} {z : ℝ} (h : (edgeCoord (zeroSign j) z).re < 0) : l z = 1 := by
    refine hl.eq_one fun h3 => ?_
    rw [edgeCoord, ofReal_re] at h
    obtain h4 | h4 := zeroSign_eq j <;> rw [h4] at h
    exacts [by linarith [h3.2], by linarith [h3.1]]
  have h3 {y : M} {z : ℝ} (h : X.π (0, y) = z) (hz : l z = 1) (b : EuclideanSpace ℂ (Fin g)) :
      (X.turned l).L (0, y) b = X.L (0, y) b := by
    rw [h1 h, hz]
    rfl
  have h4 {y : M} (hL : (X.turned l).L (0, y) ≠ 0 ∨ (X.turned l).L' (0, y) ≠ 0) :
      X.L (0, y) ≠ 0 ∨ X.L' (0, y) ≠ 0 :=
    hL.imp (fun h h5 => h (by change X.L (0, y) ∘L _ = 0; rw [h5, ContinuousLinearMap.zero_comp]))
      fun h h5 => h (by change X.L' (0, y) ∘L _ = 0; rw [h5, ContinuousLinearMap.zero_comp])
  exact { hX with
    page z hz φ hφ y r hy h0 := by
      obtain ⟨e1, e2, e3⟩ := hX.page z hz hφ hy h0
      refine ⟨e1, e2, fun b => ?_⟩
      rw [hW z hz]
      exact (h1 e2 b).trans (e3 _)
    line j z hz := by
      obtain ⟨e1, e2, e3, e4⟩ := hX.line j z hz
      exact ⟨e1, e2, e3, fun b => (h3 e2 (h2 hz.2) b).trans (e4 b)⟩
    axis j z hz := by
      obtain ⟨e1, e2, e3, e4⟩ := hX.axis j z hz
      refine ⟨e1, e2, e3, fun b => (h3 e2 (h2 (hz.2.trans_lt ?_)) b).trans (e4 b)⟩
      rw [AlignedField.axisPlace, Pi.zero_apply, mul_zero, zero_sub]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (N.delay_pos hμ hd j)) (by linarith)
    field_eq h0 hL := hX.field_eq h0 (h4 hL)
    cases h0 hL := hX.cases h0 (h4 hL) }

/-- Whole turns in the middle of the pages. -/
theorem IsStillCurve.turned_wholeTurn (hX : N.IsStillCurve s G x W ξ h X) (hε : ε ∈ Icc 0 (1 / 4))
    (hμ : μ ∈ Ioc 0 1) (hd : 0 ≤ d) (k : ℤ) :
    N.IsStillCurve s G x (fun t v => W t (middleTurn k t v)) ξ h
      (X.turned fun t => middleTurn k (discPlace ε μ t).re) :=
  hX.turned (by linarith [hε.2]) hμ.1 hd (isUnitaryFrame_wholeTurn k hε ⟨hμ.1.le, hμ.2⟩)
    fun _ _ _ => rfl

end SeibergWitten.HeegaardPlug.AlignedField
