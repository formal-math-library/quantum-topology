/-
The time behind the edges of the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrontInterior
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LinesInBalls

/-!
# The time behind the pages

The lines of an aligned field leave the pages at the time `ε` before they would come to a zero. In
the flat ball about the zero we count the time from there.

## Main definition

* `SeibergWitten.HeegaardPlug.backTime`: the time behind the edges of the pages.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatLines.backTime_line`: the time on the lines.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The time behind the edges of the pages near a zero of the sign `σ`, for the time `τ`. It is `ε`
at the zero. -/
def backTime (σ ε : ℝ) (τ : ℂ × ℝ → ℝ) (q : ℂ × ℝ) : ℝ := ε - σ * (τ q - (3 - σ) / 2)

variable {σ ε : ℝ} {τ : ℂ × ℝ → ℝ}

theorem contDiffOn_backTime {s : Set (ℂ × ℝ)} (hτ : ContDiffOn ℝ ∞ τ s) :
    ContDiffOn ℝ ∞ (backTime σ ε τ) s :=
  contDiffOn_const.sub (contDiffOn_const.mul (hτ.sub contDiffOn_const))

theorem fderiv_backTime_neg {q v : ℂ × ℝ} (hτ : DifferentiableAt ℝ τ q)
    (h : 0 < σ * fderiv ℝ τ q v) : fderiv ℝ (backTime σ ε τ) q v < 0 := by
  have h1 := ((hτ.hasFDerivAt.sub_const ((3 - σ) / 2)).const_mul σ).const_sub ε
  have h2 : fderiv ℝ (backTime σ ε τ) q = -(σ • fderiv ℝ τ q) := h1.fderiv
  rw [h2]
  exact neg_lt_zero.2 h

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin₀ : Set (S × ℝ)} {T L w d : ℝ}
  {F₀ : PlugField o ι a b c thin₀ T L} {F : PlugField o ι a b c thin T L} {A : Set M}
  {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {δ r μ B : ℝ}

/-- **The time on the lines behind the pages** near the edges of the pages. -/
theorem AlignedField.HasFlatLines.backTime_line {N : AlignedField F A H P ν ε δ μ B}
    (hN : N.HasFlatLines F₀.scale r (Sum.elim F₀.lower F₀.upper)) (hD : IsPlugDiagram a b c T)
    (hpage : F.page = F₀.page) (hw : 0 < w) (hd : 0 ≤ d) (hμ : 0 < μ) (hδ : 0 ≤ δ)
    (hr : r ^ 2 + (w * r / (π * F₀.scale ^ 2)) ^ 2 < 1) {j : Fin g ⊕ Fin g}
    (hτ : ContDiffOn ℝ ∞ τ (Sum.elim F₀.lower F₀.upper j).source) (hτ0 : τ 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ p ∈ (Sum.elim F₀.lower F₀.upper j).source,
      F₀.winding (Sum.elim F₀.lower F₀.upper j p) = exp (2 * π / T * (τ p * I)))
    {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (μ / 16)) :
    backTime (zeroSign j) ε τ ((Sum.elim F₀.lower F₀.upper j).symm (N.line j p)) = p.2 := by
  have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
  have h1 := (hN.exists_flatPoint F₀.isFlatZero F₀.scale_pos hw hr j (p := p)
    ⟨⟨hp.1.1, hp.1.2.trans (by nlinarith [N.lt_delay j])⟩, hp.2⟩).1
  have hz := hp.2.trans_le (mul_exp_max_le hδ hμ _)
  have h2 := N.page_mem j p.1 p.2 hz hp.1
  have h3 := N.line_eq_page j p.1 p.2 hz hp.1
  rw [hpage] at h2 h3
  have h4 := PlugField.time_page hD.lt h2 (h3 ▸ F₀.target_subset j h1)
  have h5 := PlugField.time_eq_of_continuousOn hD hτ.continuousOn hτ0 hτF
    ((Sum.elim F₀.lower F₀.upper j).map_target h1)
  have h6 : τ ((Sum.elim F₀.lower F₀.upper j).symm (N.line j p)) =
      3 / 2 - zeroSign j * (1 / 2 - ε + p.2) := h5.symm.trans ((congrArg F₀.time
        (((Sum.elim F₀.lower F₀.upper j).right_inv h1).trans h3)).trans h4)
  rw [backTime, h6]
  linear_combination (p.2 - ε) * hσ

end SeibergWitten.HeegaardPlug
