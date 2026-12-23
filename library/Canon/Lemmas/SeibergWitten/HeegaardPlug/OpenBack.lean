/-
Open sets between the flat balls about the zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsPageCutoff

/-!
# Open sets behind the pages

The points of a flat ball that are behind the pages form a closed set. In a larger ball it has a
neighbourhood that contains points of the pages up to a small depth only.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isOpen_back`
-/

open Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

/-- **Open sets behind the pages**: between the flat balls of radius `r / 2` and those of radius `r`
there is an open set. It contains points of the pages up to a small depth only. -/
theorem PlugField.exists_isOpen_back [T2Space M] [CompactSpace M] {thin₀ : Set (S × ℝ)}
    (F₀ : PlugField o ι a b c thin₀ T L) (hD : IsPlugDiagram a b c T) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, ∀ {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L} {A : Set M}
      {w d : ℝ} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
      {ε δ μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B), F.winding = F₀.winding →
      ε ∈ Ioo 0 (1 / 16) → ∀ ℓ ∈ Ioo 0 (1 / 16), let φ := Sum.elim F₀.lower F₀.upper
        ∃ W, IsOpen W ∧ N.back (r / 2) 0 φ ⊆ W ∧ W ⊆ N.back r ℓ φ := by
  obtain ⟨r₀, hr₀, h⟩ := F₀.exists_isPageCutoff hD
  refine ⟨r₀, hr₀, fun r hr thin F A w d H P ν ε δ μ B N hF hε ℓ hℓ => ?_⟩
  have hℓ0 : 0 < ℓ := hℓ.1
  obtain ⟨k, hk⟩ := h r hr N hF hε ℓ hℓ 0 0 fun j z hz => absurd hz (abs_nonneg _).not_gt
  have h1 (t : ℝ) (ht : -ℓ / 4 ≤ t) : Real.smoothTransition (4 * t / ℓ + 2) = 1 := by
    refine Real.smoothTransition.one_of_one_le ?_
    linarith [(le_div_iff₀ hℓ0).2 (show -1 * ℓ ≤ 4 * t by linarith)]
  obtain ⟨h2, h3, -⟩ := hk (fun t => Real.smoothTransition (4 * t / ℓ + 2))
    (Real.smoothTransition.contDiff.comp (by fun_prop))
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun t ht => Real.smoothTransition.zero_of_nonpos
      (by linarith [(div_le_iff₀ hℓ0).2 (show 4 * t ≤ -2 * ℓ by linarith)]))
    ⟨-ℓ / 4, by linarith, fun t ht => (h1 t ht).trans (h1 0 (by linarith)).symm⟩
  refine ⟨_, isOpen_ne_fun h2.contMDiff.continuous continuous_const, fun x hx => ?_,
    fun x hx => not_not.1 fun h4 => hx (h2.eq_zero x h4)⟩
  exact ((h3 x hx).trans (h1 0 (by linarith))).trans_ne one_ne_zero

end SeibergWitten.HeegaardPlug
