/-
Wide strips over fine fields for the exchange of lines at rest.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PartnerStrips
import Canon.Lemmas.SeibergWitten.VortexSurface.RestingPartners
import Canon.Lemmas.SeibergWitten.VortexSurface.StripRestingBounds

/-!
# Wide strips for lines at rest

Over each fine field there is one wide strip with large bounds for all lines at rest: they can be
exchanged there, the paths of their limits are partners, and one number bounds their operators.

## Main result

* `SeibergWitten.HeegaardPlug.IsAligning.holds_exists_partnerStrip`: **the strip.**
-/

open FloerAnalysis SeibergWitten.VortexSurface
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {thin : ℕ → Set (S × ℝ)}
  {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {ε δ : ℕ → ℝ} {δ₀ : ℝ}

/-- **One wide strip for all lines at rest** over each fine field, with bounds that are at least
`k n s`. This number does not depend on the bound of the scale `s`. -/
theorem IsAligning.holds_exists_partnerStrip (hA : IsAligning F w A P ν ε δ δ₀) (hw : 0 < w)
    (k : ℕ → ∀ {d : ℝ}, FineScale w d → ℕ)
    (hk : ∀ (n : ℕ) {d : ℝ} (s : FineScale w d) (K : ℝ), k n { s with bound := K } = k n s) :
    HoldsWithScale F w A P ν ε δ fun {n _ _ _ _} s _ N => ∃ Z : StripSize g, N.IsStripSize s Z ∧
      N.IsExchangeScale s Z ∧ Z.toStripBounds.IsAtLeast (k n s) ∧
      Z.HasPartnerPaths.{0} vortexProfile Z.cutoff ∧ Z.HasRestingBounds vortexProfile Z.cutoff ∧
      ∃ η, IsEdgeCutoff Z.p₁ Z.q η := by
  have hf := (VortexLine.exists_isProfile (κ := 1 / 2) (by norm_num)).choose_spec
  refine ((hA.holds_exists_isStripSize hw (Q := fun Z η _ _ =>
    Z.HasPartnerPaths.{0} vortexProfile η ∧ Z.HasRestingBounds vortexProfile η) (fun B =>
      (exists_hasPartnerPaths B hf).and (exists_hasRestingBounds B hf)) k hk).and
        (holdsWithScale_exists_isEdgeCutoff hA hw)).mono ?_
  rintro n d H μ B s η N ⟨⟨Z, hZ, hN, hkZ, hP, hR⟩, h⟩
  exact ⟨Z, hZ, hN, hkZ, hP, hR, h hZ⟩

end SeibergWitten.HeegaardPlug
