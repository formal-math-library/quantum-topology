/-
The complexes of the data of monopole Floer theory exist.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.Levels.LowDegrees
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.MonopoleFloer.Levels.RegularComplex
import Canon.Lemmas.MonopoleFloer.Reducible.ExactConstant
import Canon.Lemmas.MonopoleFloer.Stable.SmallChanges

/-!
# Complexes exist

Let the perturbation of the monopole equations be a constant one-form.  There are admissible
perturbations near it, and if the degrees of its reducible zeros are large, the classes in lower
degrees make a complex.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.complexes_nonempty`: the complexes of a path of data.
-/

open scoped ContDiff
open Filter Manifold MonopoleFloer Set
open SeibergWitten (imQCLM)

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace SliceDatum

variable {D : SliceDatum} {N : ℕ}

/-- The period of the degrees does not depend on the perturbation. -/
theorem HasDegreePeriod.perturb (hN : D.HasDegreePeriod N)
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) : (D.perturb hq).HasDegreePeriod N := by
  obtain ⟨o, e, he⟩ := Manifold.FrameHodge.exists_orientedFrame D.isLocalFrameOn
  exact (hasDegreePeriod_iff (D := D.perturb hq) e he).2 ((hasDegreePeriod_iff e he).1 hN)

/-- **The complexes of near admissible data**, in low degrees. -/
theorem HasHighReducibles.exists_isComplex {m : ℤ} (h : D.HasHighReducibles m)
    {c₀ : D.Slice → Fin 3 → ℝ} (hc₀ : D.perturbation = fun _ => (c₀, 0))
    (hN : D.HasDegreePeriod N) {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    (hq : IsTame D.isLocalFrameOn D.field q) (hch : D.IsSmallChange (3 + ‖imQCLM‖)⁻¹ q)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field q) (κ c : ℝ) (R : Type*) [CommRing R] :
    ∃ (K : LevelComplex N R) (d : ((D.perturb hq).upTo m).OrientationData) (p : D.Slice)
      (σ : {σ // IsGenericSection D.isLocalFrameOn D.field q p σ}) (i : _),
      ((D.perturb hq).upTo m).IsComplex d σ κ c K i := by
  obtain ⟨d⟩ := nonempty_orientationData D.contMDiff_field D.field_ne_zero hq ha.1
  obtain ⟨p⟩ : Nonempty D.Slice := inferInstance
  obtain ⟨σ, hσ⟩ := exists_isGenericSection D.contMDiff_field D.field_ne_zero hq ha p
  obtain ⟨K, i, hK⟩ := (h.isRegular_upTo hc₀ hq hch ha).exists_isComplex (hN.perturb hq) d ⟨σ, hσ⟩
    κ c R
  exact ⟨K, d, p, ⟨σ, hσ⟩, i, hK⟩

/-- **Complexes exist**, if the degrees of the reducible zeros are large. -/
theorem complexes_nonempty {m : ℤ} (h : D.HasHighReducibles m) {c₀ : D.Slice → Fin 3 → ℝ}
    (hc₀ : D.perturbation = fun _ => (c₀, 0)) (hN : D.HasDegreePeriod N) (κ c : ℝ) (R : Type*)
    [CommRing R] {δ : ℝ} (hδ : 0 < δ) : (D.complexes κ c m N R δ).Nonempty := by
  obtain ⟨ξ, hξ, hc⟩ := (hc₀ ▸ D.isTame : IsTame D.isLocalFrameOn D.field fun _ =>
    (c₀, 0)).exists_exactPerturbation_eq
  have hδ' : 0 < min δ (3 + ‖imQCLM‖)⁻¹ := by positivity
  obtain ⟨q, hq, hch, ha⟩ := exists_isAdmissiblePerturbation_of_tendsto D.contMDiff_field
    D.field_ne_zero D.isTame hξ (fun a _ => by rw [hc₀, hc]) (P := D.IsSmallChange _)
    (fun q hq hqP _ _ _ _ Q ε hε _ => (hqP.eventually hε hq).exists) (isSmallChange_perturbation hδ')
  have hch' := hch.mono (min_le_right _ _)
  obtain ⟨K, d, p, σ, i, hK⟩ := h.exists_isComplex hc₀ hN hq hch' ha κ c R
  exact ⟨K, q, hq, hch.mono (min_le_left _ _), ha, h.isRegular_upTo hc₀ hq hch' ha, d, p, σ, i, hK⟩

end SliceDatum

/-- **The complexes of a path of data exist**, if the degrees of the reducible zeros are large. -/
theorem DataPath.complexes_nonempty {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [ConnectedSpace Y] {P : DataPath Y} {t : ℝ} {N : ℕ} (hN : (P.datum t).HasDegreePeriod N)
    {m : ℝ → ℤ} (h : (P.datum t).HasHighReducibles (m t)) {κ c : ℝ → ℝ} {R : Type*} [CommRing R]
    {δ : ℝ} (hδ : 0 < δ) : (P.complexes κ c m N R t δ).Nonempty :=
  SliceDatum.complexes_nonempty h rfl hN (κ t) (c t) R hδ

end FurtherProofs.MonopoleKnot
