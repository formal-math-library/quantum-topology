/-
The numbers of solutions in the regions of two lines.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FamilyCorrection
import Canon.Lemmas.MonopoleFloer.Lines.LineSequences
import Canon.Lemmas.MonopoleFloer.Lines.RegionHomotopies
import Canon.Lemmas.MonopoleFloer.Lines.Restrictions
import Canon.Lemmas.SeibergWitten.VortexSurface.FluxBorder
import Canon.Lemmas.SeibergWitten.VortexSurface.RegionFamily

/-!
# Solutions in the regions of two lines

Two sequences of lines have the same data at their ends, and their one-forms belong to one family
of lines with regions of solutions.  If the monopoles for the combinations of two such lines keep
the regions in between, the numbers of solutions in both regions are equal up to a boundary.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSequence.isWeightedPath`: the perturbations of a line
  are a weighted path.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegionFamily.exists_countMap_eq_add`: **the numbers of
  solutions** of two lines.
-/

open Filter Finsupp Manifold MonopoleFloer Set
open scoped ContDiff Manifold

namespace FurtherProofs.MonopoleKnot

/-- Data which differ by their allowed pairs only have the same perturbation. -/
theorem SliceDatum.LabelledDatum.IsVariant.perturbation_eq {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
    {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {a : ℝ} {X Z : D.LabelledDatum lab a}
    (h : X.IsVariant Z) : X.perturbation = Z.perturbation := by
  obtain ⟨S, hS, hr, l, deg, hc, hm, rfl⟩ := h
  rfl

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

namespace DataPath

variable {X X' : ℕ → (P.datum s).LabelledDatum lab a} {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
  {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Other data with the same perturbations. -/
theorem IsLineSequence.congr (h : IsLineSequence X X' w S p)
    {Z Z' : ℕ → (P.datum s).LabelledDatum lab a}
    (hZ : ∀ n, (Z n).perturbation = (X n).perturbation)
    (hZ' : ∀ n, (Z' n).perturbation = (X' n).perturbation) : IsLineSequence Z Z' w S p where
  tendsToForm_left := by simpa only [hZ] using h.tendsToForm_left
  tendsToForm_right := by simpa only [hZ'] using h.tendsToForm_right
  exists_eq := by simpa only [hZ, hZ'] using h.exists_eq

/-- The perturbations of a sequence of lines are weighted paths. -/
theorem IsLineSequence.isWeightedPath (h : IsLineSequence X X' w S p)
    (hw : IsSmoothFunctionFamily w) (hS : 1 ≤ S) (hwS : ∀ t ≤ -S, w t = w (-S))
    (hwS' : ∀ t ≥ S, w t = w S) (n : ℕ) : IsWeightedPath (X n) (X' n) (S + 1) (p n) := by
  obtain ⟨θ, hθ, -, hp⟩ := h.exists_eq
  rw [show p n = linePerturbation w (θ n) S (X n).perturbation (X' n).perturbation from
    funext₂ (hp n)]
  exact isWeightedPath_linePerturbation hw (hθ n).1 hS hwS hwS' (hθ n).2

end DataPath

open DataPath

/-- **The solutions in the regions of two lines** of a family have the same number, up to a
boundary, if the monopoles in between keep the regions. -/
theorem SliceDatum.IsRegionFamily.exists_countMap_eq_add [MeasurableSpace Y] [BorelSpace Y]
    {l : GradedLabel A} {R E₀ h ε E C v α v' S : ℝ} {Ξ : ℝ → ℝ → Y → Fin 3 → ℝ} {φ : ℝ → ℝ}
    (hΞ : (P.datum s).IsRegionFamily lab l R E₀ h a ε E C v α v' S Ξ φ) (hφ : ContDiff ℝ ∞ φ)
    {X X' : (P.datum s).LabelledDatum lab a} {N N' : ℝ}
    {p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsWeightedPath X X' N p)
    (hp' : IsWeightedPath X X' N' p') {c u u' β β' η : ℝ} (hc : S ≤ c) (hη : 0 < η)
    (hX : X.HasFallingLabels l) (hX' : X'.HasFallingLabels l)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ∀ ζ, IsSmallForm (P.frame s) η (fun _ : Fin 1 => 0) ζ →
      let q := mixedPath p p' r (familyCorrection P s Ξ S c u u' r + ζ)
      KeepsPairs X X' q ∧ KeepsRegion X X' l q (fluxBorder P s (Ξ (AffineMap.lineMap u u' r))
        (φ (AffineMap.lineMap u u' r)) R (AffineMap.lineMap β β' r)))
    {σ : X.toChange.datum.CriticalClass} (hσ : ∃ y ∈ lab l, σ.IsRepresentedBy y)
    (hσ' : ∀ g, X.label g = l.label → g = σ) {f f'}
    (hf : IsCountMap X X' p (fluxBorder P s (Ξ u) (φ u) R β) f)
    (hf' : IsCountMap X X' p' (fluxBorder P s (Ξ u') (φ u') R β') f') :
    ∃ z : X'.toChange.datum.CriticalClass →₀ ℤ, (∀ g, z g ≠ 0 → X'.label g = l.label) ∧
      ∀ g, X'.label g = l.label →
        f' (single σ 1) g = f (single σ 1) g + X'.counted.differential z g := by
  have h0 := hΞ.isRegionLine ⟨le_rfl, zero_le_one⟩
  obtain ⟨b, b', hb, -⟩ := h0.exists_isLevelEnd
  have h1 (β β' : ℝ) : ContDiff ℝ ∞ fun r : ℝ => (AffineMap.lineMap β β' r : ℝ) := by
    simp only [AffineMap.lineMap_apply_ring]
    fun_prop
  obtain ⟨h2, h3, h4⟩ := familyCorrection_eq_zero (P := P) (s := s) (Ξ := Ξ) (S := S) u u'
    (fun u t ht => hΞ.eq_left u ht) (fun u t ht => hΞ.eq_right u ht) hc h0.nonneg
  have h5 : IsSmoothFunctionFamily fun x : ℝ × ℝ => Ξ (AffineMap.lineMap u u' x.1) x.2 :=
    ContMDiff.comp hΞ.isSmooth ((((h1 u u').comp contDiff_fst).contMDiff.prodMk_space
      contDiff_snd.contMDiff).prodMap contMDiff_id)
  have h6 := isCondition_fluxBorder (P := P) (s := s) (Ξ := fun r => Ξ (AffineMap.lineMap u u' r))
    (S := S) h5 (fun r => ⟨fun t ht => (hΞ.eq_left _ ht).trans (hΞ.eq_left _ le_rfl).symm,
      fun t ht => hΞ.eq_right _ ht⟩) (hφ.comp (h1 u u')) (h1 β β') R
  refine DataPath.exists_countMap_eq_add hp hp'
    (isSmoothFunctionFamily_familyCorrection u u' hΞ.isSmooth) h2 h3 h4 h6
    hb.isClusterLabelling.isLabelling hX hX' hσ hσ' hη h ?_ ?_
  · simpa using hf
  · simpa using hf'

end FurtherProofs.MonopoleKnot
