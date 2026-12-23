/-
Regular almost complex structures compatible with the form of a Kähler potential exist.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.PotentialTaming
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.ConstantDisc
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.KahlerForm
import Canon.Lemmas.FurtherProofs.SeidelSmith.TransverseIsotopy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.FormRegular
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.SymplecticKhovanov.Invariant.KahlerPotential.FloerData

/-!
# Regular structures for a potential

Two compact submanifolds of a closed complex submanifold that are exact for a potential and meet
transversely have a regular path of almost complex structures compatible with the form of the
potential.

## Main results

* `KahlerPotential.isSmoothForm_potentialKahlerForm`: the form of a potential is smooth.
* `KahlerPotential.exists_isRegularPath`: regular paths exist.
-/

open EmbeddedKahler FloerAnalysis HeegaardFloer SeidelSmith Set
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace KahlerPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {ι : X → E} {Φ : E → ℝ} {L₀ L₁ : Set E}
  (hι : IsKahlerEmbedding (d := d) ι) (hΦ : ContDiff ℝ ∞ Φ)
  (hpos : ∀ y ∈ range ι, ∀ v ∈ tangent (range ι) y, v ≠ 0 → 0 < levi Φ y v)
include hι hΦ hpos

/-- The form of a potential is smooth and non-degenerate. -/
theorem isSmoothForm_potentialKahlerForm : IsSmoothForm (potentialKahlerForm (d := d) ι Φ) := by
  have hi := isTamingForm_potentialKahlerForm hι hΦ hpos
  refine ⟨fun x => (hi x).skew, fun x v h => by_contra fun hv => ((hi x).pos v hv).ne' (h _),
    fun x₀ => ?_⟩
  obtain ⟨hs, hd⟩ := contDiffOn_comp_extChartAt_symm hι x₀
  have hs' := hs.fderiv_of_isOpen (m := ∞) (isOpen_extChartAt_target x₀) (by simp)
  have hθ := (contDiff_potentialOneForm hΦ).fderiv_right (m := ∞) (by simp)
  have h1 : ∀ v w : Fin d → ℂ, ContDiffOn ℝ ∞
      (fun y => fderiv ℝ (potentialOneForm Φ) ((ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y)
        (fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y v)
        (fderiv ℝ (ι ∘ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm) y w))
      (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := fun v w =>
    ((hθ.comp_contDiffOn hs).clm_apply (hs'.clm_apply contDiffOn_const)).clm_apply
      (hs'.clm_apply contDiffOn_const)
  refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w =>
    ((h1 v w).sub (h1 w v)).congr fun y hy => ?_
  rw [hd y hy, hd y hy]
  rfl

/-- **Regular structures for a potential.**  Transverse compact submanifolds that are exact for a
potential have a regular path of almost complex structures compatible with its form. -/
theorem exists_isRegularPath (h₀ : HigherBord.IsSubmanifold d L₀)
    (h₁ : HigherBord.IsSubmanifold d L₁) (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι)
    (hc₀ : IsCompact L₀) (hc₁ : IsCompact L₁) (he₀ : IsExactFor Φ L₀) (he₁ : IsExactFor Φ L₁)
    (ht : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    ∃ J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, IsRegularPath Φ ι J L₀ L₁ := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hemb : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  have := hemb.locallyCompactSpace
  have hΩ := isSmoothForm_potentialKahlerForm hι hΦ hpos
  have hi := isTamingForm_potentialKahlerForm hι hΦ hpos
  have hI := isAlmostComplexPath_complexStructurePath hι
  have hT := isStraightPair_preimage hι h₀ h₁ hL₀ hL₁ ht
  have hfin : (ι ⁻¹' (L₀ ∩ L₁)).Finite :=
    (finite_inter_of_transverse h₀ h₁ hc₀ hc₁ ht).preimage hemb.injective.injOn
  have hform : ∀ x v w, inducedForm Φ ι x v w = potentialKahlerForm (d := d) ι Φ x v w :=
    fun x v w => (kahlerForm_eq (contDiff_infty.1 hΦ 2)).trans
      (potentialKahlerForm_apply hΦ x v w).symm
  obtain ⟨C, hC, hsub⟩ := exists_compact_superset hfin.isCompact
  have hiso : ∀ {L : Set E}, HigherBord.IsSubmanifold d L → IsExactFor Φ L →
      ∀ x ∈ ι ⁻¹' L, ∀ v ∈ tangentVectors (ι ⁻¹' L) x, ∀ w ∈ tangentVectors (ι ⁻¹' L) x,
        potentialKahlerForm (d := d) ι Φ x v w = 0 := fun hL he x hx v hv w hw =>
    (potentialKahlerForm_apply hΦ x v w).trans (he.kahlerFormOf_eq_zero hL hΦ hx
      (differentialAt_mem_tangent hι hv) (differentialAt_mem_tangent hι hw))
  obtain ⟨G, -, hGd, hG⟩ := hΩ.exists_isGδ_dense_isRegularDisc (U := interior C) (T := univ)
    (J₀ := complexStructurePath (d := d) X) hi hI hp hp' hT (hc₀.isClosed.preimage hemb.continuous)
    (hc₁.isClosed.preimage hemb.continuous) hfin (hiso h₀ he₀) (hiso h₁ he₁) hι.1.contMDiff hemb
    (injective_mfderiv_of_isKahlerEmbedding hι) isOpen_interior hsub isOpen_univ
    ⟨1 / 2, mem_univ _, by norm_num⟩
  have : Nonempty (timedPaths (potentialKahlerForm (d := d) ι Φ) (interior C) univ
      (complexStructurePath (d := d) X)) := by
    refine ⟨_, mem_timedPaths_iff.2 ⟨⟨(isAlmostComplexPath_iff_contDiffOn_coefficients.1 hI).2,
      fun s hs x => ⟨⟨hI.1 s hs x, (hi x).map_smul_I, fun v => ?_⟩, fun _ => rfl⟩⟩,
      fun _ _ _ _ => rfl⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · exact ((hi x).pos v hv).le
  obtain ⟨J, hJG⟩ := hGd.nonempty
  obtain ⟨hJT, hreg⟩ := hG J hJG
  have hJ := (mem_timedPaths_iff.1 J.2).1
  refine ⟨J.1, ⟨hJT.1, fun s hs x v w => ?_, ⟨C, hC, fun s hs x hx v => ?_⟩, hι⟩, ht,
    fun x hx y hy φ u hu => hT.exists_isCutOutWithIndex hJT hI hx hy hu hp hp' ?_⟩
  · have h2 := (hJ.2 s hs x).1
    exact ⟨(hform x _ _).trans ((h2.form_map v w).trans (hform x v w).symm), fun hv =>
      (h2.pos (hΩ.skew x) (hΩ.nondegenerate x) hv).trans_eq (hform x v _).symm⟩
  · exact (congrArg (fun A : (Fin d → ℂ) →L[ℝ] Fin d → ℂ => differentialAt ι x (A v))
      ((hJ.2 s hs x).2 fun h => hx (interior_subset h))).trans (hι.2.2 x v)
  · obtain ⟨-, hw, rfl, hol⟩ := hu
    by_cases hne : ∃ z z', u z ≠ u z'
    · exact hreg x y u ⟨hx, hy, hw, hol⟩ hne
    simp only [not_exists, not_not] at hne
    have hux : u = ContinuousMap.const _ x :=
      ContinuousMap.ext fun z => (hne z ⟨-Complex.I, by simp⟩).trans (hw.1 _ rfl)
    obtain rfl : x = y := by
      rw [← hw.2.1 ⟨Complex.I, by simp⟩ rfl, hux, ContinuousMap.const_apply]
    exact hux ▸ hT.isRegularDisc_const hJT hx hp hp'

end KahlerPotential
