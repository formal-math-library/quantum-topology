/-
The rest of adapted gauge fixings near the diagonal of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RestExtension

/-!
# The rest near the diagonal of the seam

Near the diagonal of the seam the cut-off of the charge is one, so the rest is the joined
propagator less the mean of the charge plus the image.  So it is a smooth form where both points
are on one side, zero from the second side to the first, and the joined propagator less twice the
mean of the charge from the first side to the second.

## Main results

* `QuantisationTheory.BVBFV.IsSeamGeometry.exists_restGerm`: the four readings.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ}
  {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta E R : P.PairForm (n + 1)} {χ ψ : P.M × P.M → ℝ}

/-- **The rest near the diagonal of the seam**: smooth forms where both points are on one side,
zero from the second side to the first, and the propagator less twice the charge in the other
direction. -/
theorem IsSeamGeometry.exists_restGerm (hS : IsSeamGeometry G A es t ν r W p)
    (hg : HasSeamGerms G A r p g₁ g₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hχψ : ∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0)
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam →
      R x = E x - chargePart A χ ψ eta x + absolutePullback t (imageHeightForm A es ν χ) x)
    (hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x)
    (hRs : Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      ((range G.seam)ᶜ ×ˢ (range G.seam)ᶜ) R) :
    ∃ (O : Set (P.M × P.M)) (D₁ D₂ : P.PairForm (n + 1)), IsOpen O ∧
      (∀ s, (G.seam s, G.seam s) ∈ O) ∧ O ⊆ W ×ˢ W ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D₁ ∧
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D₂ ∧
      (∀ y ∈ O, 0 < t y.1 → 0 < t y.2 → R y = D₁ y) ∧
      (∀ y ∈ O, t y.1 < 0 → t y.2 < 0 → R y = D₂ y) ∧
      (∀ y ∈ O, 0 < t y.1 → t y.2 < 0 → R y = 0) ∧
      ∀ y ∈ O, t y.1 < 0 → 0 < t y.2 → R y = eta y - (2 : ℝ) • meanPullback A A.e A.e y := by
  obtain ⟨γ₁, hγ₁, hg₁⟩ := hg.germ_fst
  obtain ⟨γ₂, hγ₂, hg₂⟩ := hg.germ_snd
  obtain ⟨O, D₁, D₂, hO, hOs, hOW, hD₁, hD₂, hOeta⟩ := exists_joinedGerm hS.frame hS.immersion_eq
    hS.contMDiffOn_reflection hS.reflection G hS.shift hS.radial hS.range_subset hS.height_eq_zero
    hS.height_fst hS.height_snd hγ₁ hγ₂ hg₁ hg₂ hJ
  set C : Set (P.M × P.M) := interior {y | χ y = 1 ∧ ψ y = 0}
  have hCs : ∀ s, (G.seam s, G.seam s) ∈ C := fun s => mem_interior_iff_mem_nhds.2 (hχψ s)
  refine ⟨O ∩ C, D₁, D₂, hO.inter isOpen_interior, fun s => ⟨hOs s, hCs s⟩,
    inter_subset_left.trans hOW, hD₁.mono inter_subset_left, hD₂.mono inter_subset_left, ?_⟩
  -- off the seam and the diagonal
  have hval : ∀ y ∈ O ∩ C, t y.1 ≠ 0 → t y.2 ≠ 0 → y.1 ≠ y.2 → R y = eta y -
      meanPullback A A.e A.e y +
        meanPullback A (fun z => es z + |t z| • ν) (fun z => es z - |t z| • ν) y := by
    intro y hy h₁ h₂ hne
    have hm₁ : y.1 ∉ range G.seam := fun h => h₁ ((hS.height_eq_zero _ (hOW hy.1).1).1.2 h)
    have hm₂ : y.2 ∉ range G.seam := fun h => h₂ ((hS.height_eq_zero _ (hOW hy.1).2).1.2 h)
    have hmem : y ∈ {y : P.M × P.M | χ y = 1 ∧ ψ y = 0} := interior_subset hy.2
    obtain ⟨hc1, hc0⟩ := hmem
    rw [hR y (Or.inl hne), hE y ⟨hm₁, hm₂⟩, chargePart, if_neg hne,
      absolutePullback_imageHeightForm hS.frame h₁ h₂, imageLimit, hc1, hc0, one_smul, zero_smul,
      add_zero, one_smul]
  have hsame : ∀ (D : P.PairForm (n + 1)) (σ : ℝ),
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2))) O D →
      (∀ q ∈ O, q.1 ≠ q.2 → 0 < σ * t q.1 → 0 < σ * t q.2 → eta q = meanPullback A A.e A.e q -
        meanPullback A (fun z => es z + |t z| • ν) (fun z => es z - |t z| • ν) q + D q) →
      ∀ y ∈ O ∩ C, 0 < σ * t y.1 → 0 < σ * t y.2 → R y = D y := fun D σ hD hη y hy h₁ h₂ => by
    have htc : Continuous t := hS.frame.contMDiff_height.continuous
    set Q : Set (P.M × P.M) := (O ∩ C) ∩ {q | 0 < σ * t q.1 ∧ 0 < σ * t q.2}
    have hQ : IsOpen Q := (hO.inter isOpen_interior).inter
      ((isOpen_lt continuous_const (continuous_const.mul (htc.comp continuous_fst))).inter
        (isOpen_lt continuous_const (continuous_const.mul (htc.comp continuous_snd))))
    have hQs : Q ⊆ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ := fun q hq =>
      ⟨fun h => right_ne_zero_of_mul hq.2.1.ne' ((hS.height_eq_zero _ (hOW hq.1.1).1).1.2 h),
        fun h => right_ne_zero_of_mul hq.2.2.ne' ((hS.height_eq_zero _ (hOW hq.1.1).2).1.2 h)⟩
    refine FieldTheoryResults.BV.eq_of_eq_offDiagonal hQ (hRs.mono hQs) (hD.mono fun q hq => hq.1.1)
      (fun q hq hne => ?_) ⟨hy, h₁, h₂⟩
    rw [hval q hq.1 (right_ne_zero_of_mul hq.2.1.ne') (right_ne_zero_of_mul hq.2.2.ne') hne,
      hη q hq.1.1 hne hq.2.1 hq.2.2]
    abel
  refine ⟨fun y hy h₁ h₂ => hsame D₁ 1 hD₁
      (fun q hq hne e₁ e₂ => (hOeta q hq hne).1 ⟨by linarith, by linarith⟩) y hy (by linarith)
      (by linarith),
    fun y hy h₁ h₂ => hsame D₂ (-1) hD₂
      (fun q hq hne e₁ e₂ => (hOeta q hq hne).2.1 ⟨by linarith, by linarith⟩) y hy (by linarith)
      (by linarith), fun y hy h₁ h₂ => ?_, fun y hy h₁ h₂ => ?_⟩
  all_goals have hne : y.1 ≠ y.2 := fun h => absurd (congrArg t h) (by linarith)
  · obtain ⟨he, hm⟩ := (hOeta y hy.1 hne).2.2.1 ⟨h₁, h₂⟩
    rw [hval y hy h₁.ne' h₂.ne hne, he, hm, zero_sub, neg_add_cancel]
  · rw [hval y hy h₁.ne h₂.ne' hne, (hOeta y hy.1 hne).2.2.2 ⟨h₁, h₂⟩, two_smul]
    abel

end QuantisationTheory.BVBFV

end
