/-
The charge in a joined propagator near the diagonal of a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedGerm
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSetting
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.ImageForms

/-!
# The charge of a joined propagator near the seam

Near the diagonal of a seam, at a diagonal point off it, the joined propagator of adapted gauge
fixings is the mean of the charge up to a smooth form, the image being smooth there.

## Main results

* `QuantisationTheory.BVBFV.IsSeamGeometry.exists_chargeRegion`: the neighbourhood of the diagonal.
-/

open Set Filter Function
open QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ}
  {ν : EuclideanSpace ℝ (Fin N)} {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S}

/-- Near a pair of points of nonzero height in the frame the image is smooth. -/
theorem isSmoothFormOn_meanPullback_profileMap (hfr : IsSeamFrame A es t ν W) {ε : ℝ}
    (hε : 0 < ε) :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (W ×ˢ W)
      (meanPullback A (profileMap es t ν ε) (profileMap es t (-ν) ε)) := fun q hq => by
  have hp := hfr.contMDiff_profileMap ν ε
  have hm := hfr.contMDiff_profileMap (-ν) ε
  have h₁ := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A hp hm (z := q)
    (hfr.proj_ne_zero hq hε)
  have h₂ := FieldTheoryResults.BVBFV.contDiffWithinAt_pullback_angular A hm hp (z := q.swap) (by
    have h0 := hfr.inner_proj_eq (q := q.swap) ⟨hq.2, hq.1⟩ ε
    intro hz
    obtain ⟨v, hv⟩ := hfr.mem_range q.1 hq.1
    have hin : inner ℝ ν (A.proj q.1 (profileMap es t (-ν) ε q.2 - profileMap es t ν ε q.1)) =
        -(profile ε (t q.2) + profile ε (t q.1)) := by
      rw [← hv, A.inner_proj, hv]
      simp only [profileMap, inner_sub_right, inner_add_right, hfr.inner_horizontal _ hq.1,
        hfr.inner_horizontal _ hq.2, real_inner_smul_right, inner_neg_right,
        real_inner_self_eq_norm_sq, hfr.norm_normal]
      ring
    rw [show A.proj q.1 (profileMap es t (-ν) ε q.2 - profileMap es t ν ε q.1) = 0 from hz,
      inner_zero_right] at hin
    linarith [profile_pos hε (t q.1), profile_pos hε (t q.2)])
  exact (h₁.add ((Manifold.contDiffWithinAt_formInChart_pullback
    (Eventually.of_forall fun z => FieldTheoryResults.BVBFV.contMDiff_swap z) h₂).const_smul
      ((-1 : ℝ) ^ (n + 1)))).const_smul (2⁻¹ : ℝ)

variable {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {c₁ : ResidualBases g₁}
  {c₂ : ResidualBases g₂}
  {chi : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {chiDual : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ}
  {eta : P.PairForm n}

/-- **Near the diagonal of the seam, off it, the joined propagator is the mean of the charge up to
a smooth form.** -/
theorem IsSeamGeometry.exists_chargeRegion (hS : IsSeamGeometry G A es t ν r W p)
    (hg : HasSeamGerms G A r p g₁ g₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) :
    ∃ O : Set (P.M × P.M), IsOpen O ∧ (∀ s, (G.seam s, G.seam s) ∈ O) ∧
      ∀ x, x ∉ range G.seam → (x, x) ∈ O →
        ∃ (O' : Set (P.M × P.M)) (D : P.PairForm n), IsOpen O' ∧ (x, x) ∈ O' ∧
          Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O' D ∧
          ∀ q ∈ O', q.1 ≠ q.2 → eta q = meanPullback A A.e A.e q + D q := by
  obtain ⟨γ₁, hγ₁, hg₁⟩ := hg.germ_fst
  obtain ⟨γ₂, hγ₂, hg₂⟩ := hg.germ_snd
  obtain ⟨O, D₁, D₂, hO, hOs, hOW, hD₁, hD₂, hOeta⟩ := exists_joinedGerm hS.frame hS.immersion_eq
    hS.contMDiffOn_reflection hS.reflection G hS.shift hS.radial hS.range_subset hS.height_eq_zero
    hS.height_fst hS.height_snd hγ₁ hγ₂ hg₁ hg₂ hJ
  refine ⟨O, hO, hOs, fun x hx hxO => ?_⟩
  have hxW : x ∈ W := (hOW hxO).1
  have ht0 : t x ≠ 0 := fun h => hx ((hS.height_eq_zero x hxW).1.1 h)
  have htc : Continuous t := hS.frame.contMDiff_height.continuous
  have hε : 0 < |t x| / 2 := half_pos (abs_pos.2 ht0)
  set ε := |t x| / 2
  have key : ∀ (D : P.PairForm n) (σ : ℝ),
      Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O D → ε < σ * t x →
      (∀ q ∈ O, q.1 ≠ q.2 → 0 < σ * t q.1 → 0 < σ * t q.2 → eta q = meanPullback A A.e A.e q -
        meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) q + D q) →
      |σ| = 1 →
      ∃ (O' : Set (P.M × P.M)) (D' : P.PairForm n), IsOpen O' ∧ (x, x) ∈ O' ∧
        Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) O' D' ∧
        ∀ q ∈ O', q.1 ≠ q.2 → eta q = meanPullback A A.e A.e q + D' q := fun D σ hD hσx hη hσ => by
    set U : Set P.M := {y | ε < σ * t y}
    have hU : IsOpen U := isOpen_lt continuous_const (continuous_const.mul htc)
    refine ⟨O ∩ U ×ˢ U,
      D - meanPullback A (profileMap es t ν ε) (profileMap es t (-ν) ε), hO.inter (hU.prod hU),
      ⟨hxO, hσx, hσx⟩, (hD.mono inter_subset_left).sub
        ((isSmoothFormOn_meanPullback_profileMap hS.frame hε).mono fun q hq => hOW hq.1),
      fun q hq hne => ?_⟩
    have hhi : ∀ y ∈ U, ε ≤ |t y| := fun y (hy : ε < σ * t y) => by
      have h := le_abs_self (σ * t y)
      rw [abs_mul, hσ, one_mul] at h
      linarith
    have he : meanPullback A (fun y => es y + |t y| • ν) (fun y => es y - |t y| • ν) q =
        meanPullback A (profileMap es t ν ε) (profileMap es t (-ν) ε) q := by
      refine meanPullback_congr A ?_ ?_
      · exact eventually_of_mem (hU.mem_nhds hq.2.1) fun y hy =>
          (profileMap_of_le_abs hε (hhi y hy)).symm
      · refine eventually_of_mem (hU.mem_nhds hq.2.2) fun y hy => ?_
        rw [profileMap_of_le_abs hε (hhi y hy), smul_neg, ← sub_eq_add_neg]
    rw [hη q hq.1 hne (hε.trans hq.2.1) (hε.trans hq.2.2), he, Pi.sub_apply]
    abel
  rcases lt_or_gt_of_ne ht0 with hneg | hpos
  · exact key D₂ (-1) hD₂ (by simp only [ε, abs_of_neg hneg]; linarith)
      (fun q hq hne h1 h2 => ((hOeta q hq hne).2.1) ⟨by linarith, by linarith⟩) (by simp)
  · exact key D₁ 1 hD₁ (by simp only [ε, abs_of_pos hpos]; linarith)
      (fun q hq hne h1 h2 => ((hOeta q hq hne).1) ⟨by linarith, by linarith⟩) (by simp)

end QuantisationTheory.BVBFV

end
