/-
Gauge fixings of two pieces whose propagators have image charges at the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedCharge
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RestGerm

/-!
# Propagators with image charges at a seam

Near the seam the propagators of the two pieces may be, up to smooth forms, one angular form less
its image under the reflection.  Nothing is asked of them elsewhere or of the representatives.
Then the joined forms of all bases are regular along the seam, and near its diagonal the joined
propagator is the charge with its image up to smooth forms.

## Main definitions

* `StatementNotions.BVBFV.HasSeamPropagators`: image charges as germs at the seam.

## Main results

* `StatementNotions.BVBFV.HasSeamPropagators.exists_joinedLeaves`: the collar and the leaves.
* `StatementNotions.BVBFV.HasSeamPropagators.exists_chargeRegion` and
  `StatementNotions.BVBFV.HasSeamPropagators.exists_restGerm`: the joined propagator near the diagonal
  of the seam.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open QuantisationTheory.BVBFV QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open Manifold _root_.BVBFV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

section Pieces

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold n}

/-- **Propagators with image charges at the seam**: near each seam point that of the first piece is
the mean of the angular form less its image in the second point, that of the second piece less its
image in the first point, both up to a smooth form. -/
structure HasSeamPropagators (G : BoundaryGluing P₁ P₂ P)
    (A : AngularForm.Data (𝓡∂ (n + 1)) P.M N) (r : P.M → P.M) (g₁ : GaugeFixing P₁)
    (g₂ : GaugeFixing P₂) : Prop where
  /-- The germ on the first piece. -/
  germ_fst : ∃ γ : P₁.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ s, ∀ᶠ q in 𝓝 (seamPointFst G s, seamPointFst G s), g₁.propagator q =
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inl))
        (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map id r) (meanPullback A A.e A.e)) q - γ q
  /-- The germ on the second piece. -/
  germ_snd : ∃ γ : P₂.PairForm n, IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) γ ∧
    ∀ s, ∀ᶠ q in 𝓝 (seamPointSnd G s, seamPointSnd G s), g₂.propagator q =
      pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
        (Prod.map (G.fold ∘ Sum.inr) (G.fold ∘ Sum.inr))
        (meanPullback A A.e A.e - pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (Prod.map r id) (meanPullback A A.e A.e)) q - γ q

variable {G : BoundaryGluing P₁ P₂ P} {A : AngularForm.Data (𝓡∂ (n + 1)) P.M N}
  {es : P.M → EuclideanSpace ℝ (Fin N)} {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)}
  {r : P.M → P.M} {W : Set P.M} {p : P.M → G.S} {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂}

/-- Adapted gauge fixings have image charges. -/
theorem _root_.QuantisationTheory.BVBFV.HasSeamGerms.hasSeamPropagators
    (h : HasSeamGerms G A r p g₁ g₂) : HasSeamPropagators G A r g₁ g₂ :=
  ⟨h.germ_fst, h.germ_snd⟩

/-- **The collar and the leaves of adapted gauge fixings**: joined forms with the values on the
seam, regular along it in a collar inside the frame, and unit flux through it. -/
theorem HasSeamPropagators.exists_joinedLeaves [Nonempty G.S]
    (hg : HasSeamPropagators G A r g₁ g₂) (hS : IsSeamGeometry G A es t ν r W p)
    (c₁ : ResidualBases g₁) (c₂ : ResidualBases g₂) :
    ∃ (V : Set P.M) (B : G.S × ℝ → P.M) (δ : ℝ) (chi : _) (chiDual : _) (eta : _),
      V ⊆ W ∧ IsSeamCollar (k := n) G.seam V B p t δ ∧ HasUnitFlux G B g₁ g₂ ∧
      IsJoinedForms G c₁ c₂ chi chiDual eta ∧ IsSeamValued G c₁ c₂ p chi chiDual ∧
      (∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
        ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
          chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0) ∧
      ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
        ∑ K, if h : n + 1 - joinedDegree c₁ c₂ K = n + 1 - joinedDegree c₁ c₂ R + 1 then
          chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0 := by
  have : Nonempty P.M := ‹Nonempty G.S›.map G.seam
  obtain ⟨V, B, δ, hVW, hC⟩ := exists_collar_of_seamFrame G hS.frame hS.immersion_eq
    hS.range_subset hS.height_eq_zero hS.contMDiffOn_retraction hS.retraction_seam hS.horizontal_eq
  obtain ⟨γ₁, hγ₁, hg₁⟩ := hg.germ_fst
  obtain ⟨γ₂, hγ₂, hg₂⟩ := hg.germ_snd
  -- the second germ in the reflection of the first point
  have hflux : HasUnitFlux G B g₁ g₂ := hasUnitFlux_of_germs G hS.frame hS.immersion_eq
    hS.range_subset hS.height_eq_zero hS.orientation hS.shift hS.radial hS.contMDiffOn_reflection
    hS.reflection hC (fun x hx => hS.horizontal_eq x (hVW hx)) hS.height_fst hS.height_snd g₁ g₂
    hγ₁ hγ₂ hg₁ hg₂
  obtain ⟨chi, chiDual, eta, hJ, hval⟩ := exists_isSeamValued G c₁ c₂ p
  obtain ⟨δ₁, -, -, hC₁, hA, hB⟩ :=
    exists_isLeafRegular_joined hC hS.height_fst hS.height_snd hflux hJ hval
  exact ⟨_, B, δ₁, chi, chiDual, eta, inter_subset_left.trans hVW, hC₁, hflux, hJ, hval, hA, hB⟩

variable {c₁ : ResidualBases g₁} {c₂ : ResidualBases g₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm n}

/-- **Near the diagonal of the seam, off it, the joined propagator is the mean of the charge up to
a smooth form.** -/
theorem HasSeamPropagators.exists_chargeRegion (hg : HasSeamPropagators G A r g₁ g₂)
    (hS : IsSeamGeometry G A es t ν r W p) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta) :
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

end Pieces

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
theorem HasSeamPropagators.exists_restGerm (hg : HasSeamPropagators G A r g₁ g₂)
    (hS : IsSeamGeometry G A es t ν r W p) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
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

end StatementNotions.BVBFV

end
