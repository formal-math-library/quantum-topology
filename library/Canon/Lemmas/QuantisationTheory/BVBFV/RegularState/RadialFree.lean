/-
The form of a further point between two scales is free.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.Local
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.RadialForm

/-!
# The form of a further point between two scales

The form whose integral over a further point is a polynomial in the logarithm of a relative scale is
itself a sum of products of powers of the logarithm of the relative scale with the further point and
forms divisible by this scale up to its differential, with smaller powers of the logarithm.

## Main definitions

* `QuantisationTheory.BVBFV.IsLogFree`: the products with a power of the logarithm are free.

## Main results

* `QuantisationTheory.BVBFV.isFreeForm_radialForm`

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter Metric
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m r D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [T2Space N] [CompactSpace N] {oN : Manifold.Orientation (𝓡 n) N}
  {ε : N → EuclideanSpace ℝ (Fin D)} {c : N}

/-- The products of the power `p` of the logarithm of a relative scale with forms divisible by the
scale up to its differential are free. -/
def IsLogFree (oN : Manifold.Orientation (𝓡 n) N) (ε : N → EuclideanSpace ℝ (Fin D)) (p : ℕ) :
    Prop :=
  ∀ {m q : ℕ} (o : Option (Finset (Fin m))) (S : Finset (Fin m)), 1 < S.card → (∀ T ∈ o, S ⊆ T) →
    ∀ ξ : (Fin m → N) → PowerVector n m [⋀^Fin q]→L[ℝ] ℝ, IsRatioForm ε o S univ ξ →
      IsFreeForm oN fun y => Real.log (ratioAt ε o S y) ^ p • ξ y

omit [CompactSpace N] [T2Space N] in
/-- **Where the form does not vanish** the last point lies between the two scales. -/
theorem between_of_radialForm_ne_zero (h₂ : Injective ε) (C : RelativeChart oN ε c) {K : ℝ}
    (hK : 0 < K) {s : Fin m} {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hs : s ∈ S)
    (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T) {p : ℕ}
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ}
    (hsupp : ∀ y, Injective y → ξ y ≠ 0 → y s ∈ (extChartAt (𝓡 n) c).source ∧
      extChartAt (𝓡 n) c (y s) ∈ ball (extChartAt (𝓡 n) c c) C.radius ∧
      unitScale o (ε ∘ y) ≤ K * C.radius) {y : Fin (m + 1) → N} (hy : Injective y)
    (h : radialForm C K s o S p ξ y ≠ 0) {z : BlowupSpace D (m + 1)} (hz : blowupMap (ε ∘ y) = z) :
    (z.1 s.castSucc ∈ C.core ∧ z.1 (Fin.last m) ∈ C.core) ∧
      (scaleRatio (some (withLast S)) (S.image Fin.castSucc) z ≤
        max (K / 2) C.slope * ‖newDisplacement C.rel s S z‖ ∧
      ‖z.2 (withLast S) (Fin.last m) - z.2 (withLast S) s.castSucc‖ ≤
        max (K / 2) C.slope * ‖newDisplacement C.rel s S z‖) ∧
      scaleRatio (o.map withLast) (withLast S) z * (K * ‖newDisplacement C.rel s S z‖) ≤
        oldUnit o z := by
  have hx : Injective (ε ∘ y) := h₂.comp hy
  have hy₀ : Injective (y ∘ Fin.castSucc) := hy.comp (Fin.castSucc_injective m)
  have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
  have ho1 : ∀ T ∈ o, 1 < T.card := fun T hT => hS.trans_le (Finset.card_le_card (ho T hT))
  have hxd : ε (y (Fin.last m)) ∈ C.domain := by
    by_contra h0
    exact h (if_neg h0)
  rw [radialForm, if_pos hxd] at h
  have hξ0 : ξ (y ∘ Fin.castSucc) ≠ 0 := fun h0 => h (by
    rw [pointsPullback, h0]
    exact smul_eq_zero_of_right _ (frontWedge_zero _))
  obtain ⟨hss, hsb, hu⟩ := hsupp _ hy₀ hξ0
  rw [comp_apply] at hss hsb
  have hsub : ball (extChartAt (𝓡 n) c c) C.radius ⊆ ball (extChartAt (𝓡 n) c c) (2 * C.radius) :=
    ball_subset_ball (by linarith [C.radius_pos])
  have hcore : ε (y s.castSucc) ∈ C.core := by
    have h := C.mem_core _ (hsub hsb)
    rwa [(extChartAt (𝓡 n) c).left_inv hss] at h
  have hsd : ε (y s.castSucc) ∈ C.domain := C.core_subset hcore
  obtain ⟨hls, hlc⟩ := C.chart_apply _ hxd
  set x := ε ∘ y with hxdef
  have hσ : clusterScale (x ∘ Fin.castSucc) S = clusterScale x (S.image Fin.castSucc) := by
    rw [clusterScale_comp (Fin.castSucc_injective m), Finset.map_eq_image]
    rfl
  have hρ : 0 < clusterScale x (withLast S) := clusterScale_pos hS' hx
  have hu0 : 0 < unitScale o (x ∘ Fin.castSucc) :=
    unitScale_pos ho1 (hx.comp (Fin.castSucc_injective m))
  have hW := newDisplacement_blowupMap C.chart_add_smul hs hx hsd hxd
  have hV := newPosition_blowupMap K C.chart_add_smul hs hS ho hx hsd hxd
  rw [← hW, hz] at hV
  rw [hz] at h hW
  set W := newDisplacement C.rel s S z
  have hVn : ‖newPosition C.rel K s o S z‖ =
      K / unitScale o (x ∘ Fin.castSucc) * (clusterScale x (withLast S) * ‖W‖) := by
    rw [hV, norm_smul, norm_smul, Real.norm_of_nonneg (div_pos hK hu0).le,
      Real.norm_of_nonneg hρ.le]
  have hw : radialWeight p (ratioAt ε o S (y ∘ Fin.castSucc)) ‖newPosition C.rel K s o S z‖ ≠ 0 :=
    fun h0 => h (by rw [h0, zero_mul, zero_smul])
  have hV1 : ‖newPosition C.rel K s o S z‖ < 1 :=
    lt_of_not_ge fun h' => hw (radialWeight_eq_zero _ _ h')
  have hV2 : ratioAt ε o S (y ∘ Fin.castSucc) / ‖newPosition C.rel K s o S z‖ < 1 / 2 :=
    lt_of_not_ge fun h' => hw (by rw [radialWeight, innerCut_eq_zero h', mul_zero, zero_mul])
  have hW0 : 0 < ‖W‖ := norm_pos_iff.2 fun h0 => by
    rw [h0, smul_zero, eq_comm, sub_eq_zero] at hW
    have h1 := (extChartAt (𝓡 n) c).injOn hls hss
      (hlc.symm.trans (hW.trans (C.chart_apply _ hsd).2))
    exact (Fin.castSucc_lt_last s).ne' (hy h1)
  have hWn : ‖extChartAt (𝓡 n) c (y (Fin.last m)) - extChartAt (𝓡 n) c (y s.castSucc)‖ =
      clusterScale x (withLast S) * ‖W‖ := by
    rw [← hlc, ← (C.chart_apply _ hsd).2]
    refine (congrArg norm hW.symm).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hρ.le]
  have hKu : K * (clusterScale x (withLast S) * ‖W‖) < unitScale o (x ∘ Fin.castSucc) := by
    rwa [hVn, div_mul_eq_mul_div, div_lt_one hu0] at hV1
  have hlb : extChartAt (𝓡 n) c (y (Fin.last m)) ∈
      ball (extChartAt (𝓡 n) c c) (2 * C.radius) := by
    have h1 : clusterScale x (withLast S) * ‖W‖ < C.radius :=
      lt_of_mul_lt_mul_left (hKu.trans_le hu) hK.le
    rw [mem_ball] at hsb ⊢
    have h2 := dist_triangle (extChartAt (𝓡 n) c (y (Fin.last m)))
      (extChartAt (𝓡 n) c (y s.castSucc)) (extChartAt (𝓡 n) c c)
    rw [dist_eq_norm (extChartAt (𝓡 n) c (y (Fin.last m))) (extChartAt (𝓡 n) c (y s.castSucc)),
      hWn] at h2
    exact h2.trans_lt (by rw [two_mul]; exact add_lt_add h1 hsb)
  have hlcore : ε (y (Fin.last m)) ∈ C.core := by
    have h := C.mem_core _ hlb
    rwa [(extChartAt (𝓡 n) c).left_inv hls] at h
  refine ⟨hz ▸ ⟨hcore, hlcore⟩, ⟨?_, ?_⟩, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    rw [← hz, scaleRatio_blowupMap (o := some (withLast S)) (by rwa [card_image_castSucc]) (by
      rintro _ ⟨⟩
      exact image_castSucc_subset_withLast S) hx]
    refine (div_le_iff₀ hρ).2 ?_
    rw [ratioAt, ← Function.comp_assoc, scaleRatio_blowupMap hS ho
      (hx.comp (Fin.castSucc_injective m)), hσ, hVn, div_lt_iff₀ (by positivity),
      div_lt_iff₀ hu0] at hV2
    refine hV2.le.trans (le_of_eq ?_)
    field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have h1 := C.norm_sub_le _ hlb _ (hsub hsb)
    rw [(extChartAt (𝓡 n) c).left_inv hls, (extChartAt (𝓡 n) c).left_inv hss, hWn] at h1
    have h2 := add_smul_sub_blowupMap_snd hx hS' (l := s.castSucc) (i := Fin.last m)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hs)) (Finset.mem_insert_self _ _)
    rw [← eq_sub_iff_add_eq'] at h2
    change ‖x (Fin.last m) - x s.castSucc‖ ≤ _ at h1
    rw [← h2, norm_smul, Real.norm_of_nonneg hρ.le, hz] at h1
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) hρ
    ring
  · have ho' := withLast_subset_of_mem ho
    rw [← hz, scaleRatio_blowupMap hS' ho' hx, oldUnit_blowupMap ho1 hx, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right (le_trans (le_of_eq ?_) hKu.le)
      (unitScale_pos (fun T hT => hS'.trans_le (Finset.card_le_card (ho' T hT))) hx).le
    ring

omit [CompactSpace N] [T2Space N] in
/-- **The form between the two scales** is a polynomial in the logarithm of the relative scale with
the last point, times a form divisible by this scale up to its differential. -/
theorem exists_radialForm_eq (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (C : RelativeChart oN ε c) {K : ℝ} (hK : 0 < K) (s : Fin m)
    {o : Option (Finset (Fin m))} {S : Finset (Fin m)} (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T)
    (p : ℕ) {ξ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S univ ξ)
    {O : Set (BlowupSpace D (m + 1))} (hO : IsOpen O)
    (hOu : ∀ z ∈ O, newDisplacement C.rel s S z ≠ 0 ∧ oldUnit o z ≠ 0)
    (hOd : ∀ z ∈ O, z.1 (Fin.last m) ∈ C.domain) :
    ∃ (R : ℕ → BlowupSpace D (m + 1) → ℝ)
      (ξ' : (Fin (m + 1) → N) → PowerVector n (m + 1) [⋀^Fin (r + n)]→L[ℝ] ℝ),
      (∀ j, ContDiffOn ℝ ∞ (R j) O) ∧ IsRatioForm ε (o.map withLast) (withLast S) O ξ' ∧
      ∀ y, Injective y → blowupMap (ε ∘ y) ∈ O → radialForm C K s o S p ξ y =
        ∑ j ∈ Finset.range (p + 1), Real.log (ratioAt ε (o.map withLast) (withLast S) y) ^ j •
          R j (blowupMap (ε ∘ y)) • ξ' y := by
  have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
  have ho' := withLast_subset_of_mem ho
  set v : BlowupSpace D (m + 1) → EuclideanSpace ℝ (Fin n) := newDirection C.rel K s o S with hvdef
  have hv : ContDiffOn ℝ ∞ v O := fun z hz =>
    (contDiffAt_newDirection K C.contDiff_rel (hOu z hz).2).contDiffWithinAt
  have hv0 : ∀ z ∈ O, v z ≠ 0 := fun z hz =>
    smul_ne_zero (div_ne_zero hK.ne' (hOu z hz).2) (hOu z hz).1
  have hvn : ContDiffOn ℝ ∞ (fun z => ‖v z‖) O := hv.norm ℝ hv0
  have hvn0 : ∀ z ∈ O, ‖v z‖ ≠ 0 := fun z hz => norm_ne_zero_iff.2 (hv0 z hz)
  set a : BlowupSpace D (m + 1) → ℝ := fun z =>
    scaleRatio (some (withLast S)) (S.image Fin.castSucc) z / oldUnit o z
  have ha : ContDiffOn ℝ ∞ a O := (contDiff_scaleRatio _ _).contDiffOn.div
    (contDiff_oldUnit o).contDiffOn fun z hz => (hOu z hz).2
  set l : BlowupSpace D (m + 1) → ℝ := scaleRatio (o.map withLast) (withLast S)
  have hl : ContDiff ℝ ∞ l := contDiff_scaleRatio _ _
  have hpos : ∀ y : Fin (m + 1) → N, Injective y →
      0 < ratioAt ε (o.map withLast) (withLast S) y := fun y hy => ratioAt_pos h₂ hS' ho' hy
  have hmul : ∀ y : Fin (m + 1) → N, Injective y → ratioAt ε o S (y ∘ Fin.castSucc) =
      ratioAt ε (o.map withLast) (withLast S) y * a (blowupMap (ε ∘ y)) := fun y hy => by
    have h := scaleRatio_comp_castSucc hS ho (h₂.comp hy)
    rw [Function.comp_assoc] at h
    exact h
  have hpull : IsRatioForm ε (o.map withLast) (withLast S) O (pointsPullback Fin.castSucc ξ) :=
    hξ.pointsPullback h₁ h₂ (Fin.castSucc_injective m) hO ha fun y hy _ => hmul y hy
  set e : Fin n → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun i => EuclideanSpace.proj i
  have hθ : ∀ i, ContDiffOn ℝ ∞ (fun z => (e i).comp (fderiv ℝ v z)) O := fun i =>
    contDiffOn_const.clm_comp (hv.fderiv_of_isOpen hO (by simp))
  have hw : ∀ i, ContDiffOn ℝ ∞ (fun z => e i (v z)) O := fun i =>
    (e i).contDiff.comp_contDiffOn hv
  refine ⟨fun j z => outerCut (l z * ‖v z‖) * innerCut (a z / ‖v z‖) * (‖v z‖ ^ n)⁻¹ *
    (Real.log ‖v z‖ ^ (p - j) * p.choose j), _, fun j => ?_,
    hpull.frontWedge_pole (fun y hy => (hpos y hy).ne') hθ hw, fun y hy hyO => ?_⟩
  · exact (((contDiff_outerCut.comp_contDiffOn (hl.contDiffOn.mul hvn)).mul
      (contDiff_innerCut.comp_contDiffOn (ha.div hvn hvn0))).mul
        ((hvn.pow n).inv fun z hz => pow_ne_zero n (hvn0 z hz))).mul
          (((hvn.log hvn0).pow _).mul contDiffOn_const)
  · set z := blowupMap (ε ∘ y)
    set t := ratioAt ε (o.map withLast) (withLast S) y with htdef
    have ht : 0 < t := hpos y hy
    have hVn : ‖newPosition C.rel K s o S z‖ = t * ‖v z‖ := by
      rw [newPosition, norm_smul, Real.norm_eq_abs, ← abs_of_pos ht]
      rfl
    have hder : ∀ i, (e i).comp ((fderiv ℝ (newPosition C.rel K s o S) z).comp
        (blowupTangent (n := n) ε y)) = t • (((e i).comp (fderiv ℝ v z)).comp (blowupTangent ε y) +
          (t⁻¹ * e i (v z)) • ratioDeriv ε (o.map withLast) (withLast S) y) := fun i => by
      have h3 : HasFDerivAt (newPosition C.rel K s o S) (l z • fderiv ℝ v z +
          (fderiv ℝ l z).smulRight (v z)) z := ((hl.differentiable (by simp) z).hasFDerivAt).smul
        (((hv.contDiffAt (hO.mem_nhds hyO)).differentiableAt (by simp)).hasFDerivAt)
      rw [h3.fderiv]
      refine ContinuousLinearMap.ext fun w => ?_
      have h4 : e i (t • fderiv ℝ v z (blowupTangent ε y w) +
          fderiv ℝ l z (blowupTangent ε y w) • v z) =
            t • (e i (fderiv ℝ v z (blowupTangent ε y w)) +
              (t⁻¹ * e i (v z)) • fderiv ℝ l z (blowupTangent ε y w)) := by
        simp only [map_add, map_smul, smul_eq_mul]
        field_simp
      exact h4
    have hd : ε (y (Fin.last m)) ∈ C.domain := hOd _ hyO
    rw [radialForm, if_pos hd]
    change (radialWeight p (ratioAt ε o S (y ∘ Fin.castSucc)) ‖newPosition C.rel K s o S z‖ *
      (‖newPosition C.rel K s o S z‖ ^ n)⁻¹) • frontWedge (fun i => (e i).comp ((fderiv ℝ
        (newPosition C.rel K s o S) z).comp (blowupTangent ε y)))
          (pointsPullback Fin.castSucc ξ y) = _
    rw [hmul y hy, hVn, funext hder, frontWedge_smul_left]
    simp only [smul_smul, ← Finset.sum_smul]
    congr 1
    have hA : ‖v z‖ ≠ 0 := hvn0 z hyO
    rw [radialWeight, mul_div_mul_left _ _ ht.ne', Real.log_mul ht.ne' hA, add_pow, mul_pow,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, show l z = t from rfl]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ * innerCut (a z / ‖v z‖) * _ * _ * _ = _
    field_simp

/-- **The form of a further point** is free, if smaller powers of logarithms are. -/
theorem isFreeForm_radialForm
    (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (C : RelativeChart oN ε c) {K : ℝ} (hK : 0 < K) {s : Fin m} {o : Option (Finset (Fin m))}
    {S : Finset (Fin m)} (hs : s ∈ S) (hS : 1 < S.card) (ho : ∀ T ∈ o, S ⊆ T) {p : ℕ}
    (hp : ∀ j ≤ p, IsLogFree oN ε j)
    {ξ : (Fin m → N) → PowerVector n m [⋀^Fin r]→L[ℝ] ℝ} (hξ : IsRatioForm ε o S univ ξ)
    (hsupp : ∀ y, Injective y → ξ y ≠ 0 → y s ∈ (extChartAt (𝓡 n) c).source ∧
      extChartAt (𝓡 n) c (y s) ∈ ball (extChartAt (𝓡 n) c c) C.radius ∧
      unitScale o (ε ∘ y) ≤ K * C.radius) :
    IsFreeForm oN (radialForm C K s o S p ξ) := by
  refine .of_local h₁.continuous fun z₀ hz₀ => ?_
  set B := (fun y : Fin (m + 1) → N => blowupMap (ε ∘ y)) ''
    {y | Injective y ∧ radialForm C K s o S p ξ y ≠ 0} with hB
  by_cases hzB : z₀ ∈ closure B
  · have hlim : IsBlowupLimit z₀ := isBlowupLimit_of_mem_closure (closure_mono (by
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨ε ∘ y, h₂.comp hy, rfl⟩) hz₀)
    have hS' : 1 < (withLast S).card := hS.trans (card_lt_card_withLast S)
    have hW : Continuous (newDisplacement C.rel s S) :=
      (contDiff_newDisplacement C.contDiff_rel S).continuous
    have hu : Continuous (oldUnit (D := D) o) := (contDiff_oldUnit o).continuous
    have hr : ∀ (o : Option (Finset (Fin (m + 1)))) (U : Finset (Fin (m + 1))),
      Continuous (scaleRatio (D := D) o U) := fun o U => (contDiff_scaleRatio o U).continuous
    obtain ⟨hcore, ⟨hz₁, hz₂⟩, hz₃⟩ : z₀.1 (Fin.last m) ∈ C.core ∧
        (scaleRatio (some (withLast S)) (S.image Fin.castSucc) z₀ ≤
          max (K / 2) C.slope * ‖newDisplacement C.rel s S z₀‖ ∧
        ‖z₀.2 (withLast S) (Fin.last m) - z₀.2 (withLast S) s.castSucc‖ ≤
          max (K / 2) C.slope * ‖newDisplacement C.rel s S z₀‖) ∧
        scaleRatio (o.map withLast) (withLast S) z₀ * (K * ‖newDisplacement C.rel s S z₀‖) ≤
          oldUnit o z₀ := by
      refine closure_minimal (t := {z | z.1 (Fin.last m) ∈ C.core ∧
        (scaleRatio (some (withLast S)) (S.image Fin.castSucc) z ≤
          max (K / 2) C.slope * ‖newDisplacement C.rel s S z‖ ∧
        ‖z.2 (withLast S) (Fin.last m) - z.2 (withLast S) s.castSucc‖ ≤
          max (K / 2) C.slope * ‖newDisplacement C.rel s S z‖) ∧
        scaleRatio (o.map withLast) (withLast S) z * (K * ‖newDisplacement C.rel s S z‖) ≤
          oldUnit o z}) ?_ ?_ hzB
      · rintro _ ⟨y, ⟨hy, h0⟩, rfl⟩
        obtain ⟨⟨-, h1⟩, h2, h3⟩ := between_of_radialForm_ne_zero h₂ C hK hs hS ho hsupp hy h0 rfl
        exact ⟨h1, h2, h3⟩
      · refine IsClosed.inter (C.isClosed_core.preimage
          ((continuous_apply (Fin.last m)).comp continuous_fst)) (IsClosed.inter (IsClosed.inter
            (isClosed_le (hr _ _) (continuous_const.mul hW.norm))
            (isClosed_le (by fun_prop) (continuous_const.mul hW.norm)))
            (isClosed_le ((hr _ _).mul (continuous_const.mul hW.norm)) hu))
    obtain ⟨hW0, hu0⟩ := newDisplacement_ne_zero hlim hs hS ho hK hz₁ hz₂ hz₃
    set O : Set (BlowupSpace D (m + 1)) :=
      (newDisplacement C.rel s S ⁻¹' {0}ᶜ ∩ oldUnit o ⁻¹' {0}ᶜ) ∩
        (fun z => z.1 (Fin.last m)) ⁻¹' C.domain
    have hO : IsOpen O := ((isOpen_compl_singleton.preimage hW).inter
      (isOpen_compl_singleton.preimage hu)).inter
        (C.isOpen_domain.preimage ((continuous_apply (Fin.last m)).comp continuous_fst))
    obtain ⟨R, ξ', hR, hξ', heq⟩ := exists_radialForm_eq h₁ h₂ C hK s hS ho p hξ hO
      (fun z hz => hz.1) fun z hz => hz.2
    refine ⟨O, hO, ⟨⟨hW0, hu0⟩, C.core_subset hcore⟩, fun χ hχ hχs => .congr (fun y hy => ?_)
      (isFreeForm_sum (Finset.range (p + 1)) fun j hj =>
        hp j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) (o.map withLast) (withLast S) hS'
          (withLast_subset_of_mem ho) _ ((hξ'.mul (hR j)).cutoff hO hχ hχs))⟩
    rw [Finset.sum_apply]
    by_cases hyO : blowupMap (ε ∘ y) ∈ O
    · rw [heq y hy hyO, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    · rw [image_eq_zero_of_notMem_tsupport fun h => hyO (hχs h), zero_smul]
      exact (Finset.sum_eq_zero fun j _ => by rw [zero_smul, smul_zero]).symm
  · refine ⟨(closure B)ᶜ, isClosed_closure.isOpen_compl, hzB, fun χ _ hχs =>
      .congr (fun y hy => ?_) isFreeForm_zero⟩
    by_cases h0 : radialForm C K s o S p ξ y = 0
    · rw [h0, smul_zero]
      rfl
    · rw [image_eq_zero_of_notMem_tsupport fun h => hχs h (subset_closure ⟨y, ⟨hy, h0⟩, rfl⟩),
        zero_smul]
      rfl

end QuantisationTheory.BVBFV

end
