/-
A rest of bounded growth at the diagonal of a seam is mild at the corner.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerCharts
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerExtension
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerLine
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.TubeSingularity

/-!
# Growth at the corner

When a rest grows at most like the inverse `k`-th power of the distance of the feet plus the
width at the diagonal of a seam of dimension `k`, and like a power of the width less than one away
from it, and its squashed differential like such a power at all heights, the rest less its
reference primitive is mild at the corner: on a tube of the seam the width times the form is
bounded by the inverse power `k - 1` of the distance of the feet.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.HasCornerGrowth`: the growth of the rest.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSquashedBound`: that of its differential.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamCollar.exists_isMildCorner`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {k q : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (k + 1)) M]

/-- **Growth at the seam diagonal**: on heights of the loop, in charts of the seam at both feet, the
squashed form is bounded near the diagonal by the inverse `k`-th power of the distance of the feet
plus the width and a power of the width less than one, and by the latter elsewhere. -/
structure HasCornerGrowth (B : S × ℝ → M) (δ : ℝ)
    (R : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop where
  diag : ∀ s : S, ∃ (O : Set (EuclideanSpace ℝ (Fin k))) (C θ : ℝ),
    O ∈ 𝓝 (extChartAt (𝓡 k) s s) ∧ θ < 1 ∧
    ∀ u ∈ O, ∀ v ∈ O, ∀ w ∈ Ioo 0 (δ / 10), ∀ h ∈ loopHeights w,
      ‖chartReading s s (Manifold.pullback _ _ (collarPoint B) R) ((u, v), h)‖ ≤
        C * (w ^ (-θ) + ((‖u - v‖ + w) ^ k)⁻¹)
  offDiag : ∀ s s' : S, s ≠ s' → ∃ (O O' : Set (EuclideanSpace ℝ (Fin k))) (C θ : ℝ),
    O ∈ 𝓝 (extChartAt (𝓡 k) s s) ∧ O' ∈ 𝓝 (extChartAt (𝓡 k) s' s') ∧ θ < 1 ∧
    ∀ u ∈ O, ∀ v ∈ O', ∀ w ∈ Ioo 0 (δ / 10), ∀ h ∈ loopHeights w,
      ‖chartReading s s' (Manifold.pullback _ _ (collarPoint B) R) ((u, v), h)‖ ≤ C * w ^ (-θ)

/-- **The squashed form is bounded** at all heights, in charts of the seam at both feet, by a
power of the width less than one. -/
def HasSquashedBound (B : S × ℝ → M) (δ : ℝ)
    (R' : (x : M × M) →
      TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ s s' : S, ∃ (O O' : Set (EuclideanSpace ℝ (Fin k))) (C θ : ℝ),
    O ∈ 𝓝 (extChartAt (𝓡 k) s s) ∧ O' ∈ 𝓝 (extChartAt (𝓡 k) s' s') ∧ θ < 1 ∧
    ∀ u ∈ O, ∀ v ∈ O', ∀ h ∈ heightDomain δ,
      ‖chartReading s s' (Manifold.pullback _ _ (collarPoint B) R') ((u, v), h)‖ ≤
        C * h.2.2 ^ (-θ)

/-- The width times the inverse `k`-th power of distance plus width. -/
theorem mul_inv_pow_add_le {d w : ℝ} (hd : 0 ≤ d) (hw : 0 < w) (hdk : d = 0 → k = 0) :
    w * ((d + w) ^ k)⁻¹ ≤ w + (d ^ (k - 1))⁻¹ := by
  rcases k with - | j
  · simp
  · have hd' : 0 < d := hd.lt_of_ne fun h => by simpa using hdk h.symm
    refine le_trans ?_ (le_add_of_nonneg_left hw.le)
    rw [pow_succ, mul_inv, mul_comm, mul_assoc, Nat.add_sub_cancel]
    refine (mul_le_of_le_one_right (by positivity) ?_).trans (inv_anti₀ (by positivity)
      (pow_le_pow_left₀ hd (le_add_of_nonneg_right hw.le) j))
    rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_add_of_nonneg_left hd

/-- A width times a power of it less than one. -/
theorem mul_rpow_neg {w : ℝ} (hw : 0 < w) (θ : ℝ) : w * w ^ (-θ) = w ^ (1 - θ) := by
  rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_one]

variable [IsManifold (𝓡 k) ∞ S] {N : ℕ} {ι : S → EuclideanSpace ℝ (Fin N)}
  {r : EuclideanSpace ℝ (Fin N) → S} {U L : Set (EuclideanSpace ℝ (Fin N))}
  {B : S × ℝ → M} {δ : ℝ}
  {R : (x : M × M) → TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1)]→L[ℝ] ℝ}
  {R' : (x : M × M) →
    TangentSpace ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) x [⋀^Fin (q + 1 + 1)]→L[ℝ] ℝ}
  (hU : IsOpen U) (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U)
  (hL : IsCompact L) (hLU : L ⊆ U)

include hU hι hr hL hLU in
/-- **The rest on the tube**: the width times it is bounded by a power of the width and the width
times the inverse `k`-th power of the distance of the feet plus the width. -/
theorem HasCornerGrowth.exists_tube_bound (hgrow : HasCornerGrowth B δ R) :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ y ∈ L ×ˢ L, ∀ w ∈ Ioo 0 (δ / 10), ∀ h ∈ loopHeights w,
      w * ‖liftedForm r (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) (y, h)‖ ≤
        C * (w ^ (1 - θ) + w * ((‖ι (r y.1) - ι (r y.2)‖ + w) ^ k)⁻¹) := by
  set Φ := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R
  suffices hloc : ∀ y₀ ∈ L ×ˢ L, ∃ W ∈ 𝓝 y₀, ∃ C θ : ℝ, θ < 1 ∧ ∀ y ∈ W ∩ L ×ˢ L,
      ∀ a : ℝ × ℝ × ℝ, (a ∈ loopHeights a.2.2 ∧ a.2.2 ∈ Ioo 0 (δ / 10)) →
        a.2.2 * ‖liftedForm r Φ (y, a)‖ ≤ C * (a.2.2 ^ (1 - θ) +
          a.2.2 * ((‖ι (r y.1) - ι (r y.2)‖ + a.2.2) ^ k)⁻¹) by
    obtain ⟨C, θ, hC, hθ0, hθ, hb⟩ := exists_uniform_power_bound (hL.prod hL)
      (P := fun a : ℝ × ℝ × ℝ => a ∈ loopHeights a.2.2 ∧ a.2.2 ∈ Ioo 0 (δ / 10))
      (wd := fun a => a.2.2) (b := δ / 10) (fun a ha => ha.2)
      (f := fun y a => a.2.2 * ‖liftedForm r Φ (y, a)‖)
      (g := fun y a => a.2.2 * ((‖ι (r y.1) - ι (r y.2)‖ + a.2.2) ^ k)⁻¹)
      (fun y a ha => mul_nonneg ha.2.1.le (inv_nonneg.2
        (pow_nonneg (add_nonneg (norm_nonneg _) ha.2.1.le) k))) hloc
    exact ⟨C, θ, hC, hθ0, hθ, fun y hy w hw h hh => by
      obtain ⟨h1, h2, rfl, h4⟩ := hh
      exact hb y hy h ⟨⟨h1, h2, rfl, h4⟩, hw⟩⟩
  intro y₀ hy₀
  have hy₀' : y₀ ∈ U ×ˢ U := ⟨hLU hy₀.1, hLU hy₀.2⟩
  by_cases hs : r y₀.1 = r y₀.2
  · set s := r y₀.1 with hs'
    obtain ⟨O, C, θ, hO, hθ, hbound⟩ := hgrow.diag s
    have hιs : ContDiffAt ℝ 1 (ι ∘ (extChartAt (𝓡 k) s).symm) (extChartAt (𝓡 k) s s) :=
      ((contMDiffOn_iff_contDiffOn.1
        (hι.comp_contMDiffOn (contMDiffOn_extChartAt_symm s))).contDiffAt
          ((isOpen_extChartAt_target s).mem_nhds (mem_extChartAt_target s))).of_le (by simp)
    obtain ⟨K₁, O₁, hO₁, hlip⟩ := hιs.exists_lipschitzOnWith
    obtain ⟨W, hW, K, hK, hWb⟩ := exists_nhds_norm_liftedForm_le hU hr hy₀'
      (s := s) (s' := s) (mem_extChartAt_source (I := 𝓡 k) s)
      (by rw [← hs]; exact mem_extChartAt_source (I := 𝓡 k) s)
      (O := O ∩ O₁) (O' := O ∩ O₁) (inter_mem hO hO₁) (by rw [← hs]; exact inter_mem hO hO₁) Φ
    refine ⟨W, hW, K * |C| * ((K₁ : ℝ) + 1) ^ k, θ, hθ, fun y hy a ⟨hah, haw⟩ => ?_⟩
    obtain ⟨⟨-, hs₁, hs₂, hu, hv⟩, hyb⟩ := hWb y hy.1
    set u := extChartAt (𝓡 k) s (r y.1)
    set v := extChartAt (𝓡 k) s (r y.2)
    have hD : ‖ι (r y.1) - ι (r y.2)‖ ≤ K₁ * ‖u - v‖ := by
      have h := hlip.dist_le_mul u hu.2 v hv.2
      simp only [u, v, comp_apply, (extChartAt (𝓡 k) s).left_inv hs₁,
        (extChartAt (𝓡 k) s).left_inv hs₂, dist_eq_norm] at h
      exact h
    have h1 := (hyb a).trans (mul_le_mul_of_nonneg_left
        ((hbound u hu.1 v hv.1 a.2.2 haw a hah).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (add_nonneg (Real.rpow_nonneg haw.1.le _)
        (inv_nonneg.2 (pow_nonneg (add_nonneg (norm_nonneg _) haw.1.le) k))))) hK)
    have hwpos : 0 < a.2.2 := haw.1
    have hinv : ((‖u - v‖ + a.2.2) ^ k)⁻¹ ≤
        ((K₁ : ℝ) + 1) ^ k * ((‖ι (r y.1) - ι (r y.2)‖ + a.2.2) ^ k)⁻¹ := by
      rw [← inv_pow, ← inv_pow, ← mul_pow]
      refine pow_le_pow_left₀ (inv_nonneg.2 (by positivity)) ?_ k
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity)
          (by positivity), one_mul]
      nlinarith [norm_nonneg (u - v), NNReal.coe_nonneg K₁]
    refine (mul_le_mul_of_nonneg_left (h1.trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add (le_mul_of_one_le_left (Real.rpow_nonneg hwpos.le _)
        (one_le_pow₀ (n := k) (le_add_of_nonneg_left (NNReal.coe_nonneg K₁)))) hinv)
            (abs_nonneg C)) hK))
      hwpos.le).trans_eq ?_
    rw [← mul_rpow_neg hwpos θ]
    ring
  · obtain ⟨O, O', C, θ, hO, hO', hθ, hbound⟩ := hgrow.offDiag _ _ hs
    obtain ⟨W, hW, K, hK, hWb⟩ := exists_nhds_norm_liftedForm_le hU hr hy₀'
      (mem_extChartAt_source (I := 𝓡 k) (r y₀.1)) (mem_extChartAt_source (I := 𝓡 k) (r y₀.2))
      hO hO' Φ
    refine ⟨W, hW, K * |C|, θ, hθ, fun y hy a ⟨hah, haw⟩ => ?_⟩
    obtain ⟨⟨-, -, -, hu, hv⟩, hyb⟩ := hWb y hy.1
    have h1 := (hyb a).trans (mul_le_mul_of_nonneg_left ((hbound _ hu _ hv a.2.2 haw a hah).trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg haw.1.le _))) hK)
    refine (mul_le_mul_of_nonneg_left h1 haw.1.le).trans ?_
    rw [← mul_rpow_neg haw.1 θ, mul_add, show a.2.2 * (K * (|C| * a.2.2 ^ (-θ))) =
      K * |C| * (a.2.2 * a.2.2 ^ (-θ)) by ring]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hK (abs_nonneg C)) (mul_nonneg haw.1.le
      (inv_nonneg.2 (pow_nonneg (add_nonneg (norm_nonneg _) haw.1.le) k))))

variable [IsManifold (𝓡∂ (k + 1)) ∞ M] {seam : S → M} {V : Set M} {p : M → S} {t : M → ℝ}
  (h : IsSeamCollar (k := k) seam V B p t δ) (hR : IsSeamRegular seam t R R')
  (hΘ : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    {z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ}
    (Manifold.pullback _ _ (collarPoint B) R'))
  (hbound : HasSquashedBound B δ R')

include h hR hU hr hL hLU hΘ hbound in
/-- **The reference primitive on the tube** is bounded by a power of the width less than one. -/
theorem IsSeamCollar.exists_referencePrimitive_bound :
    ∃ C θ : ℝ, 0 ≤ C ∧ 0 ≤ θ ∧ θ < 1 ∧ ∀ y ∈ L ×ˢ L, ∀ w ∈ Ioo 0 (δ / 10), ∀ a ∈ loopHeights w,
      w * ‖liftedForm r (referencePrimitive δ
          (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R)
        (Manifold.pullback _ _ (collarPoint B) R')) (y, a)‖ ≤ C * (w + w ^ (1 - θ)) := by
  set Θ := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R'
  obtain ⟨C₁, θ, hC₁, hθ0, hθ, hΘb⟩ := exists_uniform_power_bound (hL.prod hL)
    (P := fun a : ℝ × ℝ × ℝ => a ∈ heightDomain δ) (wd := fun a => a.2.2) (b := δ / 8)
    (fun a ha => ha.2.2) (f := fun y a => a.2.2 * ‖liftedForm r Θ (y, a)‖) (g := fun _ _ => 0)
    (fun _ _ _ => le_rfl) fun y₀ hy₀ => by
      obtain ⟨O, O', C, θ, hO, hO', hθ, hb⟩ := hbound (r y₀.1) (r y₀.2)
      obtain ⟨W, hW, K, hK, hWb⟩ := exists_nhds_norm_liftedForm_le hU hr
        (show y₀ ∈ U ×ˢ U from ⟨hLU hy₀.1, hLU hy₀.2⟩)
        (mem_extChartAt_source (I := 𝓡 k) (r y₀.1)) (mem_extChartAt_source (I := 𝓡 k) (r y₀.2))
        hO hO' Θ
      refine ⟨W, hW, K * C, θ, hθ, fun y hy a ha => ?_⟩
      obtain ⟨⟨-, -, -, hu, hv⟩, hyb⟩ := hWb y hy.1
      refine (mul_le_mul_of_nonneg_left ((hyb a).trans (mul_le_mul_of_nonneg_left
        (hb _ hu _ hv a ha) hK)) ha.2.2.1.le).trans_eq ?_
      rw [add_zero, ← mul_rpow_neg ha.2.2.1 θ]
      ring
  -- the ends
  set g : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → M × M :=
    fun y => (B (r y.1, -(δ / 4)), B (r y.2, δ / 4))
  have hend : -(δ / 4) ∈ Ioo (-δ) δ ∧ δ / 4 ∈ Ioo (-δ) δ := by
    constructor <;> constructor <;> linarith [h.pos]
  have ht : ∀ s, t (seam s) = 0 := fun s => h.param_zero s ▸
    (h.param_mem (s, 0) ⟨trivial, by linarith [h.pos], h.pos⟩).2.2
  have hoff : ∀ (s : S) {c : ℝ}, c ∈ Ioo (-δ) δ → c ≠ 0 → B (s, c) ∈ (range seam)ᶜ := by
    rintro s c hc hc0 ⟨s', hs'⟩
    exact hc0 ((ht s').symm.trans ((congrArg t hs').trans
        (h.param_mem (s, c) ⟨trivial, hc⟩).2.2)).symm
  have hB : ∀ q ∈ (univ : Set S) ×ˢ Ioo (-δ) δ,
      ContMDiffAt ((𝓡 k).prod 𝓘(ℝ)) (𝓡∂ (k + 1)) ∞ B q := fun q hq =>
    h.contMDiffOn_param.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds hq)
  have hgs : ∀ y ∈ U ×ˢ U, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
      ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) ∞ g y := fun y hy =>
    ((hB _ ⟨trivial, hend.1⟩).comp y (((hr.contMDiffAt (hU.mem_nhds hy.1)).comp y
        contDiffAt_fst.contMDiffAt).prodMk contMDiffAt_const)).prodMk
      ((hB _ ⟨trivial, hend.2⟩).comp y (((hr.contMDiffAt (hU.mem_nhds hy.2)).comp y
        contDiffAt_snd.contMDiffAt).prodMk contMDiffAt_const))
  have hEs := contDiffOn_of_isSmoothFormOn
    (hR.isSmoothFormOn.pullback (hU.prod hU) hgs fun y _ =>
      ⟨hoff _ hend.1 (by linarith [h.pos]), hoff _ hend.2 (by linarith [h.pos])⟩)
  obtain ⟨C₂, hC₂⟩ := (hL.prod hL).exists_bound_of_continuousOn
    (hEs.continuousOn.mono (prod_mono hLU hLU))
  -- the velocities of the segments
  obtain ⟨G, hG⟩ := ((isCompact_closedBall (0 : ℝ × ℝ × ℝ) δ).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      ((contDiff_referenceSegment δ).continuous_fderiv (by simp)).continuousOn
  set G₀ := max G 0
  refine ⟨|C₂| + C₁ * (1 + G₀) ^ (q + 1 + 1), θ, by positivity, hθ0, hθ,
    fun y hy w hw a ha => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := ha
  have hy' : y ∈ U ×ˢ U := ⟨hLU hy.1, hLU hy.2⟩
  have haD : a ∈ heightDomain δ :=
    ⟨by linarith [hw.2], by linarith [hw.2], by rw [h3]; exact ⟨hw.1, by linarith [hw.1, hw.2]⟩⟩
  set Φ := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R
  set P := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) (Prod.map id (referenceHeights δ)) Φ
  have hP : ‖liftedForm r P (y, a)‖ ≤ |C₂| := by
    have htube := ((contMDiffAt_tubeLift hU hr hy').1 a).mdifferentiableAt
      (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have href : ContMDiffAt (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ (Prod.map id (referenceHeights δ))
        (tubeLift r (y, a)) :=
      contMDiffAt_fst.prodMk ((contDiff_const.prodMk (contDiff_const.prodMk contDiff_snd.snd) :
        ContDiff ℝ ∞ (referenceHeights δ)).contMDiff.contMDiffAt.comp _ contMDiffAt_snd)
    have hcol := (h.contMDiffAt_collarPoint (z := Prod.map id
        (referenceHeights δ) (tubeLift r (y, a)))
      (referenceHeights_mem haD).1).mdifferentiableAt (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
    have heq : (fun z => collarPoint B (Prod.map id (referenceHeights δ) (tubeLift r z)))
        =ᶠ[𝓝 (y, a)] fun z => g z.1 := by
      filter_upwards [(isOpen_Ioo.preimage (continuous_snd.snd.snd :
        Continuous fun z : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ) =>
          z.2.2.2)).mem_nhds (show (y, a).2.2.2 ∈ Ioo 0 (δ / 8) from haD.2.2)] with z hz
      have hz' : z.2.2.2 < δ / 8 := hz.2
      have hz0 : 0 < z.2.2.2 := hz.1
      refine Prod.ext (congrArg (fun c => B (r z.1.1, c)) (signedSquash_of_le_abs hz0 ?_))
        (congrArg (fun c => B (r z.1.2, c)) (signedSquash_of_le_abs hz0 ?_)) <;>
      simp only [Prod.map, tubeLift, referenceHeights, id, abs_neg] <;>
      rw [abs_of_pos (by linarith)] <;> linarith
    have hkey : liftedForm r P (y, a) =
        (show ((EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) × (ℝ × ℝ × ℝ))
            [⋀^Fin (q + 1)]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, _) 𝓘(ℝ, _) Prod.fst
          (fun x => (show (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))
            [⋀^Fin (q + 1)]→L[ℝ] ℝ from Manifold.pullback 𝓘(ℝ, _) _ g R x)) (y, a)) :=
      (pullback_pullback_at (g := tubeLift r) (h := Prod.map id (referenceHeights δ))
        (href.mdifferentiableAt (by simp)) htube Φ).trans
      ((pullback_pullback_at (g := fun z => Prod.map id (referenceHeights δ) (tubeLift r z))
        (h := collarPoint B) hcol ((href.mdifferentiableAt (by simp)).comp _ htube) R).trans
      ((Manifold.pullback_eq_of_eventuallyEq R heq).trans
        (pullback_pullback_at (g := Prod.fst) (h := g) ((hgs y hy').mdifferentiableAt (by simp))
          differentiableAt_fst.mdifferentiableAt R).symm))
    rw [hkey]
    refine (norm_pullback_le Prod.fst _ (y, a)).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) ?_)).trans ((hC₂ y hy).trans (le_abs_self _)))
    rw [fderiv_fst]
    exact ContinuousLinearMap.norm_fst_le _ _ _
  have hst : ‖liftedForm r (stageIntegral Θ (referenceSegment δ)) (y, a)‖ ≤
      C₁ * w ^ (-θ) * (1 + G₀) ^ (q + 1 + 1) := by
    refine norm_liftedForm_stageIntegral_le hU hr (isOpen_heightDomain δ) hΘ
      (contDiff_referenceSegment δ) (fun x hx τ => referenceSegment_mem hx τ) hy' haD
      (mul_nonneg hC₁ (Real.rpow_nonneg hw.1.le _)) (fun τ _ => ?_)
      fun τ hτ => (hG (a, τ) ⟨?_, hτ⟩).trans (le_max_left _ _)
    · have hb := hΘb y hy _ (referenceSegment_mem haD τ)
      have e : (referenceSegment δ (a, τ)).2.2 = w := h3
      rw [add_zero, e, ← mul_rpow_neg hw.1 θ, mul_left_comm] at hb
      exact le_of_mul_le_mul_left hb hw.1
    · rw [mem_closedBall_zero_iff]
      refine norm_prod_le_iff.2 ⟨haD.1.le, norm_prod_le_iff.2 ⟨haD.2.1.le, ?_⟩⟩
      rw [Real.norm_eq_abs, h3, abs_of_pos hw.1]
      linarith [hw.1, hw.2]
  have hsum : liftedForm r (referencePrimitive δ Φ Θ) (y, a) =
      liftedForm r P (y, a) + liftedForm r (stageIntegral Θ (referenceSegment δ)) (y, a) :=
    ContinuousAlternatingMap.ext fun v => rfl
  rw [hsum]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hP hst)) hw.1.le).trans ?_
  rw [← mul_rpow_neg hw.1 θ]
  nlinarith [abs_nonneg C₂, mul_nonneg hw.1.le (Real.rpow_nonneg hw.1.le (-θ)),
    mul_nonneg hC₁ (pow_nonneg (show 0 ≤ 1 + G₀ by positivity) (q + 1 + 1)), hw.1.le]

variable [CompactSpace S]

include h hR hΘ hbound in
/-- **The rest less its reference primitive is mild at the corner** on a tube of the seam. -/
theorem IsSeamCollar.exists_isMildCorner (hgrow : HasCornerGrowth B δ R) (hU : IsOpen U)
    (hι : ContMDiff (𝓡 k) (𝓡 N) ∞ ι) (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U)
    (hιU : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x) :
    ∃ A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)), IsCompact A ∧
      A ⊆ U ×ˢ U ∧ range (Prod.map ι ι) ⊆ interior A ∧
      IsMildCorner r A δ ((Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
        ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R) -
        referencePrimitive δ (Manifold.pullback _ _ (collarPoint B) R)
          (Manifold.pullback _ _ (collarPoint B) R')) := by
  obtain ⟨L, hL, hιL, hLU, hint, hne⟩ := exists_tube_integrable hU hι hr hιU hrι
  obtain ⟨C₁, θ₁, hC₁, h10, h11, hb₁⟩ := hgrow.exists_tube_bound hU hι hr hL hLU
  obtain ⟨C₂, θ₂, hC₂, h20, h21, hb₂⟩ :=
    h.exists_referencePrimitive_bound hU hr hL hLU hR hΘ hbound
  refine ⟨L ×ˢ L, hL.prod hL, prod_mono hLU hLU, ?_, ?_⟩
  · rw [interior_prod_eq]
    rintro _ ⟨x, rfl⟩
    exact ⟨hιL ⟨x.1, rfl⟩, hιL ⟨x.2, rfl⟩⟩
  set Φ := Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R
  set Y := referencePrimitive δ Φ (Manifold.pullback (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ))
    ((𝓡∂ (k + 1)).prod (𝓡∂ (k + 1))) (collarPoint B) R')
  have hmain : ∀ y ∈ L ×ˢ L, ∀ w ∈ Ioo 0 (δ / 10), ∀ a ∈ loopHeights w,
      w * ‖liftedForm r (Φ - Y) (y, a)‖ ≤
        C₁ * (w ^ (1 - θ₁) + w * ((‖ι (r y.1) - ι (r y.2)‖ + w) ^ k)⁻¹) +
          C₂ * (w + w ^ (1 - θ₂)) := fun y hy w hw a ha => by
    rw [show liftedForm r (Φ - Y) (y, a) = liftedForm r Φ (y, a) - liftedForm r Y (y, a) from
      ContinuousAlternatingMap.ext fun v => rfl]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw.1.le).trans ?_
    rw [mul_add]
    exact add_le_add (hb₁ y hy w hw a ha) (hb₂ y hy w hw a ha)
  have hD : ∀ᵐ y ∂(volume.prod volume).restrict (L ×ˢ L),
      y ∈ L ×ˢ L ∧ (‖ι (r y.1) - ι (r y.2)‖ = 0 → k = 0) := by
    refine Filter.Eventually.and (self_mem_ae_restrict (hL.measurableSet.prod hL.measurableSet)) ?_
    rcases Nat.eq_zero_or_pos k with hk | hk
    · exact Eventually.of_forall fun y _ => hk
    · filter_upwards [hne hk] with y hy h0
      exact absurd (by rw [← hrι (r y.1), sub_eq_zero.1 (norm_eq_zero.1 h0), hrι]) hy
  refine ⟨⟨fun y => (C₁ + C₂) * ((δ ^ (1 - θ₁) + δ ^ (1 - θ₂) + δ) +
    (‖ι (r y.1) - ι (r y.2)‖ ^ (k - 1))⁻¹),
        (((integrableOn_const (hL.prod hL).measure_lt_top.ne).add
      hint).integrable.const_mul _), ?_⟩, ?_⟩
  · filter_upwards [hD] with y hy w hw a ha
    have hwδ : w ≤ δ := by linarith [hw.1, hw.2]
    have e₁ := Real.rpow_le_rpow hw.1.le hwδ (show 0 ≤ 1 - θ₁ by linarith)
    have e₂ := Real.rpow_le_rpow hw.1.le hwδ (show 0 ≤ 1 - θ₂ by linarith)
    have e₃ := mul_inv_pow_add_le (k := k) (norm_nonneg (ι (r y.1) - ι (r y.2))) hw.1 hy.2
    have p₁ : 0 ≤ δ ^ (1 - θ₁) := Real.rpow_nonneg h.pos.le _
    have p₂ : 0 ≤ δ ^ (1 - θ₂) := Real.rpow_nonneg h.pos.le _
    have p₃ : 0 ≤ (‖ι (r y.1) - ι (r y.2)‖ ^ (k - 1))⁻¹ := by positivity
    refine (hmain y hy.1 w hw a ha).trans ?_
    rw [add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC₁) (mul_le_mul_of_nonneg_left ?_ hC₂) <;>
      linarith [h.pos]
  · filter_upwards [hD] with y hy ε hε
    set d := ‖ι (r y.1) - ι (r y.2)‖
    have hlim : Tendsto (fun w : ℝ => C₁ * (w ^ (1 - θ₁) + w * ((d + w) ^ k)⁻¹) +
        C₂ * (w + w ^ (1 - θ₂))) (𝓝[>] 0) (𝓝 0) := by
      have hpos : ∀ θ : ℝ, θ < 1 → Tendsto (fun w : ℝ => w ^ (1 - θ)) (𝓝[>] 0) (𝓝 0) :=
          fun θ hθ => by
        have hc := (Real.continuous_rpow_const (show 0 ≤ 1 - θ by linarith)).tendsto 0
        rw [Real.zero_rpow (by linarith)] at hc
        exact hc.mono_left nhdsWithin_le_nhds
      have hid : Tendsto (fun w : ℝ => w) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      have hmid : Tendsto (fun w : ℝ => w * ((d + w) ^ k)⁻¹) (𝓝[>] 0) (𝓝 0) := by
        have hc : ContinuousAt (fun w : ℝ => w * ((d + w) ^ k)⁻¹) 0 := by
          refine continuousAt_id.mul (((continuous_const.add continuous_id).pow k).continuousAt.inv₀
              ?_)
          show (d + 0) ^ k ≠ 0
          rw [add_zero]
          exact fun h0 => (pow_eq_zero_iff'.1 h0).2 (hy.2 (pow_eq_zero_iff'.1 h0).1)
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using (((hpos θ₁ h11).add hmid).const_mul C₁).add ((hid.add (hpos θ₂ h21)).const_mul C₂)
    filter_upwards [hlim.eventually (gt_mem_nhds hε),
      Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 10 by linarith [h.pos])] with w hw hwI a ha
    exact (hmain y hy.1 w hwI a ha).trans hw.le

end QuantisationTheory.BVBFV.SeamRegularisation

end
