/-
Squashed readings of half orders in windows.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.StrataBase
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.BandStability

/-!
# Squashed readings in a window

A form over feet, two heights and a width read by a point and the two squashed heights as a form
regular along the strata, whose parts grow of orders below half the numbers of normal vectors, is
stable in windows: it tends to its part without heights.  On velocities of the heights of the order
of the roots of heights or width it is bounded.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.squashedPair`: the squashed heights.
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSquashedReading`: the reading.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.exists_squashedPair_velocity_le`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSquashedReading.isTameStable`
* `QuantisationTheory.BVBFV.SeamRegularisation.HasSquashedReading.exists_bound`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric Module
open scoped ContDiff Topology
open QuantisationTheory.BVBFV.ClusterLimit

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Both heights squashed by the width. -/
def squashedPair (h : ℝ × ℝ × ℝ) : Fin 2 → ℝ :=
  ![signedSquash h.2.2 h.1, signedSquash h.2.2 h.2.1]

theorem contDiffAt_squashedPair {h : ℝ × ℝ × ℝ} (hw : 0 < h.2.2) :
    ContDiffAt ℝ ∞ squashedPair h := by
  have hs : ∀ g : ℝ × ℝ × ℝ → ℝ, ContDiffAt ℝ ∞ g h →
      ContDiffAt ℝ ∞ (fun y => signedSquash y.2.2 (g y)) h := fun g hg =>
    (contDiffOn_signedSquash.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds
      (show (h.2.2, g h) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hw, trivial⟩))).comp h
      (f := fun y => (y.2.2, g y)) (contDiffAt_snd.snd.prodMk hg)
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hs _ contDiffAt_fst
  · exact hs _ contDiffAt_snd.fst

/-- A squashed height is at most the height and nine widths. -/
theorem abs_signedSquash_le {w a : ℝ} (hw : 0 < w) : |signedSquash w a| ≤ |a| + 9 * w :=
  (abs_signedSquash_lt hw (by linarith [abs_nonneg a]) (by linarith)).le

/-- The derivative of the squashed height in height and width. -/
theorem fderiv_squashed_apply {σ : ℝ} (hσ : σ ≠ 0) (a α ρ : ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ => signedSquash y.2 y.1) (a, σ) (α, ρ) =
      (signedSquash 1 (a / σ) - a / σ * deriv (signedSquash 1) (a / σ)) * ρ +
        deriv (signedSquash 1) (a / σ) * α := by
  have h : HasFDerivAt (fun y : ℝ × ℝ => signedSquash y.2 y.1)
      ((signedSquash 1 (a / σ) - a / σ * deriv (signedSquash 1) (a / σ)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ +
        deriv (signedSquash 1) (a / σ) • ContinuousLinearMap.fst ℝ ℝ ℝ) (a, σ) :=
    hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) hσ
  rw [h.fderiv]
  simp

/-- **The velocity of the squashed heights** is at most a multiple of their square roots, when
those of the heights are of the roots of heights or width and that of the width of its root. -/
theorem exists_squashedPair_velocity_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ (h u : ℝ × ℝ × ℝ) (A : ℝ),
    0 < h.2.2 → 0 ≤ A → |u.1| ≤ A * √(max h.2.2 |h.1|) →
      |u.2.1| ≤ A * √(max h.2.2 |h.2.1|) → |u.2.2| ≤ A * √h.2.2 →
        ∀ i, |fderiv ℝ squashedPair h u i| ≤ K * A * √|squashedPair h i| := by
  obtain ⟨K₀, hK₀, hK⟩ := exists_deriv_signedSquash_le
  refine ⟨3 * K₀ + 1, by positivity, fun h u A hw hA h1 h2 h3 => ?_⟩
  have hone : ∀ a α : ℝ, |α| ≤ A * √(max h.2.2 |a|) →
      |fderiv ℝ (fun y : ℝ × ℝ => signedSquash y.2 y.1) (a, h.2.2) (α, u.2.2)| ≤
        (3 * K₀ + 1) * A * √|signedSquash h.2.2 a| := fun a α hα => by
    rw [fderiv_squashed_apply hw.ne', signedSquash_eq_mul h.2.2 a, abs_mul, abs_of_pos hw,
      Real.sqrt_mul hw.le]
    set x := a / h.2.2 with hx
    set m := √|signedSquash 1 x| with hm
    obtain ⟨k1, k2, k3⟩ := hK x
    have hm0 : 0 ≤ m := Real.sqrt_nonneg _
    have hsw := Real.sqrt_nonneg h.2.2
    have hfirst : |(signedSquash 1 x - x * deriv (signedSquash 1) x) * u.2.2| ≤
        K₀ * A * (√h.2.2 * m) := by
      rw [abs_mul]
      exact (mul_le_mul k1 h3 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have hsecond : |deriv (signedSquash 1) x * α| ≤ (2 * K₀ + 1) * A * (√h.2.2 * m) := by
      rw [abs_mul]
      have ha : |a| = h.2.2 * |x| := by
        rw [hx, abs_div, abs_of_pos hw, mul_div_cancel₀ _ hw.ne']
      rcases le_or_gt |x| 4 with h4 | h4
      · have hα' : |α| ≤ A * (2 * √h.2.2) := hα.trans (mul_le_mul_of_nonneg_left (by
          rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le],
            ← Real.sqrt_mul (by norm_num)]
          exact Real.sqrt_le_sqrt (max_le (by linarith) (by rw [ha]; nlinarith))) hA)
        refine (mul_le_mul (k2 h4) hα' (abs_nonneg _) (by positivity)).trans ?_
        nlinarith [mul_nonneg hA (mul_nonneg hsw hm0)]
      · rw [k3 h4, abs_one, one_mul]
        refine hα.trans ?_
        rw [max_eq_right (by rw [ha]; nlinarith), ha, Real.sqrt_mul hw.le, hm,
          signedSquash_of_le_abs one_pos (by linarith), mul_assoc (2 * K₀ + 1)]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact ((abs_add_le _ _).trans (add_le_add hfirst hsecond)).trans (le_of_eq (by ring))
  have hd : ∀ a : ℝ, DifferentiableAt ℝ (fun y : ℝ × ℝ => signedSquash y.2 y.1) (a, h.2.2) :=
    fun a => ((hasFDerivAt_signedSquash (ContinuousLinearMap.id ℝ ℝ) hw.ne' :
      HasFDerivAt (fun y : ℝ × ℝ => signedSquash y.2 y.1) _ (a, h.2.2))).differentiableAt
  have hcomp : ∀ (i : Fin 2) (π : ℝ × ℝ × ℝ →L[ℝ] ℝ),
      (fun y => squashedPair y i) = (fun y => signedSquash y.2.2 (π y)) →
      fderiv ℝ squashedPair h u i =
        fderiv ℝ (fun y : ℝ × ℝ => signedSquash y.2 y.1) (π h, h.2.2) (π u, u.2.2) := by
    intro i π e
    have h' : HasFDerivAt (fun y => signedSquash y.2.2 (π y))
        ((fderiv ℝ (fun y : ℝ × ℝ => signedSquash y.2 y.1) (π h, h.2.2)).comp
          (π.prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        h :=
      (hd (π h)).hasFDerivAt.comp (f := fun y : ℝ × ℝ × ℝ => (π y, y.2.2)) h
        (π.hasFDerivAt.prodMk (hasFDerivAt_snd.comp h hasFDerivAt_snd))
    rw [← e] at h'
    exact DFunLike.congr_fun (((hasFDerivAt_pi'.1 ((contDiffAt_squashedPair hw).differentiableAt
      (by simp)).hasFDerivAt) i).unique h') u
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [hcomp 0 (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) rfl]
    exact hone _ _ h1
  · rw [hcomp 1 ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) rfl]
    exact hone _ _ h2

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ}

/-- **A squashed reading**: over the feet in `O`, at heights and width up to `r`, the form is the
pull-back by a point smooth in feet and heights and by the squashed heights of a form regular
along the strata of less than half the orders. -/
def HasSquashedReading (O : Set X) (r : ℝ)
    (D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∃ (d : ℕ) (W : Set (X × (ℝ × ℝ))) (ψ : X × (ℝ × ℝ) → EuclideanSpace ℝ (Fin d))
    (U : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ) →
      (EuclideanSpace ℝ (Fin d) × (Fin 2 → ℝ)) [⋀^Fin q]→L[ℝ] ℝ),
    IsOpen W ∧ O ×ˢ closedBall 0 r ⊆ W ∧ ContDiffOn ℝ ∞ ψ W ∧ MapsTo ψ W U ∧
      IsStrataRegular (finBasis ℝ (EuclideanSpace ℝ (Fin d))) U F ∧
      (∀ (T : Finset (Fin 2)) (c : T → Bool)
        (w : Fin q → Fin (finrank ℝ (EuclideanSpace ℝ (Fin d))) ⊕ T), ∃ k : T → ℝ,
        (∀ j, k j < normalCount w j / 2) ∧ HasOrder U 0 k fun z => strataPart T c F z fun l =>
          heightVector (finBasis ℝ (EuclideanSpace ℝ (Fin d))) (w l)) ∧
      ∀ v ∈ O, ∀ h : ℝ × ℝ × ℝ, |h.1| ≤ r → |h.2.1| ≤ r → h.2.2 ∈ Ioc 0 r →
        ∀ u : Fin q → X × (ℝ × ℝ × ℝ), D (v, h) u = F (ψ (v, (h.1, h.2.1)), squashedPair h)
          fun i => (fderiv ℝ ψ (v, (h.1, h.2.1)) ((u i).1, ((u i).2.1, (u i).2.2.1)),
            fderiv ℝ squashedPair h (u i).2)

variable [FiniteDimensional ℝ X] {O : Set X} {r : ℝ}
  {D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

omit [FiniteDimensional ℝ X] in
/-- The part without heights, read by the point, is continuous, the rest small with heights and
width. -/
theorem HasSquashedReading.exists_limit (hD : HasSquashedReading O r D)
    (hO : IsCompact O) (A : ℝ) :
    ∃ Q : (X × (ℝ × ℝ)) × (Fin q → X × (ℝ × ℝ)) → ℝ,
      ContinuousOn Q ((O ×ˢ closedBall 0 r) ×ˢ univ) ∧ ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
        (∃ M, ∀ r', r' ∈ Icc 0 r → r' ≤ 1 → ∀ v ∈ O, ∀ h : ℝ × ℝ × ℝ, |h.1| ≤ r' → |h.2.1| ≤ r' →
          h.2.2 ∈ Ioc 0 r' → ∀ u : Fin q → X × (ℝ × ℝ × ℝ), (∀ i, ‖(u i).1‖ ≤ A ∧
            |(u i).2.1| ≤ A * √(max h.2.2 |h.1|) ∧ |(u i).2.2.1| ≤ A * √(max h.2.2 |h.2.1|) ∧
            |(u i).2.2.2| ≤ A * √h.2.2) →
          |D (v, h) u - Q ((v, (h.1, h.2.1)),
            fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))| ≤ M ∧
          |D (v, h) u - Q ((v, (h.1, h.2.1)),
            fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))| ≤ κ r') := by
  obtain ⟨d, W, ψ, U, F, hW, hOW, hψ, hψU, hF, hord, hread⟩ := hD
  set G : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) [⋀^Fin q]→L[ℝ] ℝ :=
    baseReading F id (fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) (0 : Fin 2 → (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) ∅
  have hG : ContinuousOn G U := (continuousOn_baseReading (a := (0 : Fin 2 → (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ))
    (B := ∅) (O := U) (φ := id)
    (φ' := fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) hF continuousOn_id
    continuousOn_const (mapsTo_id U)).mono fun x hx =>
      ⟨hx, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  refine ⟨fun p => G (ψ p.1) fun i => fderiv ℝ ψ p.1 (p.2 i), ?_, ?_⟩
  · refine continuous_eval.comp_continuousOn (ContinuousOn.prodMk ?_ (continuousOn_pi.2 fun i => ?_))
    · exact (hG.comp hψ.continuousOn hψU).comp continuousOn_fst fun p hp => hOW hp.1
    · exact ((hψ.continuousOn_fderiv_of_isOpen hW (by simp)).comp continuousOn_fst
        fun p hp => hOW hp.1).clm_apply ((continuous_apply i).comp continuous_snd).continuousOn
  have hKc : IsCompact (O ×ˢ closedBall (0 : ℝ × ℝ) r) := hO.prod (isCompact_closedBall 0 r)
  have hψc := hψ.continuousOn.mono hOW
  obtain ⟨P, hP⟩ := hKc.exists_bound_of_continuousOn
    ((hψ.continuousOn_fderiv_of_isOpen hW (by simp)).mono hOW)
  obtain ⟨K, hK, hvel⟩ := exists_squashedPair_velocity_le
  obtain ⟨κ', hκ', hb⟩ := exists_restStrata_le (b := finBasis ℝ (EuclideanSpace ℝ (Fin d))) hord ∅
    (hKc.image_of_continuousOn hψc)
    (fun x ⟨p, hp, hpx⟩ => hpx ▸ hψU (hOW hp)) (T := 10) (by norm_num)
    (A := K * |A| + 1) (by positivity) (|P| * |A|)
  refine ⟨κ', hκ', κ' 1, fun r' hr' hr1 v hv h ha hb' hw u hu => ?_⟩
  have hmem : (v, (h.1, h.2.1)) ∈ O ×ˢ closedBall (0 : ℝ × ℝ) r :=
    ⟨hv, mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨ha.trans hr'.2, hb'.trans hr'.2⟩)⟩
  have hvl : ∀ i, ‖fderiv ℝ ψ (v, (h.1, h.2.1)) ((u i).1, ((u i).2.1, (u i).2.2.1))‖ ≤
      |P| * |A| := fun i => by
    obtain ⟨a1, a2, a3, -⟩ := hu i
    have hA : 0 ≤ A := (norm_nonneg _).trans a1
    refine ((fderiv ℝ ψ (v, (h.1, h.2.1))).le_opNorm _).trans (mul_le_mul
      ((hP _ hmem).trans (le_abs_self P)) ?_ (norm_nonneg _) (abs_nonneg P))
    rw [abs_of_nonneg hA]
    have hs : ∀ a : ℝ, |a| ≤ r' → A * √(max h.2.2 |a|) ≤ A := fun a ha =>
      mul_le_of_le_one_right hA ((Real.sqrt_le_left zero_le_one).2
        (by rw [one_pow]; exact max_le (hw.2.trans hr1) (ha.trans hr1)))
    exact norm_prod_le_iff.2 ⟨a1, norm_prod_le_iff.2 ⟨a2.trans (hs _ ha), a3.trans (hs _ hb')⟩⟩
  have hv2 : ∀ i j, |fderiv ℝ squashedPair h (u i).2 j| ≤
      (K * |A| + 1) * √|squashedPair h j| := fun i j => by
    obtain ⟨-, a2, a3, a4⟩ := hu i
    refine (hvel h (u i).2 |A| hw.1 (abs_nonneg A)
      (a2.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)))
      (a3.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _)))
      (a4.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.sqrt_nonneg _))) j).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
  have hsize : ∀ j, |squashedPair h j| ≤ r' * 10 := Fin.forall_fin_two.2
    ⟨(abs_signedSquash_le hw.1).trans (by linarith [hw.2]),
      (abs_signedSquash_le hw.1).trans (by linarith [hw.2])⟩
  have key : ∀ ρ, 0 ≤ ρ → r' ≤ ρ → |D (v, h) u - G (ψ (v, (h.1, h.2.1))) fun i =>
      fderiv ℝ ψ (v, (h.1, h.2.1)) ((u i).1, ((u i).2.1, (u i).2.2.1))| ≤ κ' ρ := fun ρ h0 hρ => by
    have h' := hb ρ h0 _ (mem_image_of_mem ψ hmem) (squashedPair h)
      (fun i hi => absurd hi (Finset.notMem_empty i))
      (fun i => (hsize i).trans (by linarith [hr'.1]))
      (fun i _ => (hsize i).trans (by linarith))
      (fun i => (fderiv ℝ ψ (v, (h.1, h.2.1)) ((u i).1, ((u i).2.1, (u i).2.2.1)),
        fderiv ℝ squashedPair h (u i).2)) fun i => ⟨hvl i, hv2 i⟩
    rw [hread v hv h (ha.trans hr'.2) (hb'.trans hr'.2) ⟨hw.1, hw.2.trans hr'.2⟩ u]
    refine le_trans (le_of_eq (congrArg (fun x => |_ - x|) ?_)) h'
    refine (baseReading_apply _ _).trans ?_
    simp only [Finset.powerset_empty, Finset.sum_singleton, id_eq,
      ContinuousLinearMap.coe_id', Pi.zero_apply, zero_apply]
    rw [← stratumSum_keepHeights, ← stratumSum_keepHeights ∅ (ψ (v, (h.1, h.2.1)), squashedPair h)]
    simp [keepHeights_apply, comp_def]
  exact ⟨key 1 zero_le_one hr1, key r' hr'.1 le_rfl⟩

/-- **A squashed reading is stable.** -/
theorem HasSquashedReading.isTameStable (hD : HasSquashedReading O r D) (hr : 0 < r)
    (hO : IsCompact O) : IsTameStable O D := fun C ε hε => by
  obtain ⟨Q, hQ, κ, hκ, M, hb⟩ := hD.exists_limit hO (|C| + 1)
  set C' := |C| + 1
  have hC' : 0 < C' := by positivity
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (((hO.prod (isCompact_closedBall (0 : ℝ × ℝ) r)).prod
      (isCompact_closedBall (0 : Fin q → X × (ℝ × ℝ)) C')).uniformContinuousOn_of_continuous
        (hQ.mono (prod_mono Subset.rfl (subset_univ _)))) (ε / 4) (by positivity)
  obtain ⟨r₁, hr₁, hκb⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hκ.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity)))
  set σ := min (min (r / C') (1 / C')) (min (ρ / (2 * C')) (min ((ρ / (2 * C')) ^ 2) (r₁ / (2 * C'))))
  have hσ : 0 < σ := by positivity
  refine ⟨σ, hσ, fun v hv w hw h hh h' hh' u u' hu hu' he => ?_⟩
  obtain ⟨hw0, hwσ⟩ := hw
  simp only [σ, le_min_iff, le_div_iff₀ hC'] at hwσ
  obtain ⟨⟨hwr, hw1⟩, hwρ, hwρ2, hwr₁⟩ := hwσ
  rw [le_div_iff₀ (by positivity)] at hwρ hwr₁
  have hw1' : w ≤ 1 := (le_mul_of_one_le_right hw0.le (by simp [C'])).trans hw1
  have hsw : √w * C' ≤ ρ / 2 := by
    have h1 := Real.sqrt_le_sqrt hwρ2
    rw [Real.sqrt_sq (by positivity)] at h1
    refine (mul_le_mul_of_nonneg_right h1 hC'.le).trans_eq ?_
    field_simp
  have hsw1 : √w ≤ 1 := (Real.sqrt_le_left zero_le_one).2 (by rwa [one_pow])
  have centre : ∀ (h : ℝ × ℝ × ℝ), h ∈ windowHeights C w → ∀ u : Fin q → X × (ℝ × ℝ × ℝ),
      IsTame C w u → |D (v, h) u - Q ((v, (0, 0)), fun i => ((u i).1, (0, 0)))| ≤ ε / 2 := by
    intro h hh u hu
    have hC : ∀ i, ‖(u i).1‖ ≤ C' ∧ ‖(u i).2‖ ≤ C' * √w := hu.mono
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨k1, k2, k3⟩ := windowHeights_mono hw0.le
      ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one) : C ≤ C') hh
    have hww : h.2.2 ≤ C' * w := by rw [k3]; exact le_mul_of_one_le_left hw0.le (by simp [C'])
    obtain ⟨-, hbound⟩ := hb (C' * w) ⟨by positivity, by linarith [mul_comm C' w]⟩
      (by linarith [mul_comm C' w]) v hv h k1 k2 ⟨by rw [k3]; exact hw0, hww⟩ u fun i => by
        obtain ⟨a1, a2⟩ := hC i
        obtain ⟨b1, b2⟩ := norm_prod_le_iff.1 a2
        obtain ⟨b3, b4⟩ := norm_prod_le_iff.1 b2
        have hm : ∀ a : ℝ, C' * √w ≤ C' * √(max h.2.2 |a|) := fun a =>
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by rw [k3]; exact le_max_left _ _)) hC'.le
        exact ⟨a1, b1.trans (hm _), b3.trans (hm _), by rw [k3]; exact b4⟩
    have hκ' : κ (C' * w) < ε / 4 := hκb ⟨by positivity, by nlinarith⟩
    have hz : ∀ (a b : ℝ), |a| ≤ C' * w → |b| ≤ C' * w →
        (v, (a, b)) ∈ O ×ˢ closedBall (0 : ℝ × ℝ) r := fun a b ha hb' =>
      ⟨hv, mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
        ⟨ha.trans (by linarith [mul_comm C' w]), hb'.trans (by linarith [mul_comm C' w])⟩)⟩
    have hcl := hunif ((v, (h.1, h.2.1)), fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))
      ⟨hz _ _ k1 k2, mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hC'.le).2 fun i => ?_)⟩
      ((v, (0, 0)), fun i => ((u i).1, (0, 0)))
      ⟨hz _ _ (by rw [abs_zero]; positivity) (by rw [abs_zero]; positivity),
        mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hC'.le).2 fun i =>
          norm_prod_le_iff.2 ⟨(hC i).1, by simp [hC'.le]⟩)⟩ ?_
    · rw [Real.dist_eq] at hcl
      exact (abs_sub_le _ (Q ((v, (h.1, h.2.1)),
        fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))) _).trans (by linarith)
    · obtain ⟨a1, a2⟩ := hC i
      obtain ⟨b1, b2⟩ := norm_prod_le_iff.1 a2
      exact norm_prod_le_iff.2 ⟨a1, norm_prod_le_iff.2
        ⟨b1.trans (mul_le_of_le_one_right hC'.le hsw1),
          (norm_prod_le_iff.1 b2).1.trans (mul_le_of_le_one_right hC'.le hsw1)⟩⟩
    · refine max_lt ?_ ((dist_pi_lt_iff hρ).2 fun i => ?_)
      · refine max_lt (by rwa [dist_self]) ?_
        rw [← Prod.zero_eq_mk, dist_zero_right]
        exact (norm_prod_le_iff.2 ⟨k1, k2⟩).trans_lt (by nlinarith)
      · refine max_lt (by rwa [dist_self]) ?_
        rw [← Prod.zero_eq_mk, dist_zero_right]
        have hαβ : ‖((u i).2.1, (u i).2.2.1)‖ ≤ C' * √w :=
          norm_prod_le_iff.2 ⟨(norm_prod_le_iff.1 (hC i).2).1,
            (norm_prod_le_iff.1 (norm_prod_le_iff.1 (hC i).2).2).1⟩
        exact hαβ.trans_lt (by linarith [mul_comm C' √w])
  have hu'' := centre h' hh' u' hu'
  rw [show (fun i => ((u' i).1, ((0 : ℝ), (0 : ℝ)))) = fun i => ((u i).1, (0, 0)) from
    funext fun i => by rw [he i]] at hu''
  have hu₁ := centre h hh u hu
  rw [abs_le] at hu'' hu₁ ⊢
  exact ⟨by linarith [hu''.2, hu₁.1], by linarith [hu''.1, hu₁.2]⟩

/-- **A squashed reading is bounded**, also at velocities of the heights of the order of their
roots. -/
theorem HasSquashedReading.exists_bound (hD : HasSquashedReading O r D) (hr : 0 < r)
    (hO : IsCompact O) (A : ℝ) :
    ∃ M r₀ : ℝ, 0 < r₀ ∧ ∀ v ∈ O, ∀ h : ℝ × ℝ × ℝ, |h.1| ≤ r₀ → |h.2.1| ≤ r₀ →
      h.2.2 ∈ Ioc 0 r₀ → ∀ u : Fin q → X × (ℝ × ℝ × ℝ), (∀ i, ‖(u i).1‖ ≤ A ∧
          |(u i).2.1| ≤ A * √(max h.2.2 |h.1|) ∧ |(u i).2.2.1| ≤ A * √(max h.2.2 |h.2.1|) ∧
          |(u i).2.2.2| ≤ A * √h.2.2) →
        |D (v, h) u| ≤ M := by
  obtain ⟨Q, hQ, κ, -, M, hb⟩ := hD.exists_limit hO A
  obtain ⟨M', hM'⟩ := ((hO.prod (isCompact_closedBall (0 : ℝ × ℝ) r)).prod
    (isCompact_closedBall (0 : Fin q → X × (ℝ × ℝ)) |A|)).exists_bound_of_continuousOn
      (hQ.mono (prod_mono Subset.rfl (subset_univ _)))
  refine ⟨|M| + |M'|, min r 1, lt_min hr one_pos, fun v hv h ha hb' hw u hu => ?_⟩
  obtain ⟨h1, -⟩ := hb (min r 1) ⟨(lt_min hr one_pos).le, min_le_left _ _⟩ (min_le_right _ _)
    v hv h ha hb' hw u hu
  have hm : ‖Q ((v, (h.1, h.2.1)), fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))‖ ≤ M' := by
    refine hM' _ ⟨⟨hv, mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨ha.trans (min_le_left _ _), hb'.trans (min_le_left _ _)⟩)⟩,
      mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (abs_nonneg A)).2 fun i => ?_)⟩
    obtain ⟨a1, a2, a3, -⟩ := hu i
    have hA : 0 ≤ A := (norm_nonneg _).trans a1
    have hs : ∀ a : ℝ, |a| ≤ min r 1 → A * √(max h.2.2 |a|) ≤ A := fun a ha =>
      mul_le_of_le_one_right hA ((Real.sqrt_le_left zero_le_one).2 (by
        rw [one_pow]; exact (max_le hw.2 ha).trans (min_le_right _ _)))
    rw [abs_of_nonneg hA]
    exact norm_prod_le_iff.2 ⟨a1, norm_prod_le_iff.2 ⟨a2.trans (hs _ ha), a3.trans (hs _ hb')⟩⟩
  rw [Real.norm_eq_abs] at hm
  have := abs_sub_le (D (v, h) u) (Q ((v, (h.1, h.2.1)),
    fun i => ((u i).1, ((u i).2.1, (u i).2.2.1)))) 0
  rw [sub_zero, sub_zero] at this
  linarith [le_abs_self M, le_abs_self M']

end QuantisationTheory.BVBFV.SeamRegularisation

end
