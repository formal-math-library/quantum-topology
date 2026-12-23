import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Pieces

/-!
# Fine cuts

A thin cut is fine when its width is admissible, the height has no critical point up to the small
height, and near the rim the height and the imaginary part of the sheet map are independent. Then
the small height is transversal to the edge of the cut, so its parts above and below are surfaces
with boundary whose Euler characteristics add up.

## Main definitions

* `Canon.Sutured.CutCollar.Bounds.IsFine`

## Main results

* `Canon.Sutured.CutCollar.Bounds.exists_isFine`
* `Canon.Sutured.CutCollar.Bounds.IsFine.isLevelPart_above`, `isLevelPart_below`
* `Canon.Sutured.CutCollar.Bounds.IsFine.isLevelSplit`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} (B : C.Bounds)

/-- The height less a constant has the differential of the height. -/
theorem hasMFDerivAt_height_sub (c : ℝ) (z : N) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => P.height y - c) z
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z) :=
  (((P.isCompactSide.contMDiff z).mdifferentiableAt
    (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt.sub
      (hasMFDerivAt_const c z)).congr_mfderiv
    (ContinuousLinearMap.ext fun v =>
      show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v) - 0 = _ from sub_zero _)

/-- A thin cut of admissible width, with height and sheet map independent near the rim. -/
structure IsFine (c ε : ℝ) : Prop extends B.IsThin c ε where
  admissible : P.IsAdmissibleWidth φ ε
  four_mul_height_le : 4 * c ≤ C.depth
  regular_height : ∀ z, 0 ≤ P.height z → P.height z ≤ c →
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z ≠ 0
  transverse_rim : ∀ z, 0 ≤ P.height z → P.height z ≤ c → cutGauge φ z ≤ 2 * ε / c →
    0 < (φ z).re ∧ Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) z)

/-- For each small height every small width is fine. -/
theorem exists_isFine [IsManifold (𝓡 3) ∞ N] [T2Space N] (hφ : P.IsSheet φ) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioc 0 c₀, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, B.IsFine c ε := by
  obtain ⟨c₁, hc₁, hthin⟩ := B.exists_isThin
  set U : Set N := interior {y | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0}
  set V : Set N := interior {y | 0 < (φ y).re ∧
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, (φ z).im)) y)}
  have hU : ∀ y, P.height y = 0 → y ∈ U := fun y hy => by
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [eventually_surjective_mfderiv P.isCompactSide.contMDiff
      (surjective_mfderiv_of_ne_zero (P.isCompactSide.regular y hy))] with z hz h0
    obtain ⟨v, hv⟩ := hz (1 : ℝ)
    rw [h0] at hv
    exact zero_ne_one (α := ℝ) hv
  have hV : ∀ y, P.height y = 0 → cutGauge φ y = 0 → y ∈ V := fun y hy hg => by
    have h1 : φ y = 1 := sub_eq_zero.1 (Complex.normSq_eq_zero.1 hg)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [(Complex.continuous_re.comp hφ.contMDiff.continuous).continuousAt.eventually
        (lt_mem_nhds (show (0 : ℝ) < (φ y).re by simp [h1])),
      eventually_surjective_mfderiv (P.isCompactSide.contMDiff.prodMk_space
        (Complex.imCLM.contMDiff.comp hφ.contMDiff)) (hφ.transverse y hy h1)] with z hz hz'
    exact ⟨hz, hz'⟩
  -- the height and the gauge are not both small off these sets
  have hmin : ∀ {K : Set N}, IsCompact K → (∀ y ∈ K, 0 ≤ P.height y) → ∀ f : N → ℝ, Continuous f →
      (∀ y ∈ K, 0 < max (P.height y) (f y)) → ∃ m > (0 : ℝ), ∀ y ∈ K, m ≤ max (P.height y) (f y) :=
    fun {K} hK _ f hf hpos => by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, fun y hy => hy.elim⟩
      obtain ⟨y, hy, hle⟩ := hK.exists_isMinOn hne (P.continuous_height.max hf).continuousOn
      exact ⟨_, hpos y hy, fun z hz => hle hz⟩
  obtain ⟨m₁, hm₁, hU'⟩ := hmin (P.isCompact_side.diff isOpen_interior : IsCompact (P.side \ U))
    (fun y hy => hy.1) (fun _ => 0) continuous_const fun y hy =>
      lt_max_of_lt_left (lt_of_le_of_ne hy.1 fun h => hy.2 (hU y h.symm))
  obtain ⟨m₂, hm₂, hV'⟩ := hmin (P.isCompact_side.diff isOpen_interior : IsCompact (P.side \ V))
    (fun y hy => hy.1) (cutGauge φ) (contMDiff_cutGauge hφ.contMDiff).continuous fun y hy => by
      by_contra! h
      rw [max_le_iff] at h
      exact hy.2 (hV y (le_antisymm h.1 hy.1) (le_antisymm h.2 (Complex.normSq_nonneg _)))
  refine ⟨min (min c₁ (C.depth / 4)) (min (m₁ / 2) (m₂ / 2)),
    lt_min (lt_min hc₁ (by linarith [C.depth_pos])) (lt_min (half_pos hm₁) (half_pos hm₂)),
    fun c hc => ?_⟩
  have hc' := le_min_iff.1 hc.2
  have hc₁' := le_min_iff.1 hc'.1
  obtain ⟨ε₁, hε₁, hε⟩ := hthin c ⟨hc.1, hc₁'.1⟩
  obtain ⟨ε₂, hε₂, hadm⟩ := hφ.exists_isAdmissibleWidth hε₁
  refine ⟨min ε₂ (m₂ * c / 4), lt_min hadm.1 (by nlinarith [hc.1]), fun ε he => ?_⟩
  have he' := le_min_iff.1 he.2
  have hc'' := le_min_iff.1 hc'.2
  refine ⟨hε ε ⟨he.1, he'.1.trans hε₂⟩, hadm.mono ⟨he.1, he'.1⟩, by linarith [hc₁'.2],
      fun z h0 h1 => ?_,
    fun z h0 h1 hg => ?_⟩
  · by_contra hd
    have := hU' z ⟨h0, fun h => interior_subset (s := {y |
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y ≠ 0}) h hd⟩
    rcases le_max_iff.1 this with h | h <;> linarith [hc''.1]
  · by_contra hd
    have := hV' z ⟨h0, fun h => hd (interior_subset h :)⟩
    have h3 : 2 * ε / c ≤ m₂ / 2 := by
      rw [div_le_iff₀ hc.1]; linarith [he'.2]
    rcases le_max_iff.1 this with h | h <;> linarith [hc''.2]

namespace IsFine

variable {B} {c ε : ℝ} (hB : B.IsFine c ε)
include hB

/-- The edge of the cut lies in the open piece, no nearer the edge than a quarter of the width. -/
theorem width_div_le_height (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0) :
    ε / 4 ≤ P.height z := by
  have h := (P.cutHeight_nonneg_subset hB.width_pos (show 0 ≤ P.cutHeight φ ε z from hz.ge)).1
  have hn := normSq_sub_one_eq (hφ.norm_eq_one z h.le)
  have hre : -(φ z).re ≤ ‖φ z‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  rw [hφ.norm_eq_one z h.le] at hre
  have he : cutGauge φ z * P.height z = ε := sub_eq_zero.1 hz
  have : cutGauge φ z ≤ 4 := by rw [cutGauge, hn]; linarith
  have h' : 0 ≤ P.height z := le_of_lt h
  nlinarith [mul_le_mul_of_nonneg_right this h']

/-- At the small height the edge of the cut crosses the levels of the height. -/
theorem surjective_cutHeight_height (hφ : P.IsSheet φ) {z : N} (hz : P.cutHeight φ ε z = 0)
    (hh : P.height z = c) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.cutHeight φ ε y, P.height y)) z) := by
  have hc := hB.height_pos
  obtain ⟨-, hle, -, hre, hne⟩ := hB.toIsThin.near_sheet hφ hz (by linarith)
  obtain ⟨-, hs⟩ := hB.transverse_rim z (hh ▸ hc.le) hh.le hle
  set v := (φ z).im
  have hv : v ^ 2 < 1 := by
    have h := Complex.normSq_apply (φ z)
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one z (hh ▸ hc.le)] at h
    nlinarith [mul_pos hre hre]
  set Φ : ℝ → ℝ := fun r => 2 - 2 * Real.sqrt (1 - r ^ 2)
  have hsq : 0 < Real.sqrt (1 - v ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hd : HasDerivAt Φ (2 * v / Real.sqrt (1 - v ^ 2)) v := by
    have := (((hasDerivAt_pow 2 v).const_sub 1).sqrt (by linarith)).const_mul 2 |>.const_sub 2
    refine this.congr_deriv ?_
    field_simp
    norm_num
  have heq : (fun y => P.cutHeight φ ε y) =ᶠ[𝓝 z]
      fun y => Φ (φ y).im * P.height y - ε := by
    filter_upwards [(isOpen_lt continuous_const P.continuous_height).mem_nhds
        (show (0 : ℝ) < P.height z by linarith),
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show (0 : ℝ) < (φ z).re from hre)] with y hy hy'
    have h := Complex.normSq_apply (φ y)
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one y (le_of_lt hy), one_pow] at h
    have : Real.sqrt (1 - (φ y).im ^ 2) = (φ y).re := by
      rw [show 1 - (φ y).im ^ 2 = (φ y).re ^ 2 by rw [h]; ring]
      exact Real.sqrt_sq (le_of_lt hy')
    simp only [cutHeight, cutGauge, normSq_sub_one_eq (hφ.norm_eq_one y (le_of_lt hy)), Φ, this]
    ring
  set a := 2 * v / Real.sqrt (1 - v ^ 2) * c
  have ha : a ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hne) hsq.ne') hc.ne'
  have hi : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z :=
    (Complex.imCLM.contMDiff.comp hφ.contMDiff).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) P.height z :=
    P.isCompactSide.contMDiff.mdifferentiableAt (by simp)
  have hΦ := hd.hasFDerivAt.hasMFDerivAt.comp z hi.hasMFDerivAt
  have hcut := ((hΦ.mul hH.hasMFDerivAt).sub (hasMFDerivAt_const ε z)).congr_of_eventuallyEq heq
  intro w
  obtain ⟨v', hv'⟩ := hs ((show ℝ × ℝ from w).2,
    ((show ℝ × ℝ from w).1 - Φ v * (show ℝ × ℝ from w).2) / a)
  have h1 := (mfderiv_pair_apply hH hi v').symm.trans hv'
  refine ⟨v', (mfderiv_pair_apply hcut.mdifferentiableAt hH v').trans ?_⟩
  rw [hcut.mfderiv]
  have eH : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v') = (show ℝ × ℝ from w).2 :=
    congrArg Prod.fst h1
  have eI : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z v') =
      ((show ℝ × ℝ from w).1 - Φ v * (show ℝ × ℝ from w).2) / a := congrArg Prod.snd h1
  refine Prod.ext ?_ eH
  show (Φ v * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v') +
    P.height z * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) z v') *
      (2 * v / Real.sqrt (1 - v ^ 2)))) - 0 = _
  rw [eH, eI, hh, sub_zero]
  field_simp
  simp only [a]
  field_simp
  ring

/-- The cut is regular. -/
theorem regular_cutHeight {z : N} (hz : P.cutHeight φ ε z = 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) z ≠ 0 :=
  (hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩).1.regular z hz

/-- The part of the edge of the cut above the small height is a transversal level part. -/
theorem isLevelPart_above (hφ : P.IsSheet φ) :
    IsLevelPart {z | P.cutHeight φ ε z = 0 ∧ c ≤ P.height z} univ (fun z => P.height z - c)
      (P.cutHeight φ ε) := by
  have hc := hB.height_pos
  have hcut := (hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩).1.contMDiff
  refine ⟨⟨P.isCompactSide.contMDiff.sub contMDiff_const, fun z hz => ?_, ?_⟩, hcut, isOpen_univ,
    ?_, ?_, fun z hz => hB.regular_cutHeight hz.1, fun z hz h0 => ?_⟩
  · have hz' : P.height z = c := sub_eq_zero.1 hz
    rw [(hasMFDerivAt_height_sub (P := P) c z).mfderiv]
    exact hB.regular_height z (hz' ▸ hc.le) hz'.le
  · exact P.isCompact_side.of_isClosed_subset
      (isClosed_le continuous_const (P.continuous_height.sub continuous_const))
      fun z hz => show 0 ≤ P.height z by linarith [show 0 ≤ P.height z - c from hz]
  · ext z
    simp [and_comm]
  · exact P.isCompact_side.of_isClosed_subset
      ((isClosed_eq hcut.continuous continuous_const).inter
        (isClosed_le continuous_const P.continuous_height)) fun z hz => hc.le.trans hz.2
  · have hz' : P.height z = c := sub_eq_zero.1 h0
    intro w
    obtain ⟨v, hv⟩ := hB.surjective_cutHeight_height hφ hz.1 hz' w
    have hH := (P.isCompactSide.contMDiff z).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hd := hasMFDerivAt_height_sub (P := P) c z
    refine ⟨v, (mfderiv_pair_apply (hcut.mdifferentiableAt (by simp)) hd.mdifferentiableAt v).trans
      (Eq.trans ?_ ((mfderiv_pair_apply (hcut.mdifferentiableAt (by simp)) hH v).symm.trans hv))⟩
    exact Prod.ext rfl (DFunLike.congr_fun hd.mfderiv v)

/-- The part of the edge of the cut below the small height is a transversal level part. -/
theorem isLevelPart_below (hφ : P.IsSheet φ) :
    IsLevelPart {z | P.cutHeight φ ε z = 0 ∧ P.height z ≤ c} univ
      (fun z => (c - P.height z) * (P.height z - ε / 8)) (P.cutHeight φ ε) := by
  have hc := hB.height_pos
  have hε := hB.width_pos
  have hcut := (hB.admissible.2 ε ⟨hε, le_rfl⟩).1.contMDiff
  have hH := P.isCompactSide.contMDiff
  have hlt : ε / 8 < c := by
    have := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) C.width_pos.le C.width_lt_one.le) hc.le
    linarith [hB.width_height]
  have hsign : ∀ r : ℝ, 0 ≤ (c - r) * (r - ε / 8) ↔ ε / 8 ≤ r ∧ r ≤ c := fun r =>
    ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h =>
      mul_nonneg (sub_nonneg.2 h.2) (sub_nonneg.2 h.1)⟩
  have hd : ∀ z, HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (c - P.height y) * (P.height y - ε / 8)) z
      ((c + ε / 8 - 2 * P.height z) •
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) := fun z => by
    have h := ((hH z).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h1 : HasDerivAt (fun r : ℝ => (c - r) * (r - ε / 8)) (c + ε / 8 - 2 * P.height z)
        (P.height z) := by
      refine (((hasDerivAt_id' (P.height z)).const_sub c).mul
        ((hasDerivAt_id' (P.height z)).sub_const (ε / 8))).congr_deriv ?_
      ring
    refine (h1.hasFDerivAt.hasMFDerivAt.comp z h).congr_mfderiv
        (ContinuousLinearMap.ext fun v => ?_)
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v) * _ = _ * _
    exact mul_comm _ _
  refine ⟨⟨(contMDiff_const.sub hH).mul (hH.sub contMDiff_const), fun z hz h0 => ?_, ?_⟩, hcut,
    isOpen_univ, ?_, ?_, fun z hz => hB.regular_cutHeight hz.1, fun z hz h0 => ?_⟩
  · have hcases : P.height z = c ∨ P.height z = ε / 8 := by
      rcases mul_eq_zero.1 hz with h | h
      exacts [Or.inl (by linarith), Or.inr (by linarith)]
    have hreg := hB.regular_height z (by rcases hcases with h | h <;> linarith)
      (by rcases hcases with h | h <;> linarith)
    rw [(hd z).mfderiv] at h0
    refine hreg ((smul_eq_zero.1 h0).resolve_left ?_)
    rcases hcases with h | h <;> rw [h] <;> intro h' <;> linarith
  · refine P.isCompact_side.of_isClosed_subset (isClosed_le continuous_const
      ((continuous_const.sub P.continuous_height).mul
        (P.continuous_height.sub continuous_const))) fun z hz => ?_
    exact show 0 ≤ P.height z by linarith [((hsign _).1 hz).1]
  · ext z
    refine ⟨fun hz => ⟨mem_univ _, (hsign _).2 ⟨?_, hz.2⟩, hz.1⟩,
      fun hz => ⟨hz.2.2, ((hsign _).1 hz.2.1).2⟩⟩
    linarith [hB.width_div_le_height hφ hz.1]
  · refine P.isCompact_side.of_isClosed_subset
      ((isClosed_eq hcut.continuous continuous_const).inter
        (isClosed_le P.continuous_height continuous_const)) fun z hz => ?_
    exact show 0 ≤ P.height z by linarith [hB.width_div_le_height hφ hz.1]
  · have hz' : P.height z = c := by
      rcases mul_eq_zero.1 h0 with h | h
      · linarith
      · linarith [hB.width_div_le_height hφ hz.1]
    intro w
    obtain ⟨v, hv⟩ := hB.surjective_cutHeight_height hφ hz.1 hz'
      ((show ℝ × ℝ from w).1, (show ℝ × ℝ from w).2 / (c + ε / 8 - 2 * P.height z))
    have hpair := (mfderiv_pair_apply (hcut.mdifferentiableAt (by simp))
      (hH.mdifferentiableAt (by simp)) v).symm.trans hv
    refine ⟨v, (mfderiv_pair_apply (hcut.mdifferentiableAt (by simp))
      (hd z).mdifferentiableAt v).trans (Prod.ext (congrArg Prod.fst hpair :) ?_)⟩
    rw [(hd z).mfderiv]
    show _ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v) = _
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height z v) = _ from congrArg Prod.snd hpair]
    exact mul_div_cancel₀ _ (by rw [hz']; linarith)

/-- A closed relatively open part of the edge of the cut is split at the small height. -/
theorem isLevelSplit [T2Space N] (hφ : P.IsSheet φ) {T U : Set N} (hT : IsClosed T)
    (hU : IsOpen U) (hTU : T = {z | P.cutHeight φ ε z = 0} ∩ U) :
    IsLevelSplit T (T ∩ {z | P.height z ≤ c}) (T ∩ {z | c ≤ P.height z}) U (P.cutHeight φ ε)
      (fun z => P.height z - c) := by
  have hcut := hB.admissible.2 ε ⟨hB.width_pos, le_rfl⟩
  refine ⟨hU, hcut.1.contMDiff, P.isCompactSide.contMDiff.sub contMDiff_const,
    hcut.1.isCompact_zeros.of_isClosed_subset hT (hTU ▸ inter_subset_left),
    hT.inter (isClosed_le P.continuous_height continuous_const),
    hT.inter (isClosed_le continuous_const P.continuous_height), ?_, fun z hz => (hTU ▸ hz.1.1 :).2,
    fun z hz => by rw [hTU]; exact ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩,
    fun z _ hz => ⟨fun h => sub_nonpos.2 h.2, fun h => ⟨hz, sub_nonpos.1 h⟩⟩,
    fun z _ hz => ⟨fun h => sub_nonneg.2 h.2, fun h => ⟨hz, sub_nonneg.1 h⟩⟩, fun z hz => ?_⟩
  · rw [← inter_union_distrib_left, inter_eq_left]
    exact fun z _ => le_total (P.height z) c
  · have hz0 : P.cutHeight φ ε z = 0 := (hTU ▸ hz.1.1 :).1
    have hz' : P.height z = c := le_antisymm hz.1.2 hz.2.2
    exact surjective_mfderiv_swap_pair
      ((P.isCompactSide.contMDiff.sub contMDiff_const).mdifferentiableAt (by simp))
      (hcut.1.contMDiff.mdifferentiableAt (by simp))
      ((hB.isLevelPart_above hφ).transverse z ⟨hz0, hz'.ge⟩ (sub_eq_zero.2 hz'))

end IsFine

end Canon.Sutured.CutCollar.Bounds

end
