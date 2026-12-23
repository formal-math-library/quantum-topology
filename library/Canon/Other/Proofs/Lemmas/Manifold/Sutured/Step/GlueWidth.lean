import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.SheetTurn

/-!
# The gap of the slopes and a function glued to it

Over the open side and off the sheet the turn of the sheet map and the cut angle pass a full turn
by the gap of two arctangents, whose sign is that of the suture function of the rounded cuts. If a
function has the same sign on the edge of an admissible cut and is transversal there, then just
under that edge every convex combination of the gap and its arctangent rises, at its zeros, along
a vector that keeps the level.

## Main definitions

* `Canon.Sutured.Piece.offSheet`
* `Canon.Sutured.Piece.slopeGap`

## Main results

* `Canon.Sutured.Piece.exists_mfderiv_slopeGap`
* `Canon.Sutured.Piece.IsAdmissibleWidth.exists_glue_width`
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {φ : N → ℂ} {x : N}

/-- The open side, off the points where the sheet map has real part one. -/
def offSheet (P : Piece N) (φ : N → ℂ) : Set N :=
  {x | 0 < P.height x ∧ (φ x).re ≠ 1}

/-- The gap of the arctangents of the slopes of the cut angle and of the sheet. -/
def slopeGap (P : Piece N) (φ : N → ℂ) (x : N) : ℝ :=
  arctan (2 * P.sign x / P.height x) - arctan (sheetSlope (φ x))

theorem isOpen_offSheet (hφ : Continuous φ) : IsOpen (P.offSheet φ) :=
  (isOpen_lt continuous_const P.continuous_height).inter
    (isOpen_ne_fun (Complex.continuous_re.comp hφ) continuous_const)

theorem ne_one_of_mem_offSheet (hx : x ∈ P.offSheet φ) : φ x ≠ 1 :=
  fun h => hx.2 (by rw [h, Complex.one_re])

theorem IsSheet.mem_offSheet (hφ : P.IsSheet φ) (hx : 0 < P.height x) (h1 : φ x ≠ 1) :
    x ∈ P.offSheet φ :=
  ⟨hx, (re_lt_one (hφ.norm_eq_one x hx.le) h1).ne⟩

/-- A point of positive weight `|φ - 1|² height` lies off the sheet in the open side. -/
theorem IsSheet.mem_offSheet_of_cutHeight (hφ : P.IsSheet φ)
    (hx : 0 < P.cutHeight φ 0 x) : x ∈ P.offSheet φ := by
  have hp : 0 < cutGauge φ x * P.height x := by simpa [cutHeight] using hx
  refine hφ.mem_offSheet (pos_of_mul_pos_right hp (Complex.normSq_nonneg _)) fun h => ?_
  simp [cutGauge, h] at hp

theorem contMDiffOn_sheetSlope (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => sheetSlope (φ y)) (P.offSheet φ) := fun x hx =>
  ((contDiffAt_sheetSlope hx.2).contMDiffAt.comp x (hφ x)).contMDiffWithinAt

theorem contMDiffOn_slopeGap (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (P.slopeGap φ) (P.offSheet φ) := fun x hx =>
  (((contDiff_arctan.contMDiff.contMDiffAt.comp x
    ((contMDiff_const.mul P.contMDiff_sign x).div₀ (P.isCompactSide.contMDiff x) hx.1.ne'))
    ).sub (contDiff_arctan.contMDiff.contMDiffAt.comp x
      ((contMDiffOn_sheetSlope hφ).contMDiffAt
        ((isOpen_offSheet hφ.continuous).mem_nhds hx)))).contMDiffWithinAt

theorem abs_slopeGap_lt (x : N) : |P.slopeGap φ x| < π := by
  rw [slopeGap, abs_lt]
  constructor <;>
    linarith [neg_pi_div_two_lt_arctan (2 * P.sign x / P.height x),
      arctan_lt_pi_div_two (2 * P.sign x / P.height x),
      neg_pi_div_two_lt_arctan (sheetSlope (φ x)), arctan_lt_pi_div_two (sheetSlope (φ x))]

/-- The suture function of the rounded cuts in terms of the slopes. -/
theorem IsSheet.cutSign_eq (hφ : P.IsSheet φ) (hx : x ∈ P.offSheet φ) :
    P.cutSign φ x = (1 - (φ x).re) * P.height x *
      (2 * P.sign x / P.height x - sheetSlope (φ x)) :=
  normSq_mul_sub_mul_eq (hφ.norm_eq_one x hx.1.le) (ne_one_of_mem_offSheet hx) _ hx.1.ne'

theorem IsSheet.slopeGap_pos_iff (hφ : P.IsSheet φ) (hx : x ∈ P.offSheet φ) :
    0 < P.slopeGap φ x ↔ 0 < P.cutSign φ x := by
  have hr : 0 < (1 - (φ x).re) * P.height x :=
    mul_pos (sub_pos.2 (re_lt_one (hφ.norm_eq_one x hx.1.le) (ne_one_of_mem_offSheet hx))) hx.1
  rw [slopeGap, sub_pos, arctan_strictMono.lt_iff_lt, hφ.cutSign_eq hx,
    mul_pos_iff_of_pos_left hr, sub_pos]

theorem IsSheet.slopeGap_eq_zero_iff (hφ : P.IsSheet φ) (hx : x ∈ P.offSheet φ) :
    P.slopeGap φ x = 0 ↔ P.cutSign φ x = 0 := by
  have hr : 0 < (1 - (φ x).re) * P.height x :=
    mul_pos (sub_pos.2 (re_lt_one (hφ.norm_eq_one x hx.1.le) (ne_one_of_mem_offSheet hx))) hx.1
  rw [slopeGap, sub_eq_zero, arctan_strictMono.injective.eq_iff, hφ.cutSign_eq hx,
    mul_eq_zero, sub_eq_zero]
  simp [hr.ne']

variable [IsManifold (𝓡 3) ∞ N]

/-- At a zero the differential of the gap is a positive multiple of that of the suture function of
the cuts. -/
theorem exists_mfderiv_slopeGap (hφ : P.IsSheet φ) (hx : x ∈ P.offSheet φ)
    (h0 : P.cutSign φ x = 0) :
    ∃ ρ > (0 : ℝ), ∀ v : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) =
        ρ * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x v) := by
  set X := 2 * P.sign x / P.height x with hX
  set r := (1 - (φ x).re) * P.height x
  have hr : 0 < r :=
    mul_pos (sub_pos.2 (re_lt_one (hφ.norm_eq_one x hx.1.le) (ne_one_of_mem_offSheet hx))) hx.1
  have hXY : X = sheetSlope (φ x) := by
    have := hφ.cutSign_eq hx
    rw [h0, eq_comm, mul_eq_zero, sub_eq_zero] at this
    exact this.resolve_left hr.ne'
  refine ⟨1 / (r * (1 + X ^ 2)), by positivity, fun v => ?_⟩
  obtain ⟨c, hc0, hcc, hc⟩ := exists_curve_hasDerivAt x v
  have hO := (isOpen_offSheet (P := P) hφ.contMDiff.continuous).mem_nhds hx
  have hsl : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => sheetSlope (φ y)) x :=
    ((contMDiffOn_sheetSlope hφ.contMDiff).contMDiffAt hO).mdifferentiableAt (by simp)
  have hrd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (1 - (φ y).re) * P.height y) x :=
    (((contMDiff_const.sub (Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff)).mul
      P.isCompactSide.contMDiff) x).mdifferentiableAt (by simp)
  have hs := hc _ ((P.contMDiff_sign x).mdifferentiableAt (by simp))
  have hh := hc _ ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
  have hy := hc _ hsl
  have hr' := hc _ hrd
  have hD := hc _ (((contMDiffOn_slopeGap hφ.contMDiff).contMDiffAt hO).mdifferentiableAt
    (by simp) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x)
  have hC := hc _ ((contMDiff_cutSign (P := P) hφ.contMDiff x).mdifferentiableAt (by simp))
  have hXd := (hs.const_mul 2).div hh (by simp [hc0, hx.1.ne'])
  have hgap : HasDerivAt (P.slopeGap φ ∘ c) _ 0 := hXd.arctan.sub hy.arctan
  have hcut : P.cutSign φ ∘ c =ᶠ[𝓝 0] fun t => (1 - (φ (c t)).re) * P.height (c t) *
      (2 * P.sign (c t) / P.height (c t) - sheetSlope (φ (c t))) :=
    (hcc.eventually (show ∀ᶠ y in 𝓝 (c 0), y ∈ P.offSheet φ by rw [hc0]; exact hO)).mono
      fun t ht => hφ.cutSign_eq ht
  have hC' : HasDerivAt (P.cutSign φ ∘ c) _ 0 :=
    (hr'.mul (hXd.sub hy)).congr_of_eventuallyEq hcut
  rw [hD.unique hgap, hC.unique hC']
  simp only [comp_apply, Pi.sub_apply, Pi.div_apply, hc0]
  rw [← hXY, ← hX, sub_self]
  have key : ∀ a b d : ℝ, 1 / (1 + X ^ 2) * a - 1 / (1 + X ^ 2) * b =
      1 / (r * (1 + X ^ 2)) * (d * 0 + r * (a - b)) := fun a b d => by
    field_simp
    ring
  exact key _ _ _

/-- Just under the edge of an admissible cut, a convex combination of the gap and the arctangent
of a function with its sign there rises at its zeros along a vector keeping the level. -/
theorem IsAdmissibleWidth.exists_glue_width [T2Space N] {ε : ℝ}
    (hε : P.IsAdmissibleWidth φ ε) (hφ : P.IsSheet φ) {g : N → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hzero : ∀ x, P.cutHeight φ ε x = 0 → (g x = 0 ↔ P.cutSign φ x = 0))
    (hpos : ∀ x, P.cutHeight φ ε x = 0 → (0 < g x ↔ 0 < P.cutSign φ x))
    (hreg : ∀ x, P.cutHeight φ ε x = 0 → g x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, g y)) x)) :
    ∃ η ∈ Ioo 0 ε, ∀ x ∈ P.side, P.cutHeight φ 0 x ∈ Icc (ε - η) ε → ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) * P.slopeGap φ x + s * arctan (g x) = 0 →
      ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v = (0 : ℝ) ∧
        0 < (1 - s) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
          s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v) := by
  have hf := contMDiff_cutHeight (P := P) hφ.contMDiff ε
  have hC := contMDiff_cutSign (P := P) hφ.contMDiff
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => arctan (g y) := contDiff_arctan.contMDiff.comp hg
  have hO := isOpen_offSheet (P := P) hφ.contMDiff.continuous
  set T : Set N := {x | ∀ s ∈ Icc (0 : ℝ) 1,
    (1 - s) * P.slopeGap φ x + s * arctan (g x) = 0 →
      ∃ v : TangentSpace (𝓡 3) x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) x v = (0 : ℝ) ∧
        0 < (1 - s) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) x v) +
          s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v)}
  have hedge : ∀ x, P.cutHeight φ ε x = 0 → T ∈ 𝓝 x := fun x hx => by
    have hxF : P.cutHeight φ 0 x = ε := by
      simp only [cutHeight, sub_zero] at hx ⊢
      linarith
    have hxO := hφ.mem_offSheet_of_cutHeight (hxF.symm ▸ hε.1)
    have hmix : ∀ {p q s : ℝ}, s ∈ Icc (0 : ℝ) 1 → 0 < p → 0 < q → 0 < (1 - s) * p + s * q :=
      fun {p q s} hs hp hq => by
        rcases hs.1.eq_or_lt with rfl | hs0
        · simpa using hp
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs.2) hp.le) (mul_pos hs0 hq)
    have hDc := (contMDiffOn_slopeGap hφ.contMDiff).continuousOn.continuousAt (hO.mem_nhds hxO)
    rcases lt_trichotomy (P.cutSign φ x) 0 with hneg | h0 | hpos'
    · have h1 : P.slopeGap φ x < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h => ?_) fun h => ?_
        · exact hneg.not_gt ((hφ.slopeGap_pos_iff hxO).1 h)
        · exact hneg.ne ((hφ.slopeGap_eq_zero_iff hxO).1 h)
      have h2 : g x < 0 := lt_of_le_of_ne (not_lt.1 fun h => hneg.not_gt ((hpos x hx).1 h))
        fun h => hneg.ne ((hzero x hx).1 h)
      filter_upwards [hDc.eventually (gt_mem_nhds h1),
        hG.continuous.continuousAt.eventually (gt_mem_nhds (arctan_lt_zero.2 h2))]
        with y h3 h4 s hs h
      have := hmix hs (neg_pos.2 h3) (neg_pos.2 h4)
      linarith
    · -- at a common zero
      have hgx : g x = 0 := (hzero x hx).2 h0
      obtain ⟨hh, hsut⟩ := hε.2 ε ⟨hε.1, le_rfl⟩
      obtain ⟨Y, K, V, hY, hK, hYK, hV, hxV, -, hYV⟩ := exists_field_mfderiv_eq isOpen_univ
        (hf.prodMk_space hC).contMDiffOn (isCompact_singleton (x := x)) (subset_univ _)
        (fun y hy => hy ▸ hsut x hx h0) ((0 : ℝ), (1 : ℝ))
      obtain ⟨Y', K', V', hY', hK', hYK', hV', hxV', -, hYV'⟩ := exists_field_mfderiv_eq
        isOpen_univ (hf.prodMk_space hg).contMDiffOn (isCompact_singleton (x := x)) (subset_univ _)
        (fun y hy => hy ▸ hreg x hx hgx) ((0 : ℝ), (1 : ℝ))
      have hsp : ∀ {a : N → ℝ} {X : (y : N) → TangentSpace (𝓡 3) y},
          ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a → ∀ y, mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
            (fun z => (P.cutHeight φ ε z, a z)) y (X y) = ((0 : ℝ), (1 : ℝ)) →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutHeight φ ε) y (X y) = (0 : ℝ) ∧
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) a y (X y) = (1 : ℝ) := fun {a X} ha y h => by
        have := (mfderiv_pair_apply ((hf y).mdifferentiableAt (by simp))
          ((ha y).mdifferentiableAt (by simp)) (X y)).symm.trans h
        exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
      have hx' := hxV (mem_singleton x)
      have hx'' := hxV' (mem_singleton x)
      have hdg : 0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x (Y x)) :=
        mfderiv_nonneg_of_signs hf hC hg hY hK hYK hV hx' hYV
          (fun y hy h => ((hpos y (hy.trans hx)).2 h).le) h0 hgx
      have hdC : 0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x (Y' x)) :=
        mfderiv_nonneg_of_signs hf hg hC hY' hK' hYK' hV' hx'' hYV'
          (fun y hy h => ((hpos y (hy.trans hx)).1 h).le) hgx h0
      obtain ⟨ρ, hρ, hρD⟩ := exists_mfderiv_slopeGap hφ hxO h0
      -- the arctangent has the differential of the function at its zero
      have hGg : ∀ v, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => arctan (g y)) x v) =
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v) := fun v => by
        obtain ⟨c, hc0, -, hc⟩ := exists_curve_hasDerivAt x v
        have h1 := (hc g ((hg x).mdifferentiableAt (by simp))).arctan
        simp only [comp_apply, hc0, hgx] at h1
        exact ((hc _ ((hG x).mdifferentiableAt (by simp))).unique h1).trans
          ((by norm_num : ∀ a : ℝ, 1 / (1 + 0 ^ 2) * a = a) _)
      set A : N → ℝ := fun y =>
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) y (Y y)) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.slopeGap φ) y (Y' y)) with hA
      set B : N → ℝ := fun y =>
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => arctan (g z)) y (Y y)) +
          (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => arctan (g z)) y (Y' y)) with hB
      have hAx : 0 < A x := by
        simp only [hA, hρD, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (P.cutSign φ) x (Y x)) = 1 from
          (hsp hC x (hYV x hx')).2, mul_one]
        exact add_pos_of_pos_of_nonneg hρ (mul_nonneg hρ.le hdC)
      have hBx : 0 < B x := by
        simp only [hB, hGg, show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x (Y' x)) = 1 from
          (hsp hg x (hYV' x hx'')).2]
        exact add_pos_of_nonneg_of_pos hdg one_pos
      have hAc : ContinuousAt A x :=
        ((continuousOn_mfderiv_apply hO (contMDiffOn_slopeGap hφ.contMDiff)
          hY.contMDiffOn).continuousAt (hO.mem_nhds hxO)).add
        ((continuousOn_mfderiv_apply hO (contMDiffOn_slopeGap hφ.contMDiff)
          hY'.contMDiffOn).continuousAt (hO.mem_nhds hxO))
      have hBc : ContinuousAt B x :=
        ((continuousOn_mfderiv_apply isOpen_univ hG.contMDiffOn
          hY.contMDiffOn).continuousAt univ_mem).add
        ((continuousOn_mfderiv_apply isOpen_univ hG.contMDiffOn
          hY'.contMDiffOn).continuousAt univ_mem)
      filter_upwards [hAc.eventually (lt_mem_nhds hAx), hBc.eventually (lt_mem_nhds hBx),
        hV.mem_nhds hx', hV'.mem_nhds hx''] with y hAy hBy hyV hyV' s hs _
      refine ⟨Y y + Y' y, ?_, ?_⟩
      · rw [map_add, (hsp hC y (hYV y hyV)).1, (hsp hg y (hYV' y hyV')).1]
        exact add_zero _
      · rw [map_add, map_add]
        exact hmix hs hAy hBy
    · filter_upwards [hDc.eventually (lt_mem_nhds ((hφ.slopeGap_pos_iff hxO).2 hpos')),
        hG.continuous.continuousAt.eventually
          (lt_mem_nhds (arctan_pos.2 ((hpos x hx).2 hpos')))] with y h3 h4 s hs h
      exact absurd h (hmix hs h3 h4).ne'
  obtain ⟨η, hη, hηε, hlow⟩ : ∃ η > (0 : ℝ), η < ε ∧
      ∀ x ∈ P.side, P.cutHeight φ 0 x ∈ Icc (ε - η) ε → x ∈ interior T := by
    have hF := continuous_cutHeight (P := P) hφ.contMDiff.continuous 0
    set L := (P.side ∩ {x | P.cutHeight φ 0 x ≤ ε}) \ interior T
    rcases L.eq_empty_or_nonempty with he | hne
    · exact ⟨ε / 2, half_pos hε.1, half_lt_self hε.1,
        fun x hx hxI => by_contra fun h => (he.le ⟨⟨hx, hxI.2⟩, h⟩ : x ∈ (∅ : Set N))⟩
    obtain ⟨z, hz, hmax⟩ := ((P.isCompact_side.inter_right
      (isClosed_le hF continuous_const)).diff isOpen_interior).exists_isMaxOn hne hF.continuousOn
    have hzε : P.cutHeight φ 0 z < ε := lt_of_le_of_ne hz.1.2 fun h =>
      hz.2 (mem_interior_iff_mem_nhds.2 (hedge z (by
        simp only [cutHeight, sub_zero] at h ⊢
        linarith)))
    refine ⟨min (ε / 2) ((ε - P.cutHeight φ 0 z) / 2), lt_min (half_pos hε.1) (by linarith),
      (min_le_left _ _).trans_lt (half_lt_self hε.1), fun x hx hxI => by_contra fun h => ?_⟩
    have : P.cutHeight φ 0 x ≤ P.cutHeight φ 0 z := hmax ⟨⟨hx, hxI.2⟩, h⟩
    linarith [hxI.1, min_le_right (ε / 2) ((ε - P.cutHeight φ 0 z) / 2)]
  exact ⟨η, ⟨hη, hηε⟩, fun x hx hxI => interior_subset (hlow x hx hxI)⟩

end Canon.Sutured.Piece

end
