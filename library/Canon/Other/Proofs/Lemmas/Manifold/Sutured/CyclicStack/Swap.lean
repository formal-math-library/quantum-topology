import Mathlib.Analysis.Convex.Contractible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Competitor
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Sheet
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerBridge
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerCover

/-!
# The swap in a taut slab

Let a sheet be crossed by a turn of it, no piece of either of positive Euler characteristic. The
competitors `θ + i` of the slab are surfaces without spheres separating its edges; each has at
most the Euler characteristic of the sheet, and all together they have that of the turned sheet
and of the sheet taken as many times as there are competitors, less one. So the turned sheet has
at most the Euler characteristic of the sheet.

## Main results

* `Canon.Sutured.IsCrossingTurn.eulerNonpos_part`
* `Canon.Sutured.IsCrossingTurn.exists_hasEulerChar_le`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

theorem surjective_pair_swap {f g : N → ℝ} {x : N} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x)
    (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, f y)) x) := fun w => by
  obtain ⟨v, hv⟩ := h (((show ℝ × ℝ from w).2, (show ℝ × ℝ from w).1) : ℝ × ℝ)
  have h1 := (mfderiv_pair_apply hf hg v).symm.trans hv
  exact ⟨v, (mfderiv_pair_apply hg hf v).trans
    (Prod.ext (congrArg Prod.snd h1 :) (congrArg Prod.fst h1 :))⟩

/-- A pair near a point opposite to a transversal one is transversal. -/
theorem surjective_pair_of_eventuallyEq_neg {f g f' g' : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (ef : f' =ᶠ[𝓝 x] -f) (eg : g' =ᶠ[𝓝 x] -g)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f' y, g' y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) := fun w => by
  have hf' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f' x _ := hf.hasMFDerivAt.neg.congr_of_eventuallyEq ef
  have hg' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) g' x _ := hg.hasMFDerivAt.neg.congr_of_eventuallyEq eg
  obtain ⟨v, hv⟩ := h ((-(show ℝ × ℝ from w).1, -(show ℝ × ℝ from w).2) : ℝ × ℝ)
  have h1 := (mfderiv_pair_apply hf'.mdifferentiableAt hg'.mdifferentiableAt v).symm.trans hv
  rw [hf'.mfderiv, hg'.mfderiv] at h1
  exact ⟨v, (mfderiv_pair_apply hf hg v).trans (Prod.ext (neg_inj.1 (congrArg Prod.fst h1 :) :)
    (neg_inj.1 (congrArg Prod.snd h1 :) :))⟩

namespace IsCrossingTurn

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] {φ : N → ℂ} {u : N → ℝ}
  (h : IsCrossingTurn φ u)
include h

/-- The part of the sheet where the turn is at least a given integer has no part of positive
Euler characteristic. -/
theorem eulerNonpos_part (hp : PiecesNonpos φ u) (i : ℤ) :
    EulerNonpos ({x | φ x = 1} ∩ {x | 0 ≤ u x + i}) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet.contMDiff
  have hn := h.isCircleSheet.norm_eq_one
  have hu := h.contMDiff.continuous
  have hR : IsClosed {x | φ x = 1} := isClosed_eq hφ.continuous continuous_const
  set s : N → ℝ := fun x => sin (π * (u x + i))
  have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s :=
    Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul (h.contMDiff.add contMDiff_const))
  set σ : ℝ := (-1) ^ i
  have hσ : σ = 1 ∨ σ = -1 := by
    rcases Int.even_or_odd i with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  have hse : ∀ x, s x = σ * sin (π * u x) := fun x => by
    show sin (π * (u x + i)) = _
    rw [mul_add, mul_comm π (i : ℝ), sin_add_int_mul_pi]
  have hhalf : ∀ x, (u x + i = 1 / 2 → s x = 1) ∧ (u x + i = -(1 / 2) → s x = -1) := fun x =>
    ⟨fun e => by rw [show s x = sin (π * (u x + i)) from rfl, e, mul_one_div, sin_pi_div_two],
      fun e => by
        rw [show s x = sin (π * (u x + i)) from rfl, e, mul_neg, mul_one_div, sin_neg,
          sin_pi_div_two]⟩
  set A := {x | φ x = 1} ∩ {x | s x ≤ 0 ∧ 1 / 2 ≤ u x + i}
  set B := {x | φ x = 1} ∩ {x | 0 ≤ s x ∧ -(1 / 2) ≤ u x + i}
  have hv : Continuous fun x => u x + i := hu.add continuous_const
  have hA : EulerNonpos A := (hp (-σ) (hσ.symm.imp (fun e => by rw [e, neg_neg]) fun e => by
    rw [e])).of_relOpen (isOpen_lt continuous_const hv) <| by
      ext x
      simp only [A, mem_inter_iff, mem_ofPred_eq, hse]
      refine ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨hx, by linarith⟩, lt_of_le_of_ne h2 fun e => ?_⟩,
        fun ⟨⟨hx, h1⟩, h2⟩ => ⟨hx, by linarith, h2.le⟩⟩
      rw [← hse, (hhalf x).1 e.symm] at h1
      linarith
  have hB : EulerNonpos B := (hp σ hσ).of_relOpen (isOpen_lt continuous_const hv) <| by
      ext x
      simp only [B, mem_inter_iff, mem_ofPred_eq, hse]
      refine ⟨fun ⟨hx, h1, h2⟩ => ⟨⟨hx, h1⟩, lt_of_le_of_ne h2 fun e => ?_⟩,
        fun ⟨⟨hx, h1⟩, h2⟩ => ⟨hx, h1, h2.le⟩⟩
      rw [← hse, (hhalf x).2 e.symm] at h1
      linarith
  have hneg : ∀ x, -(1 / 2) ≤ u x + i → u x + i < 0 → s x < 0 := fun x h1 h2 =>
    sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos h2) (by nlinarith [pi_pos])
  refine EulerNonpos.of_isLevelSplit (A := A) (B := B)
    (O := {x | 0 < (φ x).re} ∩ {x | 1 / 2 < u x + i}) (G := fun x => (φ x).im) (s := s)
    ⟨(isOpen_lt continuous_const (Complex.continuous_re.comp hφ.continuous)).inter
      (isOpen_lt continuous_const hv), Complex.imCLM.contMDiff.comp hφ, hs,
      (hR.inter (isClosed_le continuous_const hv)).isCompact,
      hR.inter ((isClosed_le hs.continuous continuous_const).inter
        (isClosed_le continuous_const hv)),
      hR.inter ((isClosed_le continuous_const hs.continuous).inter
        (isClosed_le continuous_const hv)), ?_, ?_, fun x hx => ?_, fun x hx hT => ?_,
      fun x hx hT => ?_, fun x hx => ?_⟩ hA hB
  · ext x
    refine ⟨?_, fun ⟨hx, (h0 : 0 ≤ u x + i)⟩ => ?_⟩
    · rintro (⟨hx, -, h2⟩ | ⟨hx, h1, h2⟩)
      · exact ⟨hx, show 0 ≤ u x + i by linarith⟩
      · exact ⟨hx, not_lt.1 fun h3 : u x + i < 0 => by linarith [hneg x h2 h3]⟩
    · rcases le_or_gt 0 (s x) with h1 | h1
      · exact Or.inr ⟨hx, h1, by linarith⟩
      · refine Or.inl ⟨hx, h1.le, not_lt.1 fun h2 : u x + i < 1 / 2 => ?_⟩
        linarith [sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le h0)
          (show π * (u x + i) ≤ π by nlinarith [pi_pos])]
  · rintro x ⟨⟨hx, h1, h2⟩, -, h3, -⟩
    refine ⟨show 0 < (φ x).re by simp [show φ x = 1 from hx], lt_of_le_of_ne h2 fun e => ?_⟩
    linarith [(hhalf x).1 e.symm]
  · refine ⟨fun hT => by simp [show φ x = 1 from hT.1], fun h0 => ⟨?_, ?_⟩⟩
    · exact eq_one_of_im_eq_zero (hn x) hx.1 h0
    · exact show 0 ≤ u x + i by linarith [show 1 / 2 < u x + i from hx.2]
  · exact ⟨fun hA => hA.2.1, fun hle => ⟨hT.1, hle, (show 1 / 2 < u x + i from hx.2).le⟩⟩
  · exact ⟨fun hB => hB.2.1, fun hle => ⟨hT.1, hle,
      by linarith [show 1 / 2 < u x + i from hx.2]⟩⟩
  · have hs0 : s x = 0 := le_antisymm hx.1.2.1 hx.2.2.1
    obtain ⟨n, hn'⟩ := sin_eq_zero_iff.1 hs0
    have hc : cos (π * (u x + i)) ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq (π * (u x + i))
      rw [show sin (π * (u x + i)) = 0 from hs0, hc] at this
      norm_num at this
    have him := ((Complex.imCLM.contMDiff.comp hφ) x).mdifferentiableAt hd0
    have hd : HasDerivAt (fun t : ℝ => sin (π * (t + i))) (π * cos (π * (u x + i))) (u x) :=
      ((((hasDerivAt_id (u x)).add_const (i : ℝ)).const_mul π).sin).congr_deriv (by simp; ring)
    exact surjective_pair_swap him ((hs x).mdifferentiableAt hd0)
      (surjective_mfderiv_pair_comp him ((h.contMDiff x).mdifferentiableAt hd0)
        (h.crosses.surjective_angle hφ h.contMDiff hx.1.1 (n := n - i)
          (mul_left_cancel₀ pi_pos.ne' (by push_cast; linear_combination -hn')))
        hd (mul_ne_zero pi_pos.ne' hc))

/-- An integer level of the turn splits the sheet. -/
theorem hasEulerChar_add_part {i : ℤ} {p q a : ℤ}
    (hp : HasEulerChar ↥({x | φ x = 1} ∩ {x | 0 ≤ u x + i}) p)
    (hq : HasEulerChar ↥({x | φ x = 1} ∩ {x | u x + i ≤ 0}) q)
    (ha : HasEulerChar ↥{x | φ x = 1} a) : q + p = a := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet.contMDiff
  have hR : IsClosed {x | φ x = 1} := isClosed_eq hφ.continuous continuous_const
  have hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => u x + i := h.contMDiff.add contMDiff_const
  refine HasEulerChar.unique (IsLevelSplit.hasEulerChar
    (O := {x | 0 < (φ x).re}) (G := fun x => (φ x).im) (s := fun x => u x + i)
    ⟨isOpen_lt continuous_const (Complex.continuous_re.comp hφ.continuous),
      Complex.imCLM.contMDiff.comp hφ, hv, hR.isCompact,
      hR.inter (isClosed_le hv.continuous continuous_const),
      hR.inter (isClosed_le continuous_const hv.continuous), ?_,
      fun x hx => show 0 < (φ x).re by simp [show φ x = 1 from hx.1.1],
      fun x hx => ⟨fun e => by simp [show φ x = 1 from e],
        eq_one_of_im_eq_zero (h.isCircleSheet.norm_eq_one x) hx⟩,
      fun x _ hT => ⟨fun hx => hx.2, fun hx => ⟨hT, hx⟩⟩,
      fun x _ hT => ⟨fun hx => hx.2, fun hx => ⟨hT, hx⟩⟩, fun x hx => ?_⟩ hq hp) ha
  · rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ => show u x + i ≤ 0 ∨ 0 ≤ u x + i from le_total _ _
  · have him := ((Complex.imCLM.contMDiff.comp hφ) x).mdifferentiableAt hd0
    have h0 : u x + i = 0 := le_antisymm hx.1.2 hx.2.2
    exact surjective_pair_swap him ((hv x).mdifferentiableAt hd0)
      (surjective_mfderiv_pair_comp him ((h.contMDiff x).mdifferentiableAt hd0)
        (h.crosses.surjective_angle hφ h.contMDiff hx.1.1 (n := -i) (by push_cast; linarith))
        ((hasDerivAt_id (u x)).add_const (i : ℝ)) one_ne_zero)

/-- The turned sheet near the sheet is a product with an interval of their crossing. -/
theorem hasEulerChar_collar (b : h.Band) {η : ℝ} (h0 : 0 < η) (hr : η < b.radius)
    (hslab : ∀ x, Complex.normSq (φ x - 1) ≤ turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| ≤ η) :
    HasEulerChar ↥({x | turn φ u x = 1} ∩ {x | Complex.normSq (φ x - 1) ≤ turnWidth η}) 0 := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet.contMDiff
  set Y := {x | φ x = 1} ∩ {x | turn φ u x = 1}
  have hY : IsCompact Y := ((isClosed_eq hφ.continuous continuous_const).inter
    (isClosed_eq h.isCircleSheet_turn.contMDiff.continuous continuous_const)).isCompact
  have hYeq : Y = {x | 0 < (φ x).re} ∩
      (fun y => ((φ y).im, sin (π * u y))) ⁻¹' {0} := by
    ext x
    simp only [Y, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff, Prod.mk_eq_zero]
    have hturn : φ x = 1 → (turn φ u x = 1 ↔ sin (π * u x) = 0) := fun hx => by
      rw [← coe_exp_eq_one_iff, turn, hx, one_mul]
    refine ⟨fun ⟨hx, hx'⟩ => ⟨by simp [hx], by simp [hx], (hturn hx).1 hx'⟩,
      fun ⟨hre, him, hs⟩ => ?_⟩
    have hx := eq_one_of_im_eq_zero (h.isCircleSheet.norm_eq_one x) hre him
    exact ⟨hx, (hturn hx).2 hs⟩
  have hYχ : HasEulerChar Y 0 := by
    refine hasEulerChar_level_pair ((Complex.imCLM.contMDiff.comp hφ).prodMk_space
      (Real.contDiff_sin.contMDiff.comp (contMDiff_const.mul h.contMDiff))) hY
      (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.continuous)) hYeq fun x hx => ?_
    have hs : sin (π * u x) = 0 := congrArg Prod.snd (hYeq.subset hx).2
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 hs
    have hc : cos (π * u x) ≠ 0 := fun hc => by
      have := sin_sq_add_cos_sq (π * u x)
      rw [hs, hc] at this
      norm_num at this
    exact surjective_mfderiv_pair_comp (((Complex.imCLM.contMDiff.comp hφ) x).mdifferentiableAt
      hd0) ((h.contMDiff x).mdifferentiableAt hd0)
      (h.crosses.surjective_angle hφ h.contMDiff hx.1
        (mul_left_cancel₀ pi_pos.ne' (by linear_combination -hn)))
      (((hasDerivAt_id (u x)).const_mul π).sin) (by simp [hc, pi_pos.ne'])
  set T := {x | turn φ u x = 1} ∩ {x | Complex.normSq (φ x - 1) ≤ turnWidth η}
  have hflow : ∀ q : Y × Icc (-η) η,
      b.flow q.2 q.1 ∈ b.band ∧ nearTurn (φ (b.flow q.2 q.1)) = q.2 ∧
        b.foot (b.flow q.2 q.1) = q.1 := fun q => by
    obtain ⟨hU, hG⟩ := h.mem_sheet_iff.2 q.1.2.1
    have ht : |(q.2 : ℝ)| < b.radius := (abs_le.2 q.2.2).trans_lt hr
    exact ⟨(b.mem_band _ hU hG _ ht).1, (b.mem_band _ hU hG _ ht).2, b.foot_flow hU hG ht⟩
  have hmem : ∀ q : Y × Icc (-η) η, b.flow q.2 q.1 ∈ T := fun q => by
    obtain ⟨hb, hG, hf⟩ := hflow q
    have hre : 3 / 4 < (φ (b.flow q.2 q.1)).re := b.band_subset hb
    refine ⟨?_, (hslab _).2 ⟨hb, by rw [hG]; exact abs_le.2 q.2.2⟩⟩
    obtain ⟨n, hn⟩ := (turn_eq_one_iff q.1.2.1).1 q.1.2.2
    have hfoot : nearTurn (φ (b.foot (b.flow q.2 q.1))) + u (b.foot (b.flow q.2 q.1)) = n := by
      rw [hf, (h.mem_sheet_iff.2 q.1.2.1).2, zero_add, hn]
    refine (h.turn_eq_one_iff_sin (by linarith)).2 ?_
    rw [b.eq_of_small _ hb (-n) (by
      show |nearTurn (φ (b.foot (b.flow q.2 q.1))) + u (b.foot (b.flow q.2 q.1)) + _| < _
      rw [hfoot, Int.cast_neg, add_neg_cancel, abs_zero]
      exact b.margin_pos)]
    show sin (π * (nearTurn (φ (b.foot (b.flow q.2 q.1))) + u (b.foot (b.flow q.2 q.1)))) = 0
    rw [hfoot, mul_comm, sin_int_mul_pi]
  let Ψ : Y × Icc (-η) η → T := fun q => ⟨_, hmem q⟩
  have hΨ : Bijective Ψ := by
    refine ⟨fun q q' e => ?_, fun z => ?_⟩
    · have e' : b.flow q.2 q.1 = b.flow q'.2 q'.1 := congrArg Subtype.val e
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · rw [← (hflow q).2.2, e', (hflow q').2.2]
      · rw [← (hflow q).2.1, e', (hflow q').2.1]
    obtain ⟨hb, ht⟩ := (hslab z).1 z.2.2
    have hre : 3 / 4 < (φ z).re := b.band_subset hb
    have hf0 := b.foot_mem z hb
    have hf1 : φ (b.foot z) = 1 := h.mem_sheet_iff.1 hf0
    obtain ⟨n, hn⟩ := sin_eq_zero_iff.1 ((h.turn_eq_one_iff_sin (by linarith)).1 z.2.1)
    have hΘ : nearTurn (φ z) + u z = n := mul_left_cancel₀ pi_pos.ne' (by linear_combination -hn)
    have hsmall : |nearTurn (φ (b.foot z)) + u (b.foot z) + ((-n : ℤ) : ℝ)| < b.margin := by
      by_contra hm
      have := b.half_margin_le z hb (-n) (not_lt.1 hm)
      rw [hΘ, Int.cast_neg, add_neg_cancel, abs_zero] at this
      linarith [b.margin_pos]
    have hu' : u (b.foot z) = n := by
      have := b.eq_of_small z hb (-n) hsmall
      rw [hΘ] at this
      change (n : ℝ) = nearTurn (φ (b.foot z)) + u (b.foot z) at this
      rw [this, show nearTurn (φ (b.foot z)) = 0 from hf0.2, zero_add]
    refine ⟨(⟨b.foot z, hf1, (turn_eq_one_iff hf1).2 ⟨n, hu'⟩⟩,
      ⟨nearTurn (φ z), abs_le.1 ht⟩), Subtype.ext (b.flow_foot z)⟩
  have := isCompact_iff_compactSpace.1 hY
  have hc : Continuous Ψ := (b.isFlowOf.contMDiff.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  have : ContractibleSpace (Icc (-η) η) :=
    (convex_Icc _ _).contractibleSpace ⟨0, by constructor <;> linarith⟩
  exact hYχ.prod_contractible.of_homeomorph
    (hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ hΨ))

omit [T2Space N] [CompactSpace N] in
/-- The turned sheet crosses the edge of a thin slab transversally. -/
theorem surjective_collar (b : h.Band) {η : ℝ} (h0 : 0 < η) (h8 : η < 1 / 8)
    (hedge : ∀ x, Complex.normSq (φ x - 1) = turnWidth η ↔
      x ∈ b.band ∧ |nearTurn (φ x)| = η)
    {x : N} (hQ : turn φ u x = 1) (hx : Complex.normSq (φ x - 1) = turnWidth η) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (Complex.normSq (φ y - 1) - turnWidth η, (turn φ u y).im)) x) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hn := h.isCircleSheet.norm_eq_one
  obtain ⟨hb, hG0⟩ := (hedge x).1 hx
  have hre : 3 / 4 < (φ x).re := b.band_subset hb
  obtain ⟨n, hn'⟩ := sin_eq_zero_iff.1 ((h.turn_eq_one_iff_sin (by linarith)).1 hQ)
  have hΘn : nearTurn (φ x) + u x = n := mul_left_cancel₀ pi_pos.ne' (by linear_combination -hn')
  have hfoot : |nearTurn (φ (b.foot x)) + u (b.foot x) + ((-n : ℤ) : ℝ)| < b.margin := by
    by_contra hm
    have := b.half_margin_le x hb (-n) (not_lt.1 hm)
    rw [hΘn, Int.cast_neg, add_neg_cancel, abs_zero] at this
    linarith [b.margin_pos]
  have hG := (contMDiff_nearTurn h.isCircleSheet.contMDiff x).mdifferentiableAt hd0
  have hΘ := (h.contMDiff_angle x).mdifferentiableAt hd0
  have hsur := b.surjective_pair hb hfoot hG hΘ (h.mfderiv_angle_ne_zero (by linarith) hQ)
  set d : ℝ := 4 * π * sin (2 * π * nearTurn (φ x))
  have hd : d ≠ 0 := by
    refine mul_ne_zero (by positivity) fun hs => ?_
    obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 hs
    have hk' : (k : ℝ) = 2 * nearTurn (φ x) :=
      mul_right_cancel₀ pi_pos.ne' (by linear_combination hk)
    have hab := congrArg abs hk'
    rw [abs_mul, abs_two, hG0, ← Int.cast_abs] at hab
    have h1 : (0 : ℤ) < |k| ∧ |k| < 1 :=
      ⟨by exact_mod_cast hab.symm ▸ (by linarith : (0 : ℝ) < 2 * η),
        by exact_mod_cast hab.symm ▸ (by linarith : 2 * η < (1 : ℝ))⟩
    omega
  have hw : HasDerivAt (fun t => turnWidth t - turnWidth η) d (nearTurn (φ x)) :=
    ((((hasDerivAt_id _).const_mul (2 * π)).cos.const_mul 2).const_sub 2).sub_const _
      |>.congr_deriv (by simp [d]; ring)
  have hS : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Complex.normSq (φ y - 1) - turnWidth η) x _ :=
    (hw.hasFDerivAt.hasMFDerivAt.comp x hG.hasMFDerivAt).congr_of_eventuallyEq
      (eventually_of_mem (b.isOpen_band.mem_nhds hb) fun y hy => by
        have : 3 / 4 < (φ y).re := b.band_subset hy
        show Complex.normSq (φ y - 1) - turnWidth η = turnWidth (nearTurn (φ y)) - turnWidth η
        rw [normSq_sub_one_eq_turnWidth (hn y) (by linarith)])
  have hI := ((Complex.imCLM.contMDiff.comp h.isCircleSheet_turn.contMDiff) x).mdifferentiableAt hd0
  intro w
  set p := (show ℝ × ℝ from w)
  obtain ⟨v, hv⟩ := hsur ((p.1 / d, p.2 / (2 * π)) : ℝ × ℝ)
  have h1 := (mfderiv_pair_apply hG hΘ v).symm.trans hv
  refine ⟨v, (mfderiv_pair_apply hS.mdifferentiableAt hI v).trans (Prod.ext ?_ ?_)⟩
  · rw [hS.mfderiv]
    show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) * d = p.1
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x v) = p.1 / d from
      congrArg Prod.fst h1, div_mul_cancel₀ _ hd]
  · refine (mfderiv_im_of_angle (θ := fun y => nearTurn (φ y) + u y) (n := n) hΘ
      (eventually_of_mem (b.isOpen_band.mem_nhds hb) fun y hy => turn_eq_exp hn
        (by have : 3 / 4 < (φ y).re := b.band_subset hy; linarith)) hΘn v).trans ?_
    rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y) + u y) x v) =
      p.2 / (2 * π) from congrArg Prod.snd h1, mul_div_cancel₀ _ two_pi_pos.ne']

/-- A sheet that crosses a taut one, neither with a piece of positive Euler characteristic, has
at most the Euler characteristic of the taut one. -/
theorem exists_hasEulerChar_le (ht : IsTautSlab φ) {a : ℤ}
    (hR : HasEulerChar ↥{x | φ x = 1} a) (hp : PiecesNonpos φ u) (hs : SlabNonpos φ u) :
    ∃ χ, HasEulerChar ↥{x | turn φ u x = 1} χ ∧ χ ≤ a := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hφ := h.isCircleSheet.contMDiff
  have hn := h.isCircleSheet.norm_eq_one
  obtain ⟨b⟩ := h.nonempty_band
  obtain ⟨b'⟩ := h.conj.nonempty_band
  obtain ⟨ε, hε, htaut⟩ := ht
  have hwidth : ∀ᶠ η in 𝓝[>] (0 : ℝ), turnWidth (η / 2) ≤ ε := by
    have := tendsto_turnWidth.comp ((continuous_id.div_const (2 : ℝ)).tendsto' 0 0 (zero_div 2))
    exact nhdsWithin_le_nhds ((this.eventually (eventually_lt_nhds hε)).mono fun _ => le_of_lt)
  obtain ⟨η, ⟨hη, hr, h8, hsl⟩, ⟨-, hr', -, hsl'⟩, hηε, hQη⟩ :=
    ((h.eventually_slab b).and ((h.conj.eventually_slab b').and (hwidth.and hs))).exists
  have hslab := fun x => (hsl x).1
  have hslab' := fun x => (hsl' x).1
  set κ := min b.margin b'.margin / 2 with hκdef
  have hκ : 0 < κ := half_pos (lt_min b.margin_pos b'.margin_pos)
  have hκm : κ ≤ b.margin / 2 := by linarith [min_le_left b.margin b'.margin]
  have hκm' : κ ≤ b'.margin / 2 := by linarith [min_le_right b.margin b'.margin]
  set nq : N → ℝ := fun x => Complex.normSq (φ x - 1)
  set δ := turnWidth (η / 2)
  set A : N → ℝ := slabTurn φ η
  have hA : Continuous A := (contMDiff_slabTurn hφ η).continuous
  have hnq : Continuous nq :=
    Complex.continuous_normSq.comp (hφ.continuous.sub continuous_const)
  have hnq' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ nq :=
    (((contDiff_const (c := (2 : ℝ))).sub (contDiff_const.mul
      Complex.reCLM.contDiff)).contMDiff.comp hφ).congr fun x => normSq_sub_one (hn x)
  have hδ : 0 < δ := turnWidth_pos (by linarith) (by linarith)
  have hδη : δ < turnWidth η := lt_of_not_ge fun hle => by
    have := (turnWidth_le_turnWidth_iff (s := η) (η := η / 2)
      (by rw [abs_of_pos hη]; linarith) (by linarith) (by linarith)).1 hle
    rw [abs_of_pos hη] at this
    linarith
  obtain ⟨hside, -, hcomp⟩ := htaut δ ⟨hδ, hηε⟩
  set R := {x | φ x = 1}
  set Q := {x | turn φ u x = 1}
  set Qη := Q ∩ {x | turnWidth η ≤ nq x}
  have hQc : IsClosed Q := isClosed_eq h.isCircleSheet_turn.contMDiff.continuous continuous_const
  have hQηc : IsClosed Qη := hQc.inter (isClosed_le continuous_const hnq)
  -- the pieces of the first sheet
  have hp' : PiecesNonpos (fun x => conj (φ x)) fun x => -u x := fun σ hσ => by
    have hone : {x | conj (φ x) = 1} = R :=
      Set.ext fun x => (map_eq_one_iff _ (starRingEnd ℂ).injective :)
    have := hp (-σ) (hσ.symm.imp (fun e => by rw [e, neg_neg]) fun e => by rw [e])
    rw [hone]
    convert this using 4
    simp [mul_neg, sin_neg]
  have hρ : ∀ i : ℤ, ∃ χ, HasEulerChar ↥(R ∩ {x | 0 ≤ u x + i}) χ := fun i =>
    let ⟨χ, hχ, _⟩ := (h.eulerNonpos_part hp i).exists_hasEulerChar
      ((isClosed_eq hφ.continuous continuous_const).inter
        (isClosed_le continuous_const (h.contMDiff.continuous.add continuous_const)))
    ⟨χ, hχ⟩
  choose ρ hρ using hρ
  -- each competitor
  have hstep : ∀ i : ℤ, ∃ m, HasEulerChar ↥(Qη ∩ {x | A x + u x + i = 0}) m ∧
      m + ρ i ≤ ρ (i + 1) := by
    intro i
    set g := competitor φ u κ η i
    have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := contMDiff_competitor hφ h.contMDiff κ η i
    set Z := competitorLevel φ u κ η i
    have hZc : IsClosed Z :=
      (isClosed_le continuous_const hnq).inter (isClosed_singleton.preimage hg.continuous)
    have hreg : ∀ x, δ ≤ nq x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun x hx h0 =>
      h.mfderiv_competitor_ne_zero b b' hκ hκm hκm' hη h8 hslab hslab' hx h0
    have hedge : ∀ x, nq x = δ → g x ≠ 0 ∧ (0 < g x ↔ (φ x).im < 0) := fun x hx => by
      obtain ⟨hne, he, hmem⟩ := slabTurn_of_le hn hη (by linarith) hx.ge
      have him : (φ x).im = sin (2 * π * A x) := by
        conv_lhs => rw [← exp_sheetTurn (hn x) hne]
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, show A x = sheetTurn (φ x) from he]
      have hw : turnWidth (A x) = δ := by
        rw [show A x = sheetTurn (φ x) from he,
          ← normSq_sub_one_eq_turnWidth_sheetTurn (hn x) hne]
        exact hx
      have hσ := abs_le.1 (abs_softSign_le ((A x + u x + i) / κ))
      rcases le_total (A x) (1 / 2) with hle | hle
      · have hAx : A x = η / 2 := le_antisymm
          (le_trans (le_abs_self _) ((turnWidth_le_turnWidth_iff (abs_le.2
            ⟨by linarith [hmem.1], hle⟩) (by linarith) (by linarith)).1 hw.le)) hmem.1
        have hgneg : g x < 0 := by
          show slabProfile (η / 2) η (A x) + _ < 0
          rw [hAx, slabProfile_left (by linarith) (by linarith)]
          linarith [(abs_le.1 (abs_softSign_le ((η / 2 + u x + i) / κ))).2]
        refine ⟨hgneg.ne, ⟨fun hc => absurd hc hgneg.not_gt, fun hc => ?_⟩⟩
        rw [him, hAx] at hc
        exact absurd hc (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).not_gt
      · have hw' : turnWidth (1 - A x) ≤ turnWidth (η / 2) := by
          rw [turnWidth, show 2 * π * (1 - A x) = 2 * π - 2 * π * A x by ring, cos_two_pi_sub]
          exact hw.le
        have hAx : A x = 1 - η / 2 := by
          have := le_trans (le_abs_self _) ((turnWidth_le_turnWidth_iff (abs_le.2
            ⟨by linarith [hmem.2], by linarith⟩) (by linarith) (by linarith)).1 hw')
          linarith [hmem.2]
        have hgpos : 0 < g x := by
          show 0 < slabProfile (η / 2) η (A x) + _
          rw [hAx, slabProfile_one_sub (by linarith), slabProfile_left (by linarith) (by linarith)]
          linarith [(abs_le.1 (abs_softSign_le ((1 - η / 2 + u x + i) / κ))).1]
        refine ⟨hgpos.ne', iff_of_true hgpos ?_⟩
        rw [him, hAx, show 2 * π * (1 - η / 2) = 2 * π - π * η by ring, sin_two_pi_sub, neg_lt_zero]
        exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
    -- the middle
    set M := Qη ∩ {x | A x + u x + i = 0}
    have hMc : IsClosed M := hQηc.inter
      (isClosed_eq ((hA.add h.contMDiff.continuous).add continuous_const) continuous_const)
    have hQA : ∀ x, turnWidth η ≤ nq x → (x ∈ Q ↔ sin (π * (A x + u x)) = 0) := fun x hx => by
      obtain ⟨hne, he, -⟩ := slabTurn_of_le hn hη (by linarith) (hδη.le.trans hx)
      show turn φ u x = 1 ↔ _
      rw [turn_eq_exp_sheetTurn (hn x) hne, coe_exp_eq_one_iff, show A x = sheetTurn (φ x) from he]
    have hMZ : M = (Z ∩ {x | η ≤ A x}) ∩ {x | A x ≤ 1 - η} := by
      ext x
      constructor
      · rintro ⟨⟨-, hx⟩, h0⟩
        obtain ⟨hx', ha⟩ := (slab_iff hn hη (by linarith)).1 hx
        exact ⟨⟨⟨hx', (competitor_eq_zero_iff hκ hη ha).2 h0⟩, ha.1⟩, ha.2⟩
      · rintro ⟨⟨⟨hx, h0⟩, h1⟩, h2⟩
        have hxη := (slab_iff hn hη (by linarith)).2 ⟨hx, h1, h2⟩
        have hθ := (competitor_eq_zero_iff hκ hη ⟨h1, h2⟩).1 h0
        refine ⟨⟨(hQA x hxη).2 (sin_eq_zero_iff.2 ⟨-i, ?_⟩), hxη⟩, hθ⟩
        push_cast
        linear_combination (-π) * hθ
    have hM : EulerNonpos M := hQη.of_relOpen
      (isOpen_lt (((hA.add h.contMDiff.continuous).add continuous_const).abs) continuous_const)
      (U := {x | |A x + u x + i| < 1}) <| by
        ext x
        refine ⟨fun hx => ⟨hx.1, show |A x + u x + i| < 1 by rw [hx.2]; simp⟩,
          fun ⟨hx, (hlt : |A x + u x + i| < 1)⟩ => ⟨hx, ?_⟩⟩
        obtain ⟨k, hk⟩ := sin_eq_zero_iff.1 ((hQA x hx.2).1 hx.1)
        have hkA : A x + u x = k := mul_left_cancel₀ pi_pos.ne' (by linear_combination -hk)
        rw [hkA, ← Int.cast_add, ← Int.cast_abs] at hlt
        show A x + u x + i = 0
        have h0 : k + i = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
        rw [hkA, ← Int.cast_add, h0, Int.cast_zero]
    -- the two collars
    obtain ⟨e₁⟩ := h.nonempty_lower_homeomorph b (i := i) hκ hκm hη h8 hr hslab
    obtain ⟨e₂⟩ := h.conj.nonempty_lower_homeomorph b' (i := -(i + 1)) hκ hκm' hη h8 hr' hslab'
    have hupper : competitorLevel (fun x => conj (φ x)) (fun x => -u x) κ η (-(i + 1)) ∩
        {x | slabTurn (fun x => conj (φ x)) η x ≤ η} =
        (Z ∩ {x | η ≤ A x}) ∩ {x | 1 - η ≤ A x} := by
      rw [competitorLevel_conj hn hη (by linarith)]
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨hx, ha⟩
        rw [(competitor_conj (u := u) (κ := κ) (i := i) hn hη (by linarith) hx.1).2] at ha
        exact ⟨⟨hx, by linarith⟩, by linarith⟩
      · rintro ⟨⟨hx, -⟩, ha⟩
        rw [(competitor_conj (u := u) (κ := κ) (i := i) hn hη (by linarith) hx.1).2]
        exact ⟨hx, by linarith⟩
    have hPc : ∀ {v : N → ℝ}, Continuous v → IsCompact (R ∩ {x | 0 ≤ v x}) := fun hv =>
      ((isClosed_eq hφ.continuous continuous_const).inter
        (isClosed_le continuous_const hv)).isCompact
    have hlow : EulerNonpos (Z ∩ {x | A x ≤ η}) := (h.eulerNonpos_part hp i).of_homeomorph
      (hPc (h.contMDiff.continuous.add continuous_const)) e₁
    have hupp : EulerNonpos ((Z ∩ {x | η ≤ A x}) ∩ {x | 1 - η ≤ A x}) := hupper ▸
      (h.conj.eulerNonpos_part hp' (-(i + 1))).of_homeomorph
        ((isClosed_eq h.conj.isCircleSheet.contMDiff.continuous continuous_const).inter
          (isClosed_le continuous_const
            (h.conj.contMDiff.continuous.add continuous_const))).isCompact e₂
    -- the two junctions
    have hjoin : IsLevelSplit (Z ∩ {x | η ≤ A x}) M ((Z ∩ {x | η ≤ A x}) ∩ {x | 1 - η ≤ A x})
        ({x | δ < nq x} ∩ {x | η < A x}) g (fun x => A x - (1 - η)) := by
      refine ⟨(isOpen_lt continuous_const hnq).inter (isOpen_lt continuous_const hA), hg,
        (contMDiff_slabTurn hφ η).sub contMDiff_const,
        (hZc.inter (isClosed_le continuous_const hA)).isCompact, hMc,
        (hZc.inter (isClosed_le continuous_const hA)).inter (isClosed_le continuous_const hA),
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hMZ, ← inter_union_distrib_left]
        exact inter_eq_left.2 fun x _ => show A x ≤ 1 - η ∨ 1 - η ≤ A x from le_total _ _
      · rintro x ⟨hM', hU'⟩
        exact ⟨hδη.trans_le hM'.1.2, show η < A x by linarith [show 1 - η ≤ A x from hU'.2]⟩
      · exact fun x hx => ⟨fun hT => hT.1.2,
          fun h0 => ⟨⟨(show δ < nq x from hx.1).le, h0⟩, (show η < A x from hx.2).le⟩⟩
      · intro x _ hT
        rw [hMZ]
        exact ⟨fun hx => sub_nonpos.2 hx.2, fun hx => ⟨hT, sub_nonpos.1 hx⟩⟩
      · exact fun x _ hT => ⟨fun hx => sub_nonneg.2 hx.2, fun hx => ⟨hT, sub_nonneg.1 hx⟩⟩
      · rintro x ⟨hM', hU'⟩
        have hAx : A x = 1 - η := le_antisymm (hMZ.subset hM').2 hU'.2
        have hx : δ < nq x := hδη.trans_le hM'.1.2
        obtain ⟨hc, hs'⟩ := competitor_conj (u := u) (κ := κ) (i := i) hn hη (by linarith) hx.le
        have hj := h.conj.surjective_junction b' (i := -(i + 1)) hκ hκm' hη h8 hslab' (x := x)
          (by rw [normSq_conj_sub_one]; exact hx.le)
          (by rw [hs', show slabTurn φ η x = A x from rfl, hAx]; ring)
          (by rw [hc, show competitor φ u κ η i x = 0 from (hMZ.subset hM').1.1.2, neg_zero])
        have hev := (hnq.continuousAt.eventually (eventually_gt_nhds hx)).mono fun y hy =>
          competitor_conj (u := u) (κ := κ) (i := i) hn hη (by linarith) (le_of_lt hy)
        exact surjective_pair_of_eventuallyEq_neg
          (((contMDiff_slabTurn hφ η).sub contMDiff_const) x |>.mdifferentiableAt hd0)
          ((hg x).mdifferentiableAt hd0)
          (hev.mono fun y hy => by
            simp only [Pi.neg_apply, hy.2]
            show 1 - A y - η = -(A y - (1 - η))
            ring)
          (hev.mono fun y hy => hy.1) hj
    have hcut : IsLevelSplit Z (Z ∩ {x | A x ≤ η}) (Z ∩ {x | η ≤ A x}) {x | δ < nq x} g
        (fun x => A x - η) := by
      refine ⟨isOpen_lt continuous_const hnq, hg, (contMDiff_slabTurn hφ η).sub contMDiff_const,
        hZc.isCompact, hZc.inter (isClosed_le hA continuous_const),
        hZc.inter (isClosed_le continuous_const hA), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← inter_union_distrib_left]
        exact inter_eq_left.2 fun x _ => show A x ≤ η ∨ η ≤ A x from le_total _ _
      · rintro x ⟨⟨hx, h1⟩, -, h2⟩
        exact hδη.trans_le ((slab_iff hn hη (by linarith)).2
          ⟨hx.1, h2, (show A x ≤ η from h1).trans (by linarith)⟩)
      · exact fun x hx => ⟨fun hT => hT.2, fun h0 => ⟨(show δ < nq x from hx).le, h0⟩⟩
      · exact fun x _ hT => ⟨fun hx => sub_nonpos.2 hx.2, fun hx => ⟨hT, sub_nonpos.1 hx⟩⟩
      · exact fun x _ hT => ⟨fun hx => sub_nonneg.2 hx.2, fun hx => ⟨hT, sub_nonneg.1 hx⟩⟩
      · rintro x ⟨⟨hx, h1⟩, -, h2⟩
        exact h.surjective_junction b hκ hκm hη h8 hslab hx.1 (le_antisymm h1 h2) hx.2
    have hZn : EulerNonpos Z := EulerNonpos.of_isLevelSplit hcut hlow
      (EulerNonpos.of_isLevelSplit hjoin hM hupp)
    have : LocallyConnectedSpace Z := by
      have hman := (isTopologicalManifoldWithBoundary_levelPart (L := Z) (O := univ) hside hg
        isOpen_univ (by
          ext x
          exact ⟨fun hx => ⟨trivial, sub_nonneg.2 hx.1, hx.2⟩,
            fun hx => ⟨sub_nonneg.1 hx.2.1, hx.2.2⟩⟩) hZc.isCompact
        (fun x hx => hreg x hx.1 hx.2)
        fun x hx h0 => absurd hx.2 (hedge x (sub_eq_zero.1 h0)).1).1
      have := hman.locallyPathConnectedSpace
      infer_instance
    obtain ⟨p₁, hp₁, -⟩ := hlow.exists_hasEulerChar (hZc.inter (isClosed_le hA continuous_const))
    obtain ⟨m, hm, -⟩ := hM.exists_hasEulerChar hMc
    obtain ⟨p₂, hp₂, -⟩ := hupp.exists_hasEulerChar
      ((hZc.inter (isClosed_le continuous_const hA)).inter (isClosed_le continuous_const hA))
    have hZχ := hcut.hasEulerChar hp₁ (hjoin.hasEulerChar hm hp₂)
    have hle : p₁ + (m + p₂) ≤ a := by
      have := hcomp g hg hreg hedge (hZn.sphereFree hZc.isCompact)
      change eulerCharacteristic ↥Z ≤ _ at this
      rwa [hZχ.eulerCharacteristic_eq, hR.eulerCharacteristic_eq] at this
    have h1 : p₁ = ρ i := HasEulerChar.unique (hp₁.of_homeomorph e₁) (hρ i)
    have hset : {x | conj (φ x) = 1} ∩ {x | 0 ≤ -u x + ((-(i + 1) : ℤ) : ℝ)} =
        R ∩ {x | u x + ((i + 1 : ℤ) : ℝ) ≤ 0} := by
      ext x
      simp only [R, mem_inter_iff, mem_ofPred_eq, map_eq_one_iff _ (starRingEnd ℂ).injective]
      refine and_congr_right fun _ => ?_
      push_cast
      constructor <;> intro <;> linarith
    have h2 : p₂ + ρ (i + 1) = a := by
      refine h.hasEulerChar_add_part (hρ (i + 1)) ?_ hR
      rw [← hset]
      exact (hupper ▸ hp₂).of_homeomorph e₂
    exact ⟨m, hm, by linarith⟩
  -- all competitors together
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.contMDiff.continuous.continuousOn
  set L : ℕ := ⌈C⌉₊ + 3
  have hL : ∀ x, |u x| + 3 ≤ (L : ℝ) := fun x => by
    have h1 : |u x| ≤ C := hC x trivial
    have h2 := Nat.le_ceil C
    simp only [L, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hint : ∀ x ∈ Qη, ∃ k : ℤ, A x + u x = k ∧ A x ∈ Icc (0 : ℝ) 1 := fun x hx => by
    obtain ⟨hne, he, hmem⟩ := slabTurn_of_le hn hη (by linarith) (hδη.le.trans hx.2)
    have h1 : turn φ u x = 1 := hx.1
    rw [turn_eq_exp_sheetTurn (hn x) hne, coe_exp_eq_one_iff, sin_eq_zero_iff] at h1
    obtain ⟨k, hk⟩ := h1
    refine ⟨k, mul_left_cancel₀ pi_pos.ne' ?_, ?_, ?_⟩
    · rw [show A x = sheetTurn (φ x) from he]
      linear_combination -hk
    · linarith [hmem.1]
    · linarith [hmem.2]
  set W : ℕ → Set N := fun k => Qη ∩ {x | (L : ℝ) - k + 1 / 2 ≤ A x + u x}
  have hWc : ∀ k, IsClosed (W k) := fun k =>
    hQηc.inter (isClosed_le continuous_const (hA.add h.contMDiff.continuous))
  have hW : ∀ k : ℕ, ∃ w, HasEulerChar ↥(W k) w ∧
      w + ρ (-(L : ℤ)) ≤ ρ (-(L : ℤ) + k) := by
    intro k
    induction k with
    | zero =>
      have : IsEmpty ↥(W 0) := ⟨fun ⟨x, hx, (hx' : (L : ℝ) - (0 : ℕ) + 1 / 2 ≤ A x + u x)⟩ => by
        obtain ⟨-, -, hA'⟩ := hint x hx
        rw [Nat.cast_zero] at hx'
        linarith [hL x, le_abs_self (u x), hA'.2]⟩
      exact ⟨0, hasEulerChar_of_isEmpty, by simp⟩
    | succ k ih =>
      obtain ⟨w, hw, hwle⟩ := ih
      obtain ⟨m, hm, hmle⟩ := hstep (-(L : ℤ) + k)
      refine ⟨w + m, ?_, ?_⟩
      · have hu' : W (k + 1) = W k ∪ (Qη ∩ {x | A x + u x + ((-(L : ℤ) + k : ℤ) : ℝ) = 0}) := by
          ext x
          simp only [W, mem_inter_iff, mem_union, mem_ofPred_eq]
          constructor
          · rintro ⟨hx, h1⟩
            obtain ⟨j, hj, -⟩ := hint x hx
            rcases le_or_gt ((L : ℝ) - k + 1 / 2) (A x + u x) with h2 | h2
            · exact Or.inl ⟨hx, h2⟩
            refine Or.inr ⟨hx, ?_⟩
            push_cast at h1 ⊢
            rw [hj] at h1 h2 ⊢
            have e1 : ((L : ℤ) - k - 1 : ℤ) < j := by
              exact_mod_cast (show ((((L : ℤ) - k - 1 : ℤ)) : ℝ) < j by push_cast; linarith)
            have e2 : j < ((L : ℤ) - k + 1 : ℤ) := by
              exact_mod_cast (show (j : ℝ) < (((L : ℤ) - k + 1 : ℤ) : ℝ) by push_cast; linarith)
            rw [show j = (L : ℤ) - k by omega]
            push_cast
            ring
          · rintro (⟨hx, h1⟩ | ⟨hx, h1⟩) <;> refine ⟨hx, ?_⟩ <;> push_cast at h1 ⊢ <;> linarith
        rw [hu']
        refine IsLevelSplit.hasEulerChar_of_disjoint (hWc k).isCompact (hQηc.inter (isClosed_eq
          ((hA.add h.contMDiff.continuous).add continuous_const) continuous_const)).isCompact
          (Set.disjoint_left.2 fun x hx hx' => ?_) hw hm
        have h1 : (L : ℝ) - k + 1 / 2 ≤ A x + u x := hx.2
        have h2 : A x + u x + ((-(L : ℤ) + k : ℤ) : ℝ) = 0 := hx'.2
        push_cast at h2
        linarith
      · rw [show -(L : ℤ) + ((k + 1 : ℕ) : ℤ) = -(L : ℤ) + k + 1 by push_cast; ring]
        linarith
  obtain ⟨m, hm, hmle⟩ := hW (2 * L)
  have hWall : W (2 * L) = Qη := inter_eq_left.2 fun x hx => by
    obtain ⟨-, -, hA'⟩ := hint x hx
    show (L : ℝ) - ((2 * L : ℕ) : ℝ) + 1 / 2 ≤ A x + u x
    push_cast
    linarith [hL x, neg_le_abs (u x), hA'.1]
  rw [hWall] at hm
  have hfirst : ρ (-(L : ℤ)) = 0 := by
    refine HasEulerChar.unique (hρ _) ?_
    have : IsEmpty ↥(R ∩ {x | 0 ≤ u x + ((-(L : ℤ) : ℤ) : ℝ)}) := ⟨fun ⟨x, _, hx⟩ => by
      simp only [mem_ofPred_eq, Int.cast_neg, Int.cast_natCast] at hx
      linarith [hL x, le_abs_self (u x)]⟩
    exact hasEulerChar_of_isEmpty
  have hlast : ρ (-(L : ℤ) + ((2 * L : ℕ) : ℤ)) = a := by
    refine HasEulerChar.unique (hρ _) ?_
    have hall : R ∩ {x | 0 ≤ u x + ((-(L : ℤ) + ((2 * L : ℕ) : ℤ) : ℤ) : ℝ)} = R :=
      inter_eq_left.2 fun x _ => by
        show 0 ≤ u x + _
        push_cast
        linarith [hL x, neg_le_abs (u x)]
    rw [hall]
    exact hR
  rw [hfirst, hlast, add_zero] at hmle
  refine ⟨0 + m, IsLevelSplit.hasEulerChar (O := {x | 0 < (turn φ u x).re})
    (G := fun x => (turn φ u x).im) (s := fun x => nq x - turnWidth η)
    ⟨isOpen_lt continuous_const
      (Complex.continuous_re.comp h.isCircleSheet_turn.contMDiff.continuous),
      Complex.imCLM.contMDiff.comp h.isCircleSheet_turn.contMDiff,
      hnq'.sub contMDiff_const, hQc.isCompact,
      hQc.inter (isClosed_le hnq continuous_const), hQηc, ?_,
      fun x hx => show 0 < (turn φ u x).re by simp [show turn φ u x = 1 from hx.1.1],
      fun x hx => ⟨fun e => by simp [show turn φ u x = 1 from e],
        eq_one_of_im_eq_zero (h.isCircleSheet_turn.norm_eq_one x) hx⟩,
      fun x _ hT => ⟨fun hx => sub_nonpos.2 hx.2, fun hx => ⟨hT, sub_nonpos.1 hx⟩⟩,
      fun x _ hT => ⟨fun hx => sub_nonneg.2 hx.2, fun hx => ⟨hT, sub_nonneg.1 hx⟩⟩,
      fun x hx => ?_⟩ (h.hasEulerChar_collar b hη hr hslab) hm, by linarith⟩
  · rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ =>
      show nq x ≤ turnWidth η ∨ turnWidth η ≤ nq x from le_total _ _
  exact h.surjective_collar b hη h8 (fun x => (hsl x).2) hx.1.1 (le_antisymm hx.1.2 hx.2.2)

end IsCrossingTurn

end Canon.Sutured

end
