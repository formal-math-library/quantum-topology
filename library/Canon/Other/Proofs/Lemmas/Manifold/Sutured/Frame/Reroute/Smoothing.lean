import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.Shift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Manifold.UnitMapExtension

/-!
# The corner of a rerouting smoothed

A map of unit modulus has for ones what stays of the discs and the patches, pushed up along the
box to the height where the profile of the corner takes the value of the level. A shift of the
manifold along the box carries these ones to what stays and the patches. Outside a given
neighbourhood of the patches nothing changes.

## Main definitions

* `Canon.Sutured.Frame.Smoothed`

## Main results

* `Canon.Sutured.Frame.IsReroute.exists_smoothed`
-/

noncomputable section

open Set Filter Topology Function
open Canon.CornerSmoothing
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Frame

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {P : Piece N}

/-- A map whose ones are moved to the other discs, the part that stays and the patches. -/
structure Smoothed (F : Frame O P) (b : N → ℝ) (s : ℝ) (D B G X : Set N) where
  /-- The map. -/
  disc : N → ℂ
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ disc
  norm_eq_one : ∀ x ∈ offCores P F.core, ‖disc x‖ = 1
  /-- The shift. -/
  shift : N ≃ₜ N
  shift_moves : ∀ x, (0 ≤ P.height (shift x) ↔ 0 ≤ P.height x) ∧
    (P.height (shift x) = 0 ↔ P.height x = 0) ∧
    (shift x ≠ x → (∀ i, F.core i x < 0 ∧ F.core i (shift x) < 0) ∧
      x ∉ P.sutures ∧ shift x ∉ P.sutures)
  /-- The disc is carried into itself, and the others rest. -/
  shift_discs : ∀ x, (shift x ∈ D ↔ x ∈ D) ∧ (x ∈ discSet P F.core F.disc \ D → shift x = x)
  image_discSet :
    shift '' discSet P F.core disc = discSet P F.core F.disc \ D ∪ B ∪ G
  /-- The new discs are old ones that stay, except where `b` is positive. -/
  eq_disc : ∀ x ∈ discSet P F.core disc, 0 < b x ∨
    x ∈ discSet P F.core F.disc ∧ x ∉ D \ B ∪ G ∧ disc =ᶠ[𝓝 x] F.disc
  differential : ∀ x ∈ discSet P F.core disc,
    (x ∈ discSet P F.core F.disc ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (disc y).im) x =
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x) ∨
      (x ∉ P.sutures ∧ (∀ i, F.core i x < 0) ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (disc y).im) x ≠ 0 ∧
        (P.height x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, (disc y).im)) x)))
  swept_iff : ∀ x, shift x ∈ G \ B →
    ∀ᶠ y in 𝓝 x, y ∈ P.side → (shift y ∈ X ↔ s * (disc y).im ≤ 0)

/-- A unit with angle zero is one, and conversely. -/
private theorem arg_eq_zero_iff_eq_one' {z : ℂ} (hn : ‖z‖ = 1) : Complex.arg z = 0 ↔ z = 1 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have := Complex.norm_mul_exp_arg_mul_I z
  rw [h, hn] at this
  simpa using this.symm

variable {F : Frame O P} {b : N → ℝ} {s : ℝ} {D B G X : Set N}
  (β : F.RerouteBox b s D B G X)

/-- The angle of the smoothed corner, blended in by `ζ`. -/
private def cornerAngle (ζ : N → ℝ) (x : N) : ℝ :=
  β.level x + ζ x * (β.level (β.foot x) - β.level x) - ζ x * cornerProfile β.corner (b x)

/-- The part of the box in which the smoothed corner lies. -/
private def cornerZone : Set N :=
  {x | β.corner / 8 < b x ∧ b x < β.width / 2 ∧ β.foot x ∈ interior β.inner}

/-- In the zone of the corner the blend is over, and its height to push is that of the profile. -/
private theorem in_zone {ζ : N → ℝ}
    (hζ : ∀ x, |b x| ≤ β.width / 2 → β.foot x ∈ β.inner → ζ x = 1) {x : N}
    (hx : x ∈ cornerZone β) : β.foot x ∈ β.outer ∧ |b x| < β.width ∧
      cornerAngle β ζ x = β.level (β.foot x) - cornerProfile β.corner (b x) ∧
      β.top (β.foot x) = cornerHeight β.corner (β.level (β.foot x)) := by
  obtain ⟨h1, h2, h3⟩ := hx
  have hc := β.corner_pos
  have hw := β.width_pos
  have hb : |b x| ≤ β.width / 2 := by rw [abs_le]; constructor <;> linarith
  refine ⟨interior_subset (β.inner_subset (interior_subset h3)), hb.trans_lt (by linarith), ?_,
    β.top_inner (interior_subset h3)⟩
  simp [cornerAngle, hζ x hb (interior_subset h3)]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A blend to the box. -/
private theorem exists_blend (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) : ∃ ζ : N → ℝ,
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ζ ∧
      (∀ x, |b x| ≤ β.width / 2 → β.foot x ∈ β.inner → ζ x = 1) ∧
      ∀ x, ¬(|b x| < β.width ∧ β.foot x ∈ interior β.outer) → ζ =ᶠ[𝓝 x] 0 := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  set B₂ : Set N := (fun z : ℝ × N => β.flow z.1 z.2) ''
    (Icc (-(β.width / 2)) (β.width / 2) ×ˢ (β.inner ∩ {p | b p = 0}))
  have hw := β.width_pos
  have hB₂ : IsCompact B₂ := (isCompact_Icc.prod (β.isCompact_inner.inter_right
    (isClosed_eq hb.continuous continuous_const))).image β.contMDiff_flow.continuous
  obtain ⟨L, hL, hBL, hLbox⟩ := exists_compact_between hB₂
    ((isOpen_lt hb.continuous.abs continuous_const).inter
      (isOpen_interior.preimage (β.continuous_foot hb.continuous)))
    (show B₂ ⊆ {x | |b x| < β.width} ∩ β.foot ⁻¹' interior β.outer by
      rintro x ⟨⟨t, p⟩, ⟨ht, hp, hbp⟩, rfl⟩
      have htw : |t| ≤ β.width := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have hp' := interior_subset (β.inner_subset hp)
      refine ⟨show |b (β.flow t p)| < _ from ?_,
        show β.foot (β.flow t p) ∈ interior β.outer from ?_⟩
      · rw [β.b_orbit hp' hbp htw, abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      · rw [β.foot_orbit hp' hbp htw]
        exact β.inner_subset hp)
  obtain ⟨ζ, hζ0, hζ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hB₂.isClosed
    (disjoint_left.2 fun x hx hxB => hx (hBL hxB))
  refine ⟨ζ, ζ.contMDiff, fun x hx hp => hζ1 ⟨(b x, β.foot x), ⟨abs_le.1 hx, hp,
    β.b_foot (hx.trans (by linarith)) (interior_subset (β.inner_subset hp))⟩, β.flow_foot x⟩,
    fun x hx => ?_⟩
  filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hx (hLbox h)] with y hy
  exact hζ0 fun h => hy (interior_subset h)

/-- A positive function that is one off the cores and the modulus of the disc map near the
discs. -/
private theorem exists_modulus : ∃ m : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ m ∧
    (∀ x ∈ offCores P F.core, m x = 1) ∧
    ∀ x ∈ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x, m y = ‖F.disc y‖ := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K', hK'c, hDK', hK'⟩ := exists_compact_between F.isCompact_discSet
    (isOpen_ne_fun F.contMDiff.continuous continuous_const)
    (show discSet P F.core F.disc ⊆ {y | F.disc y ≠ 0} from fun x hx => by
      simp [show F.disc x = 1 from hx.2])
  obtain ⟨K'', hK'', hDK'', hK''K'⟩ :=
    exists_compact_between F.isCompact_discSet isOpen_interior hDK'
  obtain ⟨μ, hμ0, hμ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3) (n := (⊤ : ℕ∞))
    isOpen_interior.isClosed_compl hK''.isClosed
    (disjoint_left.2 fun x hx hxS => hx (hK''K' hxS))
  refine ⟨fun y => μ y * ‖F.disc y‖ + (1 - μ y), fun x => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ContMDiffAt.add ?_ (contMDiffAt_const.sub μ.contMDiff.contMDiffAt)
    by_cases h0 : F.disc x = 0
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have hxK : x ∉ K' := fun hK => hK' hK h0
      filter_upwards [hK'c.isClosed.isOpen_compl.mem_nhds hxK] with y hy
      simp [show μ y = 0 from hμ0 fun h => hy (interior_subset h)]
    · exact μ.contMDiff.contMDiffAt.mul
        ((contDiffAt_norm ℝ h0).contMDiffAt.comp x F.contMDiff.contMDiffAt)
  · show μ x * ‖F.disc x‖ + (1 - μ x) = 1
    rw [F.norm_eq_one x hx]; ring
  · filter_upwards [isOpen_interior.mem_nhds (hDK'' hx)] with y hy
    simp [show μ y = 1 from hμ1 (interior_subset hy)]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Off the zone of the corner the angle is that of the discs near them. -/
private theorem mem_far {ζ m : N → ℝ}
    (hm : ∀ x ∈ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x, m y = ‖F.disc y‖) {x : N}
    (hd : x ∈ discSet P F.core F.disc) (hH : cornerAngle β ζ =ᶠ[𝓝 x] β.level) :
    x ∈ interior {y | m y = ‖F.disc y‖ ∧ 0 < (F.disc y).re ∧
      β.level y = s * Complex.arg (F.disc y) ∧ cornerAngle β ζ y = β.level y} := by
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hm x hd, β.eventually_level x hd, hH, continuousAt_const.eventually_lt
    (Complex.continuous_re.comp F.contMDiff.continuous).continuousAt
    (show (0 : ℝ) < (F.disc x).re by simp [show F.disc x = 1 from hd.2])] with y h1 h2 h3 h4
  exact ⟨h1, h4, h2, h3⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The zeros of the angle of the corner are what goes to the other discs, the part that stays and
the patches. -/
private theorem ones_iff (h : F.IsReroute b s D B G X) {ζ m : N → ℝ}
    (hζ : ∀ x, |b x| ≤ β.width / 2 → β.foot x ∈ β.inner → ζ x = 1)
    (hζ0 : ∀ x, ¬(|b x| < β.width ∧ β.foot x ∈ interior β.outer) → ζ =ᶠ[𝓝 x] 0)
    (hm : ∀ x ∈ discSet P F.core F.disc, ∀ᶠ y in 𝓝 x, m y = ‖F.disc y‖) {x : N}
    (hx : x ∈ offCores P F.core) :
    ((x ∈ cornerZone β ∨ x ∈ interior {y | m y = ‖F.disc y‖ ∧ 0 < (F.disc y).re ∧
        β.level y = s * Complex.arg (F.disc y) ∧ cornerAngle β ζ y = β.level y} \ (D \ B ∪ G)) ∧
        cornerAngle β ζ x = 0) ↔
      β.shift h.contMDiff.continuous x ∈ discSet P F.core F.disc \ D ∪ B ∪ G := by
  have hDd := F.subset_discSet h.mem_discs
  have hc := β.corner_pos
  have hw := β.width_pos
  have hcw : β.corner = β.width / 4 := rfl
  have hs : s ≠ 0 := by rcases h.sign_eq with rfl | rfl <;> norm_num
  by_cases hxb : |b x| < β.width ∧ β.foot x ∈ β.outer
  · obtain ⟨hxb, hp⟩ := hxb
    have hb0 := β.b_foot hxb.le hp
    obtain ⟨t, ht, hT, ht0, htz⟩ := β.shift_apply h.contMDiff.continuous hxb
    obtain ⟨hxd, hxq, hpG, -⟩ := β.reading_orbit hp hb0 hxb.le (by rw [β.flow_foot]; exact hx.1)
    rw [β.flow_foot] at hxd hxq
    obtain ⟨hTd, hTq, -, -⟩ := β.reading_orbit hp hb0 ht.le
      (hT ▸ ((β.shift_keeps h.contMDiff.continuous).1.2 hx.1))
    rw [← hT] at hTd hTq
    constructor
    · rintro ⟨hxU, h0⟩
      have hz : β.level (β.foot x) = 0 → β.corner ≤ b x →
          β.shift h.contMDiff.continuous x ∈ discSet P F.core F.disc \ D ∪ B ∪ G := fun hz hcb => by
        have hG := hpG.2 hz.ge
        refine .inl (.inr ((hTq hz).2.2 (ht0.2 ?_)))
        rw [β.top_inner (interior_subset (β.subset_inner hG)), hz, cornerHeight_of_nonpos le_rfl]
        exact hcb
      rcases hxU with hxt | hxf
      · obtain ⟨-, -, he, htop⟩ := in_zone β hζ hxt
        rw [he, sub_eq_zero] at h0
        rcases (h0 ▸ cornerProfile_nonneg _ _ : 0 ≤ β.level (β.foot x)).eq_or_lt with hz' | hz'
        · exact hz hz'.symm ((cornerProfile_eq_zero_iff hc).1 (h0.symm.trans hz'.symm))
        · refine .inr ?_
          rw [hT, htz.2 (((eq_cornerProfile_iff hc hz' (abs_le.1 (β.abs_level_le _)).2).1
            h0.symm).trans htop.symm), β.flow_zero]
          exact hpG.2 hz'.le
      · obtain ⟨-, -, hq, hH⟩ := interior_subset hxf.1
        have hd : x ∈ discSet P F.core F.disc := by
          refine ⟨hx, (arg_eq_zero_iff_eq_one' (F.norm_eq_one x hx)).1 ?_⟩
          rw [hH, hq, mul_eq_zero] at h0
          exact h0.resolve_left hs
        have hz' := hxd.1 hd
        obtain ⟨hxD, hxB⟩ := hxq hz'
        have ht1 : 0 ≤ b x := hxB.1 (by_contra fun hn => hxf.2 (.inl ⟨hxD, hn⟩))
        refine hz hz' (not_lt.1 fun hlt => ?_)
        have hG := hpG.2 hz'.ge
        have he : cornerAngle β ζ x = -cornerProfile β.corner (b x) := by
          simp [cornerAngle, hz', hζ x (by rw [abs_of_nonneg ht1]; linarith)
            (interior_subset (β.subset_inner hG))]
        linarith [cornerProfile_pos hc hlt]
    · intro hTx
      by_cases hz : β.level (β.foot x) = 0
      · have hTB : β.shift h.contMDiff.continuous x ∈ B := by
          rcases hTx with (h1 | h1) | h1
          · exact absurd (hTq hz).1 h1.2
          · exact h1
          · exact h.inter_discSet ⟨h1, hDd (hTq hz).1⟩
        have hG := hpG.2 hz.ge
        have hcb : β.corner ≤ b x := by
          have := ht0.1 ((hTq hz).2.1 hTB)
          rwa [β.top_inner (interior_subset (β.subset_inner hG)), hz,
            cornerHeight_of_nonpos le_rfl] at this
        by_cases hlt : b x < β.width / 2
        · have hxt : x ∈ cornerZone β := ⟨by linarith, hlt, β.subset_inner hG⟩
          obtain ⟨-, -, he, -⟩ := in_zone β hζ hxt
          exact ⟨.inl hxt, by rw [he, hz, cornerProfile_of_le hc hcb, sub_zero]⟩
        · have hd := hxd.2 hz
          have hH : cornerAngle β ζ =ᶠ[𝓝 x] β.level := by
            filter_upwards [(β.continuous_foot h.contMDiff.continuous).continuousAt.eventually_mem
                (β.isOpen_flat.mem_nhds (β.mem_flat_outer _ hp hz)),
              h.contMDiff.continuous.continuousAt.eventually_const_lt
                (show β.corner < b x by linarith),
              (h.contMDiff.continuous.abs.continuousAt (x := x)).eventually_lt_const hxb]
              with y hfl hby hby'
            have := β.level_flow_eq _ hfl (b y) (hby'.le.trans β.width_le)
            rw [β.flow_foot] at this
            simp [cornerAngle, this, cornerProfile_of_le hc hby.le]
          refine ⟨.inr ⟨mem_far β hm hd hH, ?_⟩, ?_⟩
          · rintro (h1 | h1)
            · exact h1.2 ((hxq hz).2.2 (by linarith))
            · linarith [h.eq_zero_of_mem_patches h1]
          · rw [hH.eq_of_nhds, (β.eventually_level x hd).self_of_nhds,
              show F.disc x = 1 from hd.2]
            simp
      · have hTG : β.shift h.contMDiff.continuous x ∈ G :=
          hTx.resolve_left fun h1 => hz (hTd.1 (h1.elim (·.1) fun h1 => hDd (h.subset_disc h1)))
        have ht1 : t = 0 := by
          have := h.eq_zero_of_mem_patches hTG
          rwa [hT, β.b_orbit hp hb0 ht.le] at this
        have hG : β.foot x ∈ G := by rwa [hT, ht1, β.flow_zero] at hTG
        have hqp : 0 < β.level (β.foot x) := (hpG.1 hG).lt_of_ne (Ne.symm hz)
        have hbt := htz.1 ht1
        rw [β.top_inner (interior_subset (β.subset_inner hG))] at hbt
        obtain ⟨m1, m2⟩ := cornerHeight_mem hc (abs_le.1 (β.abs_level_le (β.foot x))).2
        have hxt : x ∈ cornerZone β := ⟨by linarith, by linarith, β.subset_inner hG⟩
        obtain ⟨-, -, he, -⟩ := in_zone β hζ hxt
        exact ⟨.inl hxt, by
          rw [he, (eq_cornerProfile_iff hc hqp (abs_le.1 (β.abs_level_le _)).2).2 hbt, sub_self]⟩
  · have hnb : β.width ≤ |b x| ∨ β.foot x ∉ β.outer := by rwa [not_and_or, not_lt] at hxb
    rw [β.shift_of_out h.contMDiff.continuous hnb]
    have hxG : x ∉ G := fun hG => by
      have hb0 := h.eq_zero_of_mem_patches hG
      refine hxb ⟨by rw [hb0, abs_zero]; exact hw, ?_⟩
      rw [β.foot_of_eq_zero hb0]
      exact interior_subset (β.inner_subset (interior_subset (β.subset_inner hG)))
    constructor
    · rintro ⟨hxt | hxf, h0⟩
      · exact absurd ⟨(in_zone β hζ hxt).2.1, (in_zone β hζ hxt).1⟩ hxb
      · obtain ⟨-, -, hq, hH⟩ := interior_subset hxf.1
        have hd : x ∈ discSet P F.core F.disc := by
          refine ⟨hx, (arg_eq_zero_iff_eq_one' (F.norm_eq_one x hx)).1 ?_⟩
          rw [hH, hq, mul_eq_zero] at h0
          exact h0.resolve_left hs
        by_cases hxD : x ∈ D
        · exact .inl (.inr (by_contra fun hn => hxf.2 (.inl ⟨hxD, hn⟩)))
        · exact .inl (.inl ⟨hd, hxD⟩)
    · intro hxS
      have hd : x ∈ discSet P F.core F.disc :=
        (hxS.resolve_right hxG).elim (·.1) fun h1 => hDd (h.subset_disc h1)
      have hH : cornerAngle β ζ =ᶠ[𝓝 x] β.level := by
        filter_upwards [hζ0 x fun hi => hxb ⟨hi.1, interior_subset hi.2⟩] with y hy
        simp [cornerAngle, show ζ y = 0 from hy]
      refine ⟨.inr ⟨mem_far β hm hd hH, fun h1 => h1.elim (fun h1 => h1.2
        ((hxS.resolve_right hxG).elim (fun h2 => absurd h1.1 h2.2) id)) hxG⟩, ?_⟩
      rw [hH.eq_of_nhds, (β.eventually_level x hd).self_of_nhds, show F.disc x = 1 from hd.2]
      simp

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The shift carries the disc into itself and leaves the others. -/
private theorem shift_discs (h : F.IsReroute b s D B G X) (x : N) :
    (β.shift h.contMDiff.continuous x ∈ D ↔ x ∈ D) ∧
      (x ∈ discSet P F.core F.disc \ D → β.shift h.contMDiff.continuous x = x) := by
  have hb := h.contMDiff.continuous
  have hDd := F.subset_discSet h.mem_discs
  by_cases hxb : |b x| < β.width ∧ β.foot x ∈ β.outer
  · obtain ⟨hxb, hp⟩ := hxb
    have hb0 := β.b_foot hxb.le hp
    obtain ⟨t, ht, hT, -⟩ := β.shift_apply hb hxb
    have key : 0 ≤ P.height x → (x ∈ D ↔ β.level (β.foot x) = 0) ∧
        (β.shift hb x ∈ D ↔ β.level (β.foot x) = 0) ∧
        (x ∈ discSet P F.core F.disc → x ∈ D) := fun h0 => by
      obtain ⟨hxd, hxq, -⟩ := β.reading_orbit hp hb0 hxb.le (by rw [β.flow_foot]; exact h0)
      rw [β.flow_foot] at hxd hxq
      obtain ⟨hTd, hTq, -⟩ := β.reading_orbit hp hb0 ht.le (hT ▸ (β.shift_keeps hb).1.2 h0)
      rw [← hT] at hTd hTq
      exact ⟨⟨fun hd => hxd.1 (hDd hd), fun hz => (hxq hz).1⟩,
        ⟨fun hd => hTd.1 (hDd hd), fun hz => (hTq hz).1⟩, fun hd => (hxq (hxd.1 hd)).1⟩
    exact ⟨⟨fun hT => have k := key ((β.shift_keeps hb).1.1 (hDd hT).1.1)
        k.1.2 (k.2.1.1 hT),
      fun hx => have k := key (hDd hx).1.1
        k.2.1.2 (k.1.1 hx)⟩, fun hx => absurd ((key hx.1.1.1).2.2 hx.1) hx.2⟩
  · have e := β.shift_of_out hb (x := x) (by rwa [not_and_or, not_lt] at hxb)
    exact ⟨by rw [e], fun _ => e⟩

omit [SigmaCompactSpace N] in
/-- The part away from the disc is compact. -/
private theorem isCompact_other (h : F.IsReroute b s D B G X) :
    IsCompact (discSet P F.core F.disc \ D ∪ B ∪ G) := by
  refine ((F.isCompact_discSet.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_)
    sdiff_subset).union ((F.isCompact_of_mem_discs h.mem_discs).of_isClosed_subset
      h.isClosed_kept h.subset_disc)).union h.isCompact_patches
  have hd := closure_minimal sdiff_subset F.isCompact_discSet.isClosed hx
  refine ⟨hd, fun hD => ?_⟩
  obtain ⟨y, hy, hy1, hy2⟩ :=
    mem_closure_iff_nhds.1 hx _ (F.eventually_mem_of_mem_discs h.mem_discs hD)
  exact hy2 (hy hy1)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The derivative of a function along the field of the box. -/
private theorem hasDerivAt_along (f : N → ℝ) {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) :
    HasDerivAt (fun a => f (β.flow a x))
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x (β.field x)) 0 :=
  hasDerivAt_map_curve (β.isMIntegralCurve x) (by rwa [β.flow_zero])
    (congrArg (fun y => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (β.field y))) (β.flow_zero x))

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Where the angle vanishes the imaginary part of the map with that angle has its differential. -/
private theorem hasMFDerivAt_mul_sin {m H : N → ℝ} {x : N}
    (hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) m x) (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H x)
    (hm1 : m x = 1) (hH0 : H x = 0) :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => m y * Real.sin (s * H y)) x
      (s • mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x) := by
  let g : ℝ × ℝ → ℝ := fun z => z.1 * Real.sin (s * z.2)
  have hg : HasFDerivAt g (s • ContinuousLinearMap.snd ℝ ℝ ℝ) (m x, H x) := by
    have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (m x, H x))).mul
      (((hasFDerivAt_snd (𝕜 := ℝ) (p := (m x, H x))).const_mul s).sin)
    refine h1.congr_fderiv ?_
    ext <;> simp [hm1, hH0]
  refine (hg.hasMFDerivAt.comp x (hm.prodMk_space hH).hasMFDerivAt).congr_mfderiv ?_
  exact ContinuousLinearMap.ext fun v =>
    congrArg (fun z : ℝ × ℝ => s * z.2) (mfderiv_pair_apply hm hH v)

/-- The corner can be smoothed in any neighbourhood of the patches. -/
theorem IsReroute.exists_smoothed (h : F.IsReroute b s D B G X) {U : Set N} (hU : IsOpen U)
    (hGU : G ⊆ U) : ∃ σ : F.Smoothed b s D B G X, ∀ x ∉ U, σ.shift x = x ∧
      (x ∈ discSet P F.core σ.disc → σ.disc =ᶠ[𝓝 x] F.disc) := by
  obtain ⟨β, hβU⟩ := h.exists_box hU hGU
  have hb := h.contMDiff
  obtain ⟨ζ, hζs, hζ1, hζ0⟩ := exists_blend β hb
  obtain ⟨m, hms, hm1, hm⟩ := exists_modulus (F := F)
  set H : N → ℝ := cornerAngle β ζ with hHdef
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (β.contMDiff_level.add (hζs.mul ((β.contMDiff_level.comp (β.contMDiff_foot hb)).sub
      β.contMDiff_level))).sub (hζs.mul (contDiff_cornerProfile.contMDiff.comp hb))
  have hUt : IsOpen (cornerZone β) := (isOpen_lt continuous_const hb.continuous).inter
    ((isOpen_lt hb.continuous continuous_const).inter
      (isOpen_interior.preimage (β.continuous_foot hb.continuous)))
  set Uf : Set N := interior {y | m y = ‖F.disc y‖ ∧ 0 < (F.disc y).re ∧
    β.level y = s * Complex.arg (F.disc y) ∧ H y = β.level y} \ (D \ B ∪ G) with hUfdef
  have hUf : IsOpen Uf := isOpen_interior.inter h.isClosed_moved.isOpen_compl
  let f : N → ℂ := fun x => (m x : ℂ) * Complex.exp ((s * H x : ℝ) * Complex.I)
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        contDiff_const).cexp).contMDiff.comp (hms.prodMk_space hH)
  have hs : |s| = 1 := by rcases h.sign_eq with rfl | rfl <;> norm_num
  have hfar : ∀ x ∈ Uf, f x = F.disc x ∧ H x = β.level x := fun x hx => by
    obtain ⟨h1, -, h3, h4⟩ := interior_subset hx.1
    refine ⟨?_, h4⟩
    show (m x : ℂ) * Complex.exp ((s * H x : ℝ) * Complex.I) = F.disc x
    rw [h1, h4, h3, ← mul_assoc, h.mul_self_sign, one_mul]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hbound : ∀ x ∈ cornerZone β ∪ Uf, |H x| < 2 * π := fun x hx => by
    have hπ := Real.pi_gt_three
    rw [abs_lt]
    rcases hx with hx | hx
    · obtain ⟨-, -, he, -⟩ := in_zone β hζ1 hx
      obtain ⟨h1, h2⟩ := abs_le.1 (β.abs_level_le (β.foot x))
      have h3 := cornerProfile_lt_three β.corner_pos hx.1.le
      have h4 := cornerProfile_nonneg β.corner (b x)
      rw [hHdef, he]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := abs_le.1 (β.abs_level_le x)
      rw [(hfar x hx).2]
      constructor <;> linarith
  have hfone : ∀ x ∈ offCores P F.core, x ∈ cornerZone β ∪ Uf → (f x = 1 ↔ H x = 0) :=
    fun x hx hxU => by
    show ((m x : ℂ) * _ = 1 ↔ _)
    rw [hm1 x hx, Complex.ofReal_one, one_mul, Complex.exp_eq_one_iff]
    refine ⟨?_, fun h0 => ⟨0, by simp [h0]⟩⟩
    rintro ⟨n, hn⟩
    have hv : s * H x = n * (2 * π) := by simpa using congrArg Complex.im hn
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hne
      have h2 := congrArg abs hv
      rw [abs_mul, abs_mul, hs, one_mul, abs_of_pos Real.two_pi_pos] at h2
      nlinarith [hbound x hxU, Real.two_pi_pos]
    subst hn0
    rcases h.sign_eq with rfl | rfl <;> simpa using hv
  set T := β.shift hb.continuous
  set S := discSet P F.core F.disc \ D ∪ B ∪ G
  have hSoff : S ⊆ offCores P F.core := union_subset (union_subset (fun x hx => hx.1.1)
    fun x hx => (F.subset_discSet h.mem_discs (h.subset_disc hx)).1) h.patches_offCores
  have hmem : ∀ x ∈ offCores P F.core,
      (x ∈ cornerZone β ∪ Uf ∧ f x = 1) ↔ T x ∈ S := fun x hx =>
    Iff.trans (and_congr_right fun hxU => hfone x hx hxU)
      (ones_iff β h hζ1 hζ0 hm hx)
  have hones : {x | x ∈ offCores P F.core ∩ (cornerZone β ∪ Uf) ∧ f x = 1} = T ⁻¹' S := by
    ext x
    refine ⟨fun hx => (hmem x hx.1.1).1 ⟨hx.1.2, hx.2⟩, fun hx => ?_⟩
    have hxo := (β.shift_mem_offCores hb.continuous).1 (hSoff hx)
    exact ⟨⟨hxo, ((hmem x hxo).2 hx).1⟩, ((hmem x hxo).2 hx).2⟩
  obtain ⟨ψ, hψs, hψn, hψ1, hψf⟩ := exists_unitMap_of_local (hUt.union hUf) F.isCompact_offCores
    hfs.contMDiffOn (fun x hx => by
      show ‖(m x : ℂ) * Complex.exp ((s * H x : ℝ) * Complex.I)‖ = 1
      rw [norm_mul, hm1 x hx.1, Complex.norm_exp_ofReal_mul_I]
      simp)
    (by rw [hones]; exact T.isCompact_preimage.2 (isCompact_other h))
  have hdisc : ∀ x ∈ discSet P F.core ψ,
      x ∈ cornerZone β ∪ Uf ∧ H x = 0 ∧ ψ =ᶠ[𝓝 x] f := fun x hx => by
    obtain ⟨hU, h1⟩ := (hψ1 x hx.1).1 hx.2
    exact ⟨hU, (hfone x hx.1 hU).1 h1, hψf x ⟨hx.1, hU⟩ h1⟩
  have hψfar : ∀ x ∈ discSet P F.core ψ, x ∈ Uf →
      x ∈ discSet P F.core F.disc ∧ ψ =ᶠ[𝓝 x] F.disc := fun x hx hxf => by
    have he : ψ =ᶠ[𝓝 x] F.disc :=
      (hdisc x hx).2.2.trans (eventually_of_mem (hUf.mem_nhds hxf) fun y hy => (hfar y hy).1)
    exact ⟨⟨hx.1, he.eq_of_nhds.symm.trans hx.2⟩, he⟩
  refine ⟨{
    disc := ψ
    contMDiff := hψs
    norm_eq_one := hψn
    shift := T
    shift_moves := fun x => β.shift_keeps hb.continuous (x := x)
    shift_discs := shift_discs β h
    image_discSet := ?_
    eq_disc := fun x hx => ?_
    differential := fun x hx => ?_
    swept_iff := fun x hx => ?_ }, fun x hxU => ?_⟩
  · have e : discSet P F.core ψ = T ⁻¹' S := by
      rw [← hones]
      ext x
      exact ⟨fun hx => ⟨⟨hx.1, ((hψ1 x hx.1).1 hx.2).1⟩, ((hψ1 x hx.1).1 hx.2).2⟩,
        fun hx => ⟨hx.1.1, (hψ1 x hx.1.1).2 ⟨hx.1.2, hx.2⟩⟩⟩
    rw [e, T.image_preimage]
  · rcases (hdisc x hx).1 with hxt | hxf
    · exact .inl ((div_pos β.corner_pos (by norm_num)).trans hxt.1)
    · exact .inr ⟨(hψfar x hx hxf).1, hxf.2, (hψfar x hx hxf).2⟩
  · obtain ⟨hU, h0, heq⟩ := hdisc x hx
    rcases hU with hxt | hxf
    · obtain ⟨hp, hbx, he, htop⟩ := in_zone β hζ1 hxt
      have hb0 := β.b_foot hbx.le hp
      obtain ⟨hxd, -, -, -⟩ := β.reading_orbit hp hb0 hbx.le (by rw [β.flow_foot]; exact hx.1.1)
      rw [β.flow_foot] at hxd
      have him : (fun y => (ψ y).im) =ᶠ[𝓝 x] fun y => m y * Real.sin (s * H y) := by
        filter_upwards [heq] with y hy
        show (ψ y).im = _
        rw [hy]
        exact (Complex.im_ofReal_mul _ _).trans
          (congrArg (m y * ·) (Complex.exp_ofReal_mul_I_im _))
      have hHd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H x := (hH x).mdifferentiableAt (by simp)
      have hD := ((hasMFDerivAt_mul_sin ((hms x).mdifferentiableAt (by simp)) hHd
        (hm1 x hx.1) h0 (s := s)).congr_of_eventuallyEq him).mfderiv
      have h0' : β.level (β.foot x) = cornerProfile β.corner (b x) := sub_eq_zero.1 (he ▸ h0)
      rcases (h0' ▸ cornerProfile_nonneg _ _ : 0 ≤ β.level (β.foot x)).eq_or_lt with hz | hz
      · left
        have hcb : β.corner ≤ b x :=
          (cornerProfile_eq_zero_iff β.corner_pos).1 (h0'.symm.trans hz.symm)
        have hd := hxd.2 hz.symm
        refine ⟨hd, ?_⟩
        set u : N → ℝ := fun y => cornerProfile β.corner (b y)
        have hHl : H =ᶠ[𝓝 x] fun y => β.level y - u y := by
          filter_upwards [hUt.mem_nhds hxt, (β.continuous_foot hb.continuous).continuousAt
            |>.eventually_mem (β.isOpen_flat.mem_nhds (β.mem_flat_outer _ hp hz.symm))]
            with y hy hfl
          obtain ⟨-, hby, hey, -⟩ := in_zone β hζ1 hy
          have := β.level_flow_eq _ hfl (b y) (hby.le.trans β.width_le)
          rw [β.flow_foot] at this
          rw [hHdef, hey, this]
        have hu : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) u x (0 : TangentSpace (𝓡 3) x →L[ℝ] ℝ) := by
          have := (hasDerivAt_cornerProfile_zero β.corner_pos hcb).hasFDerivAt.hasMFDerivAt.comp x
            ((hb x).mdifferentiableAt (by simp)).hasMFDerivAt
          exact this.congr_mfderiv (by ext v; show _ * (0 : ℝ) = 0; exact mul_zero _)
        have hl := ((hasMFDerivAt_arg ((F.contMDiff x).mdifferentiableAt (by simp)) hd.2).const_smul
          s).congr_of_eventuallyEq (β.eventually_level x hd)
        have hHm := ((hl.sub hu).congr_of_eventuallyEq hHl).mfderiv
        rw [hD, hHm]
        exact ContinuousLinearMap.ext fun v => show s * (s * _ - 0) = _ by
          rw [sub_zero, ← mul_assoc, h.mul_self_sign, one_mul]; rfl
      · right
        obtain ⟨ho1, ho2⟩ := β.off_orbit hp hbx.le
        rw [β.flow_foot] at ho1 ho2
        have hlt : b x < β.corner := not_le.1 fun hle => by
          rw [cornerProfile_of_le β.corner_pos hle] at h0'
          exact hz.ne' h0'
        obtain ⟨d, hd0, hd⟩ := deriv_cornerProfile_neg β.corner_pos hlt
        have hsmall : ∀ᶠ a in 𝓝 (0 : ℝ), |b x + a| < β.width ∧ β.flow a x ∈ cornerZone β := by
          refine (((continuous_const.add continuous_id).abs.continuousAt
            (x := (0 : ℝ))).eventually_lt_const (by simpa using hbx)).and ?_
          exact (β.contMDiff_flow.continuous.comp (continuous_id.prodMk continuous_const))
            |>.continuousAt.eventually_mem (hUt.mem_nhds (by simpa [β.flow_zero] using hxt))
        have hdH : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x (β.field x)) = -d := by
          refine (hasDerivAt_along β H hHd).unique ?_
          have hd' : HasDerivAt (fun a => β.level (β.foot x) - cornerProfile β.corner (b x + a))
              (-d) 0 := ((hd.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (b x))
                (by simp)).congr_deriv (by simp)).const_sub _
          refine hd'.congr_of_eventuallyEq ?_
          filter_upwards [hsmall] with a ha
          obtain ⟨-, -, hea, -⟩ := in_zone β hζ1 ha.2
          have e : β.flow a x = β.flow (b x + a) (β.foot x) := by
            rw [add_comm, β.flow_add, β.flow_foot]
          show H (β.flow a x) = _
          rw [hHdef, hea, e, β.b_orbit hp hb0 ha.1.le, β.foot_orbit hp hb0 ha.1.le]
        have hdI : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (ψ y).im) x (β.field x)) ≠ 0 := by
          rw [hD]
          show s * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x (β.field x)) ≠ 0
          rw [hdH]
          exact mul_ne_zero (by rintro rfl; norm_num at hs) (neg_ne_zero.2 hd0.ne)
        refine ⟨ho2, ho1, fun hzero => hdI (by rw [hzero]; rfl), fun hedge => ?_⟩
        refine surjective_mfderiv_pair ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))
          ((Complex.imCLM.contMDiff.comp hψs x).mdifferentiableAt (by simp))
          (P.isCompactSide.regular x hedge) (v := β.field x) ?_ hdI
        refine (hasDerivAt_along β P.height
          ((P.isCompactSide.contMDiff x).mdifferentiableAt (by simp))).unique ?_
        refine (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hsmall] with a ha
        have e : β.flow a x = β.flow (b x + a) (β.foot x) := by
          rw [add_comm, β.flow_add, β.flow_foot]
        obtain ⟨-, g1⟩ := β.height_orbit hp ha.1.le
        obtain ⟨-, g2⟩ := β.height_orbit hp hbx.le
        rw [β.flow_foot] at g2
        show P.height (β.flow a x) = 0
        rw [e, g1, ← g2]
        exact hedge
    · left
      obtain ⟨hd, he⟩ := hψfar x hx hxf
      exact ⟨hd, Filter.EventuallyEq.mfderiv_eq (he.mono fun y hy => congrArg Complex.im hy)⟩
  · have hxS : T x ∈ S := .inr hx.1
    have hxo := (β.shift_mem_offCores hb.continuous).1 (hSoff hxS)
    obtain ⟨hxU, hfx⟩ := (hmem x hxo).2 hxS
    have h0 := (hfone x hxo hxU).1 hfx
    have hbG := h.eq_zero_of_mem_patches hx.1
    have hbox : |b x| < β.width ∧ β.foot x ∈ β.outer := by
      by_contra hn
      rw [not_and_or, not_lt] at hn
      have e := β.shift_of_out hb.continuous hn
      rw [e] at hx hbG
      rcases hn with hn | hn
      · rw [hbG, abs_zero] at hn
        linarith [β.width_pos]
      · rw [β.foot_of_eq_zero hbG] at hn
        exact hn (interior_subset (β.inner_subset (interior_subset (β.subset_inner hx.1))))
    obtain ⟨hbx, hp⟩ := hbox
    have hb0 := β.b_foot hbx.le hp
    obtain ⟨t, ht, hT, -, htz⟩ := β.shift_apply hb.continuous hbx
    have ht1 : t = 0 := by
      rw [show T x = _ from hT, β.b_orbit hp hb0 ht.le] at hbG
      exact hbG
    have hTx : T x = β.foot x := by rw [show T x = _ from hT, ht1, β.flow_zero]
    have hq : 0 < β.level (β.foot x) := β.level_pos _ (hTx ▸ hx.1) fun hd =>
      hx.2 (h.inter_discSet ⟨hx.1, hTx ▸ hd⟩)
    have hin := β.subset_inner (hTx ▸ hx.1)
    have hbtop := htz.1 ht1
    rw [β.top_inner (interior_subset hin)] at hbtop
    obtain ⟨m1, m2⟩ := cornerHeight_mem β.corner_pos (abs_le.1 (β.abs_level_le (β.foot x))).2
    have hcw : β.corner = β.width / 4 := rfl
    have hw := β.width_pos
    have hxt : x ∈ cornerZone β := ⟨by linarith, by linarith, hin⟩
    filter_upwards [hUt.mem_nhds hxt, hψf x ⟨hxo, hxU⟩ hfx,
      ((β.contMDiff_level.continuous.comp (β.continuous_foot hb.continuous)).continuousAt
        (x := x)).eventually_const_lt (show (0 : ℝ) < β.level (β.foot x) from hq),
      (hms.continuous.continuousAt (x := x)).eventually_const_lt
        (show (0 : ℝ) < m x by rw [hm1 x hxo]; exact one_pos),
      (hH.continuous.abs.continuousAt (x := x)).eventually_lt_const
        (show |H x| < π by rw [h0, abs_zero]; exact Real.pi_pos)] with y hy hψy hqy hmy hHy hys
    obtain ⟨hpy, hby, hey, htopy⟩ := in_zone β hζ1 hy
    obtain ⟨u, hu, hTy, hu0, huz⟩ := β.shift_apply hb.continuous hby
    obtain ⟨-, -, -, hX⟩ := β.reading_orbit hpy (β.b_foot hby.le hpy) hu.le
      (hTy ▸ ((β.shift_keeps hb.continuous).1.2 hys))
    rw [← hTy] at hX
    rw [hX, and_iff_left (show (0 : ℝ) ≤ β.level (β.foot y) from hqy.le), hψy]
    have hsin : s * (f y).im = m y * Real.sin (H y) := by
      rw [show (f y).im = m y * Real.sin (s * H y) from (Complex.im_ofReal_mul _ _).trans
        (congrArg (m y * ·) (Complex.exp_ofReal_mul_I_im _))]
      rcases h.sign_eq with rfl | rfl <;> simp
    rw [hsin, show m y * Real.sin (H y) ≤ 0 ↔ H y ≤ 0 from ?_, hHdef, hey, sub_nonpos,
      le_cornerProfile_iff β.corner_pos (q := β.level (β.foot y)) hqy
        (abs_le.1 (β.abs_level_le _)).2, ← htopy]
    · refine ⟨fun hu1 => ?_, fun hle => ?_⟩
      · rcases hu1.eq_or_lt with e | e
        · exact (huz.1 e).le
        · exact (not_le.1 fun hle => (hu0.2 hle).not_gt e).le
      · rcases hle.eq_or_lt with e | e
        · exact (huz.2 e).le
        · exact (not_le.1 fun hle' => (hu0.1 hle').not_gt e).le
    · obtain ⟨h1, h2⟩ := abs_lt.1 hHy
      refine ⟨fun hle => not_lt.1 fun hpos =>
        (mul_pos hmy (Real.sin_pos_of_pos_of_lt_pi hpos h2)).not_ge hle, fun hle => ?_⟩
      exact mul_nonpos_of_nonneg_of_nonpos hmy.le
        (Real.sin_nonpos_of_nonpos_of_neg_pi_le hle h1.le)
  · have hbox : ¬(|b x| < β.width ∧ β.foot x ∈ β.outer) := fun hn =>
      hxU (β.flow_foot x ▸ hβU _ hn.2 _ hn.1.le)
    refine ⟨β.shift_of_out hb.continuous (by rwa [not_and_or, not_lt] at hbox), fun hx => ?_⟩
    refine (hψfar x hx ((hdisc x hx).1.resolve_left fun hxt => hbox ?_)).2
    exact ⟨(in_zone β hζ1 hxt).2.1, (in_zone β hζ1 hxt).1⟩

end Canon.Sutured.Frame

end
