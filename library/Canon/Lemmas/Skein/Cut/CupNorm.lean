/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.CupNormChart
import Canon.Lemmas.Skein.Cut.CupNormFinger
import Canon.Lemmas.Skein.Cut.CupNormMove
import Canon.Lemmas.Skein.Cut.CupNormParam
import Canon.Lemmas.Skein.Cut.CupNormPictures
import Canon.Lemmas.Skein.Cut.CupNormWall
import Canon.Lemmas.Skein.Wall.ChartShrink
import Canon.Lemmas.Skein.Wall.OrientedWallDisc
import Canon.Lemmas.Skein.Wall.RibbonWall

/-!
# The normalisation of the cup move at a wall

A cup move at a wall (`Skein.StatedTangle.IsWallCupMove`) replaces a strand beside the wall by
a finger through it, in a chart in which the strand is the ribbon over a line and the finger
the ribbon over a bump.  This file shows that both members are wall isotopic to the two members
of a cup move in normal form (`Skein.StatedTangle.IsWallCapMove`), of the sign of the slope: in
a smaller chart the strand is the standard cap beside the wall and the finger the standard
finger through it.

The strand and the finger are moved separately, each by a ribbon move
(`Skein.StatedTangle.exists_isWallIsotopic_of_isRibbonMove`) along the straight-line homotopy,
in the common parameter, from the old curve to the new one (`Skein.cupNormCurve`); the new chart
is the old one with the plane scaled by `1/8` and the heights lowered by `1/2`.

## Main results

* `Skein.StatedTangle.IsWallCupMove.exists_isWallCapMove`: the two members of a cup move at a
  wall are wall isotopic to the two members of a cup move in normal form.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The open box lies in the standard box. -/
theorem cupNormBox_subset_wallBall : cupNormBox ⊆ wallBall := fun _ hp =>
  ⟨fun k => (hp.1 k).le, abs_le.1 hp.2.le⟩

/-- The new box lies in the open box. -/
theorem cupNormChart_image_wallBall_subset {g : ℝ → ℝ}
    (hg : ∀ h ∈ Icc (-3 : ℝ) 3, g h ∈ Ioo (-3 : ℝ) 3) :
    cupNormChart g '' wallBall ⊆ cupNormBox := by
  rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
  refine ⟨fun k => ?_, abs_lt.2 (hg _ hp2)⟩
  have h1 : |p.1 k| ≤ 3 := hp1 k
  have h2 : ((1 / 8 : ℝ) • p.1) k = 1 / 8 * p.1 k := rfl
  show |((1 / 8 : ℝ) • p.1) k| < 3
  rw [h2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  linarith

open StatedTangle in
/-- **The normalisation of the cup move.**  The two members of a cup move through the wall are
wall isotopic to the two members of a cup move in normal form, of the sign of the slope: there
are a sign `ε` and stated tangles `T₁`, `T₁'`, wall isotopic to `T` and `T'`, which in a wall
chart are the standard cap beside the wall and the standard finger through it. -/
theorem StatedTangle.IsWallCupMove.exists_isWallCapMove [T2Space S]
    {o : Manifold.Orientation I S} {c : Set S} (hc : IsWallCurve I c)
    {T T' : StatedSurfaceTangle I S} (hT : T.IsWallTransverse c) (hT' : T'.IsWallTransverse c)
    (h : IsWallCupMove o c T T') :
    ∃ (ε : ℝ) (T₁ T₁' : StatedSurfaceTangle I S), (ε = 1 ∨ ε = -1) ∧
      IsWallIsotopic c T T₁ ∧ IsWallIsotopic c T' T₁' ∧ IsWallCapMove o c ε T₁ T₁' := by
  obtain ⟨ψ, f, ε, hψ, hf, hε, hTs, hTf, hout, hst, hfree⟩ := h
  obtain ⟨Q, hQ⟩ := exists_isCupNormInner
  obtain ⟨g, hg, hgw, hg3⟩ := exists_cupNormHeightChange
  have hid := isCupNormInner_id
  have hgm : StrictMono g := strictMono_of_deriv_pos hg.2
  have hinj : InjOn (Prod.map ψ f) wallBall := hψ.injOn_prodMap hf
  have hΩ : cupNormBox ⊆ wallBall := cupNormBox_subset_wallBall
  have hK : cupNormChart g '' wallBall ⊆ cupNormBox := cupNormChart_image_wallBall_subset hg3
  -- the two ribbon moves
  have hmoveS : IsRibbonMove cupNormBox
      (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q))
      (cupNormLevel ε (cupNormHeight ε fun _ => 0)) (-3) (-(5 / 2)) (5 / 2) 3 := by
    refine isRibbonMove_cupNorm hε contDiff_const hQ.contDiff_cupNormX hQ.contDiff_cupNormY
      (contDiff_cupNormHeight contDiff_const) (fun s hs => ?_) hQ.monotone_cupNormY
      hQ.deriv_cupNorm (fun s s' => hQ.cupNorm_injective) (fun s => by simp)
      (fun s => ?_) (abs_cupNormY_le Q)
      (fun s hs => abs_cupNormHeight_le hε (fun _ => ⟨le_rfl, zero_le_one⟩) hs)
    · simp [cupNormX, cupNormY, cupNormHeight, cupNormBlend_of_le_sq hs]
    · have := hQ.cupNormX_mem (Or.inr rfl) s
      exact abs_le.2 ⟨this.1, this.2.trans (by norm_num)⟩
  have hmoveF : IsRibbonMove cupNormBox
      (cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s))
      (cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε))) (-3) (-(5 / 2)) (5 / 2) 3 := by
    refine isRibbonMove_cupNorm hε contDiff_cupFingerX hid.contDiff_cupNormX hid.contDiff_cupNormY
      (contDiff_cupNormHeight (contDiff_cupNormFingerHeight ε)) (fun s hs => ?_)
      hid.monotone_cupNormY hid.deriv_cupNorm (fun s s' => hid.cupNorm_injective)
      abs_cupFingerX_le (fun s => ?_) (abs_cupNormY_le _)
      (fun s hs => abs_cupNormHeight_le hε (cupNormFingerHeight_mem ε) hs)
    · rw [cupFingerX_of_le_sq (by linarith)]
      simp [cupNormX, cupNormY, cupNormHeight, cupNormBlend_of_le_sq hs]
    · have := hid.cupNormX_mem (Or.inl rfl) s
      exact abs_le.2 ⟨this.1, this.2.trans (by norm_num)⟩
  -- the pictures at the time `0`
  have hpicS : T.1.1 ∩ Prod.map ψ f '' cupNormBox =
      Prod.map ψ f '' (ribbon (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) 0)
        (cupNormLevel ε (cupNormHeight ε fun _ => 0) 0) ∩ cupNormBox) := by
    rw [← wallStrand_eq_ribbon]
    exact KRel.inter_image_eq_of_subset hinj hΩ hTs
  have hpicF : T'.1.1 ∩ Prod.map ψ f '' cupNormBox =
      Prod.map ψ f '' (ribbon
        (cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s) 0)
        (cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) 0) ∩ cupNormBox) := by
    rw [← wallFinger_eq_ribbon]
    exact KRel.inter_image_eq_of_subset hinj hΩ hTf
  -- the strand stays on its side of the wall
  have hSneg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ τ,
      cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) u τ 0 < 0 := by
    intro u hu τ
    rw [cupNormCurve_apply_zero]
    have h1 := cupNormX_neg Q τ
    rcases hu.1.eq_or_lt with rfl | hu0
    · norm_num
    · nlinarith [hu.2, mul_neg_of_pos_of_neg hu0 h1]
  -- the wall isotopy of the strand
  obtain ⟨T₁, hiso₁, hT₁, hst₁⟩ := StatedTangle.exists_isWallIsotopic_of_isRibbonMove hc hψ hf
    hmoveS hΩ hT hpicS
    (fun u hu τ _ => ⟨fun h0 => absurd h0 (hSneg u hu τ).ne,
      fun h0 => absurd h0 (hSneg 0 (left_mem_Icc.2 zero_le_one) τ).ne⟩)
    (fun u hu τ _ h0 => absurd h0 (hSneg u hu τ).ne)
    (fun u _ τ _ τ' _ h0 => absurd h0 (hSneg 0 (left_mem_Icc.2 zero_le_one) τ).ne)
    (fun u _ τ _ h0 => absurd h0 (hSneg 0 (left_mem_Icc.2 zero_le_one) τ).ne)
  -- the wall isotopy of the finger
  have hzero : ∀ τ, cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s)
      0 τ 0 = 0 ↔ τ ^ 2 = 1 / 2 := fun τ =>
    cupNormCurve_finger_zero_iff (left_mem_Icc.2 zero_le_one) τ
  obtain ⟨T₁', hiso₁', hT₁', hst₁'⟩ := StatedTangle.exists_isWallIsotopic_of_isRibbonMove hc hψ hf
    hmoveF hΩ hT' hpicF
    (fun u hu τ _ => by rw [cupNormCurve_finger_zero_iff hu, hzero])
    (fun u hu τ _ h0 =>
      deriv_cupNormCurve_finger_ne_zero hu ((cupNormCurve_finger_zero_iff hu τ).1 h0))
    (fun u hu τ _ τ' _ h0 h0' hne =>
      abs_cupNormLevel_finger_sub hε hu ((hzero τ).1 h0) ((hzero τ').1 h0') hne)
    (by
      intro u hu τ hτ h0 p hp hpmov hpc
      have hτ2 : τ ^ 2 = 1 / 2 := (hzero τ).1 h0
      have hm := abs_le.1 (abs_cupNormLevel_finger_le hε hu hτ2)
      have hpT : p ∈ T.1.1 := by
        by_contra hpT
        have hpB : p ∈ Prod.map ψ f '' wallBall := by
          by_contra hpB
          have : p ∈ T'.1.1 \ Prod.map ψ f '' wallBall := ⟨hp, hpB⟩
          rw [← hout] at this
          exact hpT this.1
        obtain ⟨z, ⟨hzF, hzB⟩, rfl⟩ : p ∈ Prod.map ψ f '' (wallFinger ε ∩ wallBall) :=
          hTf ▸ ⟨hp, hpB⟩
        have hzc : ψ z.1 ∈ c := connectedComponentIn_subset _ _ hpc
        have hz0 : z.1 0 = 0 := (hψ.2.2.2 z.1).1 hzc
        have hzX : cupFingerX (z.1 1) = z.1 0 := by
          rw [hzF.1, cupFingerX]
          ring_nf
        have hz2 : z.1 1 ^ 2 = 1 / 2 := by
          rw [← hzero, cupNormCurve_apply_zero]
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          rw [hzX, hz0]
        refine hpmov ⟨_, ⟨(z.1 1, 4 * (z.2 - ε * z.1 1 / 2)), ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · constructor <;> nlinarith
        · have := abs_le.1 hzF.2
          constructor <;> linarith [this.1, this.2]
        · congr 1
          refine Prod.ext ?_ ?_
          · show cupNormCurve cupFingerX _ _ 0 (z.1 1) = z.1
            rw [cupNormCurve_zero]
            ext k
            fin_cases k
            · exact hzX
            · rfl
          · show cupNormLevel ε _ 0 (z.1 1) + 4 * (z.2 - ε * z.1 1 / 2) / 4 = z.2
            rw [cupNormLevel_zero]
            ring
      intro hmem
      obtain ⟨y, hy, hyp⟩ := hmem
      exact hfree p hpT hpc ⟨y, ⟨by linarith [hy.1], by linarith [hy.2]⟩, hyp⟩)
  -- the pictures at the time `1`
  obtain ⟨hin₁, hout₁⟩ := hmoveS.inter_image_eq (hinj.mono hΩ) hpicS hT₁
  obtain ⟨hin₁', hout₁'⟩ := hmoveF.inter_image_eq (hinj.mono hΩ) hpicF hT₁'
  have hcomp : ∀ A : Set (EuclideanSpace ℝ (Fin 2) × ℝ),
      Prod.map (fun x => ψ ((1 / 8 : ℝ) • x)) (f ∘ g) '' A =
        Prod.map ψ f '' (cupNormChart g '' A) := fun A => by
    rw [image_image]
    rfl
  have houtΩ : T.1.1 \ Prod.map ψ f '' cupNormBox = T'.1.1 \ Prod.map ψ f '' cupNormBox := by
    refine KRel.diff_image_eq_of_subset (fun z hz hzΩ => ?_) hTs hTf hout
    have h1 := wallStrand_diff_cupNormBox hε (ε := ε)
    constructor
    · intro hzS
      have : z ∈ (wallStrand ε ∩ wallBall) \ cupNormBox := ⟨⟨hzS, hz⟩, hzΩ⟩
      rw [h1] at this
      exact this.1.1
    · intro hzF
      have : z ∈ (wallFinger ε ∩ wallBall) \ cupNormBox := ⟨⟨hzF, hz⟩, hzΩ⟩
      rw [← h1] at this
      exact this.1.1
  refine ⟨ε, T₁, T₁', hε, hiso₁, hiso₁', fun x => ψ ((1 / 8 : ℝ) • x), f ∘ g,
    hψ.comp_smul (by norm_num) (by norm_num), ⟨hf.1.comp hg.1, fun h => ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (f ∘ g) (deriv f (g h) * deriv g h) h :=
      ((hf.1.differentiable (by simp) _).hasDerivAt).comp h
        ((hg.1.differentiable (by simp) _).hasDerivAt)
    rw [h1.deriv]
    exact mul_pos (hf.2 _) (hg.2 _)
  · rw [hcomp, hcomp, KRel.inter_image_eq_of_subset (hinj.mono hΩ) hK hin₁,
      ribbon_strand_inter hQ hgm hgw]
  · rw [hcomp, hcomp, KRel.inter_image_eq_of_subset (hinj.mono hΩ) hK hin₁',
      ribbon_finger_inter hgm hgw]
  · rw [hcomp]
    refine KRel.diff_image_eq_of_subset (fun z _ hzK => ?_) hin₁ hin₁'
      (by rw [hout₁, hout₁', houtΩ])
    have h1 := ribbon_strand_diff hQ hgw (ε := ε) (g := g)
    constructor
    · intro hzS
      have : z ∈ ribbon (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) 1)
          (cupNormLevel ε (cupNormHeight ε fun _ => 0) 1) \ cupNormChart g '' wallBall :=
        ⟨hzS, hzK⟩
      rw [h1] at this
      exact this.1
    · intro hzF
      have : z ∈ ribbon
          (cupNormCurve cupFingerX (cupNormX (1 / 2) fun s => s) (cupNormY fun s => s) 1)
          (cupNormLevel ε (cupNormHeight ε (cupNormFingerHeight ε)) 1) \
          cupNormChart g '' wallBall := ⟨hzF, hzK⟩
      rw [← h1] at this
      exact this.1
  · rw [hst₁, hst₁', hst]
  · intro p hp hpc hmem
    have h0 : (fun x => ψ ((1 / 8 : ℝ) • x)) 0 = ψ 0 := by
      simp
    rw [h0] at hpc
    obtain ⟨y, hy, hyp⟩ := hmem
    have hgy : g y = y - 1 / 2 := hgw y ⟨by linarith [hy.1], hy.2⟩
    rw [hT₁] at hp
    rcases hp with hp | hp
    · refine hfree p hp.1 hpc ⟨g y, ⟨?_, ?_⟩, hyp⟩
      · rw [hgy]
        linarith [hy.1]
      · rw [hgy]
        linarith [hy.2]
    · obtain ⟨_, ⟨⟨τ, σ⟩, -, rfl⟩, rfl⟩ := hp
      have hpc' : ψ (cupNormCurve (fun _ => -1) (cupNormX (-(3 / 2)) Q) (cupNormY Q) 1 τ) ∈ c :=
        connectedComponentIn_subset _ _ hpc
      exact (hSneg 1 (right_mem_Icc.2 zero_le_one) τ).ne ((hψ.2.2.2 _).1 hpc')

end Skein
