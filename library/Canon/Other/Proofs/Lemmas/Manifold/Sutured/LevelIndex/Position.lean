import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Children
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Gauge
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Small
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SmallWidths
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.ChildSlab

/-!
# A level in position for the step along a sheet

A level is in position when it crosses the edge, the sutures and the rim transversally off their
common points and is tilted against the sheet, its curves cross the sutures least, and the rim
cuts no bigons off it save at circles parallel to filled sutures, from which it runs to filled
ends. A tilted level is transversal to all thin rounded cuts, so it is regular in the children.

Original definition: the position in the level argument for the genus bound in zero surgery.

## Main definitions

* `Canon.Sutured.Piece.IsLevelPosition`

## Main results

* `Canon.Sutured.Piece.IsLevelPosition.exists_isRegularLevel_children`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {z : N → ℝ} {r : ℝ}

/-- The position of a level in which the step is made: it is transverse to sutures and rim, off
their common points and tilted against the sheet; its essential curves cross least, its trivial
curves have discs free of sutures and rim, no bigon is cut off by it and the rim away from the
circles parallel to filled sutures, and from these it runs on the coherent side to filled ends. -/
structure IsLevelPosition (P : Piece N) (φ : N → ℂ) (z : N → ℝ) (r : ℝ) : Prop where
  level : P.IsRegularLevel z r
  sutures_transverse : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x)
  rim_transverse : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x)
  off_triple : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ≠ r
  sheet_tilt : ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x, 0 ≤ P.height x → z x = r →
    (φ x).im ≠ 0 → |(φ x).im| < δ → 0 < (φ x).re →
      ∃ w : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) z x w = 0 ∧
        mvfderiv (𝓡 3) (fun y => (φ y).im) x w = 1 ∧
        |(φ x).im * mvfderiv (𝓡 3) P.height x w| ≤ η
  crossing_eq : ∀ c ∈ P.essentialCurves z r, P.minCrossing c = (c ∩ P.sutures).ncard
  trivial_clean : ∀ c ∈ P.levelCurves z r, P.IsTrivialCurve c → ∃ f : ℂ → N, IsDiscMap f ∧
    MapsTo f (closedBall 0 1) (P.edge \ (P.sutures ∪ P.rim φ)) ∧ f '' sphere 0 1 = c
  no_bigon : ¬ HasBigon (P.edge \ P.filled) (P.edge ∩ z ⁻¹' {r})
    (P.rim φ \ {x | P.IsParallelToFilled φ x})
  band : ∀ x, P.IsParallelToFilled φ x → z x = r → ∃ g : ℝ → N,
    ContinuousOn g (Icc 0 1) ∧ MapsTo g (Icc 0 1) (P.edge ∩ z ⁻¹' {r}) ∧ g 0 = x ∧
    (∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ P.rim φ) ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), P.sign (g t) * (φ (g t)).im < 0) ∧
    (g 1 ∈ P.filled ∨ P.IsParallelToFilled φ (g 1) ∧
      ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < P.sign (g t) * (φ (g t)).im)

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A vector in the level across a second function and a vector across the level span the
directions of both. -/
theorem surjective_mfderiv_pair_of_mvfderiv {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    {u w : TangentSpace (𝓡 3) x} (hu : mvfderiv (𝓡 3) g x u ≠ 0)
    (hw : mvfderiv (𝓡 3) g x w = 0) (hwf : mvfderiv (𝓡 3) f x w ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) := by
  rintro ⟨p, q⟩
  set A := mvfderiv (𝓡 3) f x
  set D := mvfderiv (𝓡 3) g x
  refine ⟨(q / D u) • u + ((p - q / D u * A u) / A w) • w, ?_⟩
  have h : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x
      ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact hf.hasMFDerivAt.prodMk hg.hasMFDerivAt
  rw [h.mfderiv]
  refine Prod.ext ?_ ?_
  · show A ((q / D u) • u + ((p - q / D u * A u) / A w) • w) = p
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, div_mul_cancel₀ _ hwf]
    ring
  · show D ((q / D u) • u + ((p - q / D u * A u) / A w) • w) = q
    rw [map_add, map_smul, map_smul, hw, smul_zero, add_zero, smul_eq_mul, div_mul_cancel₀ _ hu]

namespace IsLevelPosition

variable (hpos : P.IsLevelPosition φ z r) (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) (hφ : P.IsSheet φ)
include hpos hz hφ

/-- The level is transversal to the edge of every thin rounded cut. -/
theorem exists_transverse_cutHeight [T2Space N] :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ x, 0 ≤ P.height x → P.cutHeight φ ε x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.cutHeight φ ε y, z y)) x) := by
  have hh := P.isCompactSide.contMDiff
  have hv := hφ.contMDiff_im
  have hre : Continuous fun y => (φ y).re :=
    Complex.continuous_re.comp hφ.contMDiff.continuous
  have hL : IsClosed (z ⁻¹' {r}) := isClosed_singleton.preimage hz.continuous
  -- near the edge the sheet crosses the level
  set U : Set N := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, z y)) x)}
  have hU : IsOpen U := isOpen_iff_eventually.2 fun x hx =>
    eventually_surjective_mfderiv (hv.prodMk_space hz) hx
  have hcorner : ∀ x, P.height x = 0 → φ x = 1 → z x = r → x ∈ U := fun x h1 h2 h3 =>
    surjective_mfderiv_clm_comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
      (fun v => ⟨(0, v), rfl⟩)
      ((hh.prodMk_space (hv.prodMk_space hz) x).mdifferentiableAt (by simp))
      (hpos.rim_transverse x h1 h2 h3)
  obtain ⟨h₀, hh₀, hlow⟩ : ∃ h₀ > (0 : ℝ), ∀ x ∈ P.sheet φ, z x = r → P.height x ≤ h₀ → x ∈ U := by
    set A : Set N := (P.side ∩ (φ ⁻¹' {1} ∩ z ⁻¹' {r})) \ U
    have hA : IsCompact A := (P.isCompact_side.inter_right
      ((isClosed_singleton.preimage hφ.contMDiff.continuous).inter hL)).diff hU
    have hpA : ∀ x ∈ A, 0 < P.height x := fun x hx =>
      lt_of_le_of_ne hx.1.1 fun h => hx.2 (hcorner x h.symm hx.1.2.1 hx.1.2.2)
    obtain ⟨m, hm, hmA⟩ := hA.exists_forall_le' (f := P.height) P.continuous_height.continuousOn hpA
    exact ⟨m / 2, half_pos hm, fun x hx hzx hxh => by_contra fun hxU => by
      linarith [hmA x ⟨⟨hx.1, hx.2, hzx⟩, hxU⟩]⟩
  have hlowev := eventually_surjective_cutGauge_mul hφ.contMDiff hφ.norm_eq_one hz
    (K := P.side ∩ (z ⁻¹' {r} ∩ {x | P.height x ≤ h₀}))
    (P.isCompact_side.inter_right (hL.inter (isClosed_le P.continuous_height continuous_const)))
    (fun x hx => hx.1) (fun x hx h0 _ => hpos.level.transverse x h0 hx.2.1)
    (fun x hx _ h1 => hlow x ⟨hx.1, h1⟩ hx.2.1 hx.2.2)
    (fun x hx h0 h1 => hpos.rim_transverse x h0 h1 hx.2.1)
  obtain ⟨ε₁, hε₁, hP₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hlowev
  obtain ⟨δ, hδ, htilt⟩ := hpos.sheet_tilt (h₀ / 4) (by linarith)
  set δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ one_pos
  refine ⟨min ε₁ (h₀ * δ' ^ 2 / 2), lt_min hε₁ (by positivity), fun ε hε x hx hcut hzx => ?_⟩
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => (hf x).mdifferentiableAt (by simp)
  have hC := contMDiff_cutHeight (P := P) hφ.contMDiff ε
  have hgh : cutGauge φ x * P.height x = ε := sub_eq_zero.1 hcut
  rcases le_or_gt (P.height x) h₀ with hxh | hxh
  · have h := hP₁ ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ x ⟨hx, hzx, hxh⟩ hgh
    have hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => cutGauge φ y * P.height y :=
      (contMDiff_cutGauge hφ.contMDiff).mul hh
    obtain ⟨w, hw⟩ := h (1, 0)
    obtain ⟨u, hu⟩ := h (0, 1)
    have hp : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (cutGauge φ y * P.height y, z y)) x
        ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => cutGauge φ y * P.height y) x).prod
          (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z x)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact (hd hsm).hasMFDerivAt.prodMk (hd hz).hasMFDerivAt
    rw [hp.mfderiv] at hw hu
    refine surjective_mfderiv_pair_of_mvfderiv (hd hC) (hd hz) (u := u) (w := w) ?_ ?_ ?_
    · rw [show mvfderiv (𝓡 3) z x u = 1 from congrArg Prod.snd hu]
      exact one_ne_zero
    · exact congrArg Prod.snd hw
    · rw [show P.cutHeight φ ε = fun y => (fun y => cutGauge φ y * P.height y) y - ε from rfl,
        mvfderiv_fun_sub (hd hsm) mdifferentiableAt_const, mvfderiv_const, sub_zero,
        show mvfderiv (𝓡 3) (fun y => cutGauge φ y * P.height y) x w = 1 from congrArg Prod.fst hw]
      exact one_ne_zero
  have hpos' : 0 < P.height x := hh₀.trans hxh
  have hG : 0 < cutGauge φ x := pos_of_mul_pos_left (hgh ▸ hε.1) hpos'.le
  have hG2 : cutGauge φ x < δ' ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ hpos'.le
    rw [hgh]
    nlinarith [hε.2.trans (min_le_right _ _), mul_lt_mul_of_pos_left hxh (pow_pos hδ' 2)]
  have hn := hφ.norm_eq_one x hx
  have hvδ : |(φ x).im| < δ' := by
    refine lt_of_pow_lt_pow_left₀ 2 hδ'.le ?_
    rw [sq_abs]
    exact (sq_im_le_normSq_sub_one _).trans_lt hG2
  have hGe : cutGauge φ x = 2 * (1 - (φ x).re) := normSq_sub_one_eq hn
  have hrex : 0 < (φ x).re := by
    nlinarith [hG2, pow_le_one₀ hδ'.le (min_le_right δ 1) (n := 2)]
  have hvx : (φ x).im ≠ 0 := fun h => by
    rw [hGe, hφ.eq_one_of_im_eq_zero hx h hrex.le] at hG
    simp at hG
  obtain ⟨w, hw0, hw1, hwh⟩ :=
    htilt x hx hzx hvx (hvδ.trans_le (min_le_left _ _)) hrex
  obtain ⟨u, hu⟩ : ∃ u, mvfderiv (𝓡 3) z x u ≠ 0 := by
    by_contra! hall
    exact hpos.level.regular x hzx (ContinuousLinearMap.ext hall)
  refine surjective_mfderiv_pair_of_mvfderiv (hd hC) (hd hz) hu hw0 ?_
  rw [hφ.mvfderiv_cutHeight, hφ.mvfderiv_cutGauge hpos' hrex.ne', hw1, mul_one]
  intro hzero
  -- the height moves too little to undo the climb of the gauge
  have hG2v : cutGauge φ x ≤ 2 * (φ x).im ^ 2 := normSq_sub_one_le_two_mul hn hrex.le
  set D := mvfderiv (𝓡 3) P.height x w
  have ha : 0 < |(φ x).im| := abs_pos.2 hvx
  have h1 : cutGauge φ x * |D| ≤ 2 * |(φ x).im| * (h₀ / 4) := by
    refine (mul_le_mul_of_nonneg_right hG2v (abs_nonneg D)).trans ?_
    rw [abs_mul] at hwh
    rw [← sq_abs]
    nlinarith [mul_le_mul_of_nonneg_left hwh ha.le]
  have h2 : P.height x * (2 * |(φ x).im| / (φ x).re) = cutGauge φ x * |D| := by
    have e := congrArg abs (eq_neg_of_add_eq_zero_left hzero)
    rw [abs_mul, abs_of_pos hG, abs_neg, abs_mul, abs_of_pos hpos', abs_div, abs_mul,
      abs_two, abs_of_pos hrex] at e
    linarith
  have hre1 : (φ x).re ≤ 1 := (Complex.re_le_norm _).trans hn.le
  have h3 : 2 * |(φ x).im| ≤ 2 * |(φ x).im| / (φ x).re :=
    le_div_self (by positivity) hrex hre1
  nlinarith [mul_le_mul_of_nonneg_left h3 hpos'.le, mul_lt_mul_of_pos_right hxh ha]

/-- **The level is regular in all thin children.** -/
theorem exists_isRegularLevel_children [T2Space N] :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ Q, P.IsChildOfWidth φ ε Q → Q.IsRegularLevel z r := by
  obtain ⟨ε₀, hε₀, htr⟩ := hpos.exists_transverse_cutHeight hz hφ
  refine ⟨ε₀, hε₀, fun ε hε Q hQ => ⟨hpos.level.regular, fun x hx hzx => ?_⟩⟩
  obtain ⟨U, hU, hsub, heq⟩ := hQ.2.2.1
  have hxs : x ∈ Q.side := hx.ge
  have hev : (fun y => (Q.height y, z y)) =ᶠ[𝓝 x] fun y => (P.cutHeight φ ε y, z y) :=
    (hU.eventually_mem (hsub hxs)).mono fun y hy => congrArg (fun a => (a, z y)) (heq hy)
  rw [hev.mfderiv_eq]
  exact htr ε hε x (hQ.side_subset hxs).1.le (by rw [← heq (hsub hxs)]; exact hx) hzx

end IsLevelPosition

end Canon.Sutured.Piece

end
