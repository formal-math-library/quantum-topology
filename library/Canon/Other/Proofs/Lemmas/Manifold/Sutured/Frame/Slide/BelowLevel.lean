import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The levels of a finger squeezed

A change of the height coordinate of a finger chart puts a given level low and the next one high,
so that the scale of a tube at that level fits between them.

## Main results

* `Canon.Sutured.Frame.IsFingerChart.exists_belowNext`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {O : Set N} {P : Piece N} {F : Frame O P} {φ : N → ℂ}

/-- An increasing diffeomorphism of the line that fixes `0` and takes `T` to `T / 8`, the heights
from `b` on above `1 / 4` and `[-1, 1]` over itself. -/
private theorem exists_squeezedLine {T b : ℝ} (hT : 0 < T) (hTb : T < b) (hb : b ≤ 1 / 2) :
    ∃ g : ℝ ≃ₜ ℝ, ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ g.symm ∧ StrictMono g ∧ g 0 = 0 ∧
      (∀ x, 0 < deriv g x) ∧ g (-1) ≤ -1 ∧ 1 ≤ g 1 ∧
      (∀ x ∈ Icc 0 T, g x = x / 8) ∧ ∀ x ∈ Icc b (1 / 2), g x = x / 8 + 1 / 4 := by
  set G : ℝ → ℝ := fun x =>
    smoothTransition ((x - T) / (b - T)) / 4 + smoothTransition (2 * x - 1) -
      smoothTransition (-2 * x - 1)
  have hG : ContDiff ℝ ∞ G := ((smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).div_const _).add
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)) |>.sub
    (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  have hGm : Monotone G := fun x y hxy => by
    have h1 := smoothTransition.monotone
      (show (x - T) / (b - T) ≤ (y - T) / (b - T) by gcongr)
    have h2 := smoothTransition.monotone (show 2 * x - 1 ≤ 2 * y - 1 by linarith)
    have h3 := smoothTransition.monotone (show -2 * y - 1 ≤ -2 * x - 1 by linarith)
    simp only [G]
    linarith
  have hGb : ∀ x, |G x| ≤ 2 := fun x => by
    simp only [G, abs_le]
    constructor <;> linarith [smoothTransition.nonneg ((x - T) / (b - T)),
      smoothTransition.le_one ((x - T) / (b - T)), smoothTransition.nonneg (2 * x - 1),
      smoothTransition.le_one (2 * x - 1), smoothTransition.nonneg (-2 * x - 1),
      smoothTransition.le_one (-2 * x - 1)]
  set g : ℝ → ℝ := fun x => x / 8 + G x
  have hg : ContDiff ℝ ∞ g := (contDiff_id.div_const _).add hG
  have hd : ∀ x, 0 < deriv g x := fun x => by
    have hGx : HasDerivAt G (deriv G x) x := (hG.differentiable (by simp) x).hasDerivAt
    rw [show deriv g x = 1 / 8 + deriv G x from
      (((hasDerivAt_id' x).div_const 8).add hGx).deriv]
    linarith [hGm.deriv_nonneg (x := x)]
  have hm : StrictMono g := strictMono_of_deriv_pos hd
  have hsurj : Surjective g := fun y => by
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show 8 * (y - 2) ≤ 8 * (y + 2) by linarith)
      hg.continuous.continuousOn (show y ∈ Icc (g (8 * (y - 2))) (g (8 * (y + 2))) by
        constructor <;> simp only [g] <;>
          linarith [abs_le.1 (hGb (8 * (y - 2))), abs_le.1 (hGb (8 * (y + 2)))])
    exact ⟨x, hx⟩
  let H : ℝ ≃ₜ ℝ := (StrictMono.orderIsoOfSurjective g hm hsurj).toHomeomorph
  have hH : ∀ x, H x = g x := fun _ => rfl
  have hHd : ∀ x, HasDerivAt H (deriv g x) x := fun x => (hg.differentiable (by simp) x).hasDerivAt
  have hlo : ∀ x ≤ T, smoothTransition ((x - T) / (b - T)) = 0 := fun x hx =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hhi : ∀ x, b ≤ x → smoothTransition ((x - T) / (b - T)) = 1 := fun x hx =>
    smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have hmid : ∀ x ∈ Icc (0 : ℝ) (1 / 2), G x = smoothTransition ((x - T) / (b - T)) / 4 :=
    fun x hx => by
    simp [G, smoothTransition.zero_of_nonpos (show 2 * x - 1 ≤ 0 by linarith [hx.2]),
      smoothTransition.zero_of_nonpos (show -(2 * x) - 1 ≤ 0 by linarith [hx.1])]
  refine ⟨H, hg, H.contDiff_symm_deriv (f' := deriv g) (fun x => (hd x).ne') hHd hg, hm, ?_, hd,
    ?_, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH]
    simp only [g, hmid 0 ⟨le_rfl, by norm_num⟩, hlo 0 hT.le]
    norm_num
  · rw [hH]
    simp only [g, G, hlo (-1) (by linarith),
      smoothTransition.zero_of_nonpos (show 2 * (-1 : ℝ) - 1 ≤ 0 by norm_num),
      smoothTransition.one_of_one_le (show 1 ≤ -2 * (-1 : ℝ) - 1 by norm_num)]
    norm_num
  · rw [hH]
    simp only [g, G, hhi 1 (by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * (1 : ℝ) - 1 by norm_num),
      smoothTransition.zero_of_nonpos (show -2 * (1 : ℝ) - 1 ≤ 0 by norm_num)]
    norm_num
  · rw [hH]
    simp [g, hmid x ⟨hx.1, by linarith [hx.2]⟩, hlo x hx.2]
  · rw [hH]
    simp [g, hmid x ⟨by linarith [hx.1], hx.2⟩, hhi x hx.1]

/-- **The levels of a finger squeezed**: the level of `T` is below `1 / 16` and any higher one
above `1 / 4`, at the same points. -/
theorem Frame.IsFingerChart.exists_belowNext {i : Fin F.card} {M : Finset ℂ} {Lv : Finset ℝ}
    {e : OpenPartialHomeomorph (ℂ × ℝ) N} (he : F.IsFingerChart φ i M Lv e) {T : ℝ}
    (hT : T ∈ Lv) :
    ∃ (Lv' : Finset ℝ) (T' c : ℝ) (e' : OpenPartialHomeomorph (ℂ × ℝ) N),
      F.IsFingerChart φ i M Lv' e' ∧ T' ∈ Lv' ∧ T' < c ∧ c < 1 ∧ T' / c < 1 / 2 ∧
      (∀ l ∈ Lv', l ≤ c → l ≤ T') ∧ (∀ w, e' (w, T') = e (w, T)) ∧
      (∀ w, e' (w, 0) = e (w, 0)) ∧
      ∀ y ∈ Ioc T' c, ∃ x ∈ Ioc T 1, (∀ l ∈ Lv, l ≤ x → l ≤ T) ∧ ∀ w, e' (w, y) = e (w, x) := by
  classical
  obtain ⟨hT0, hT2⟩ : 0 < T ∧ T < 1 / 2 := he.levels hT
  obtain ⟨b, hTb, hb, hnext⟩ : ∃ b, T < b ∧ b ≤ 1 / 2 ∧ ∀ l ∈ Lv, T < l → b ≤ l := by
    rcases (Lv.filter (T < ·)).eq_empty_or_nonempty with h | h
    · exact ⟨1 / 2, hT2, le_rfl, fun l hl hlT => absurd hlT fun hlT =>
        Finset.notMem_empty l (h ▸ Finset.mem_filter.2 ⟨hl, hlT⟩)⟩
    · obtain ⟨hm, hmT⟩ := Finset.mem_filter.1 ((Lv.filter (T < ·)).min'_mem h)
      exact ⟨_, hmT, (he.levels hm).2.le, fun l hl hlT =>
        Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hl, hlT⟩)⟩
  obtain ⟨g, hg, hgs, hm, hg0, hd, hg1, hg1', hlow, hhigh⟩ := exists_squeezedLine hT0 hTb hb
  set e' := ((Homeomorph.refl ℂ).prodCongr g).symm.transOpenPartialHomeomorph e
  have heq : ∀ w x, e' (w, g x) = e (w, x) := fun w x => by simp [e']
  have hsrc : ∀ q : ℂ × ℝ, (q.1, g q.2) ∈ e'.source ↔ q ∈ e.source := fun q => by simp [e']
  have hpre : ∀ p : ℂ × ℝ, ∃ x, g x = p.2 ∧ (0 < x ↔ 0 < p.2) ∧ (x = 0 ↔ p.2 = 0) ∧
      (p ∈ fingerBox → (p.1, x) ∈ fingerBox) ∧ (0 ≤ p.2 → 0 ≤ x) := fun p => by
    obtain ⟨x, hx⟩ := g.surjective p.2
    refine ⟨x, hx, ?_, ?_, fun h => ⟨h.1, abs_le.2 ⟨?_, ?_⟩⟩, fun h => ?_⟩
    · rw [← hx, ← hm.lt_iff_lt (a := 0), hg0]
    · rw [← hx, ← hm.injective.eq_iff (b := 0), hg0]
    · exact hm.le_iff_le.1 (by rw [hx]; linarith [(abs_le.1 h.2).1])
    · exact hm.le_iff_le.1 (by rw [hx]; linarith [(abs_le.1 h.2).2])
    · exact hm.le_iff_le.1 (by rw [hx, hg0]; exact h)
  have hlev : ∀ l ∈ Lv, (l ≤ T ∧ g l = l / 8) ∨ (b ≤ l ∧ g l = l / 8 + 1 / 4) := fun l hl => by
    obtain ⟨hl0, hl2⟩ := he.levels hl
    rcases le_or_gt l T with h | h
    · exact .inl ⟨h, hlow l ⟨hl0.le, h⟩⟩
    · exact .inr ⟨hnext l hl h, hhigh l ⟨hnext l hl h, hl2.le⟩⟩
  have himage : ∀ q ∈ fingerBox, |g q.2| ≤ 1 →
      e q ∈ e' '' fingerBox := fun q hq hg => ⟨(q.1, g q.2), ⟨hq.1, hg⟩, heq q.1 q.2⟩
  have hmem : ∀ p ∈ fingerBox, 0 ≤ p.2 → ∃ x, g x = p.2 ∧ (p.1, x) ∈ fingerBox ∧ 0 ≤ x ∧
      e' p = e (p.1, x) := fun p hp h0 => by
    obtain ⟨x, hx, -, -, hb, hn⟩ := hpre p
    exact ⟨x, hx, hb hp, hn h0, by rw [← heq, hx]⟩
  have hT' : g T = T / 8 := hlow T ⟨hT0.le, le_rfl⟩
  refine ⟨Lv.image g, g T, 1 / 4, e', ⟨⟨?_, ?_, ?_, ?_⟩, fun p hp => ?_, he.norm_ray, ?_,
    fun p hp h0 => ?_, fun j hj p hp h0 => ?_, fun x h0 hc => ?_, fun x h0 hc h1 => ?_,
    fun p hp h0 => ?_, fun p hp q hq hp1 hq1 hpL hqL h => ?_, ?_, fun p hp h0 => ?_,
    fun p hp h0 => ?_⟩, Finset.mem_image_of_mem g hT, ?_, by norm_num, ?_, fun l hl hlc => ?_,
    fun w => heq w T, fun w => by simpa only [hg0] using heq w 0, fun y hy => ?_⟩
  · exact he.isLevelChart.contMDiffOn.comp
      (contDiff_fst.prodMk (hgs.comp contDiff_snd)).contMDiff.contMDiffOn fun p hp => hp
  · exact ((contDiff_fst.prodMk (hg.comp contDiff_snd)).contMDiff.comp_contMDiffOn
      he.isLevelChart.contMDiffOn_symm :)
  · intro p hp
    obtain ⟨x, hx, hpos, -⟩ := hpre p
    rw [show p = (p.1, g x) from Prod.ext rfl hx.symm] at hp ⊢
    rw [heq, he.isLevelChart.pos_iff _ ((hsrc (p.1, x)).1 hp)]
    exact hx.symm ▸ hpos
  · intro p hp
    obtain ⟨x, hx, -, hzero, -⟩ := hpre p
    rw [show p = (p.1, g x) from Prod.ext rfl hx.symm] at hp ⊢
    rw [heq, he.isLevelChart.eq_zero_iff _ ((hsrc (p.1, x)).1 hp)]
    exact hx.symm ▸ hzero
  · obtain ⟨x, hx, -, -, hb, -⟩ := hpre p
    rw [show p = (p.1, g x) from Prod.ext rfl hx.symm]
    exact (hsrc (p.1, x)).2 (he.box_subset (hb hp))
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨hk0, hk2⟩ := he.levels hk
    rcases hlev k hk with ⟨h, hk'⟩ | ⟨h, hk'⟩ <;> rw [hk'] <;> constructor <;> linarith
  · obtain ⟨x, -, hbx, hx0, hex⟩ := hmem p hp h0
    rw [hex]
    exact he.core_iff _ hbx hx0
  · obtain ⟨x, -, hbx, hx0, hex⟩ := hmem p hp h0
    rw [hex]
    exact he.core_neg j hj _ hbx hx0
  · obtain ⟨q, hq, rfl⟩ := he.mouth_subset x h0 hc
    exact himage q hq (by
      simp [(he.isLevelChart.eq_zero_iff q (he.box_subset hq)).1 h0, hg0])
  · obtain ⟨q, hq, rfl⟩ := he.sections_subset x h0 hc h1
    have hq0 : 0 ≤ q.2 := h0.lt_or_eq.elim
      (fun h => ((he.isLevelChart.pos_iff q (he.box_subset hq)).1 h).le)
      fun h => ((he.isLevelChart.eq_zero_iff q (he.box_subset hq)).1 h.symm).ge
    obtain ⟨hk0, hk2⟩ := he.levels ((he.sheet_iff q hq hq0).1 h1)
    refine himage q hq ?_
    rcases hlev _ ((he.sheet_iff q hq hq0).1 h1) with ⟨h, hk'⟩ | ⟨h, hk'⟩ <;>
      rw [hk', abs_of_nonneg (by linarith)] <;> linarith
  · obtain ⟨x, hx, hbx, hx0, hex⟩ := hmem p hp h0
    rw [hex, he.sheet_iff _ hbx hx0, ← hx]
    exact (hm.injective.mem_finset_image).symm
  · obtain ⟨k, hk, hkp⟩ := Finset.mem_image.1 hpL
    obtain ⟨k', hk', hkq⟩ := Finset.mem_image.1 hqL
    have hkb : ∀ {k} (r : ℂ × ℝ), k ∈ Lv → r ∈ fingerBox → (r.1, k) ∈ fingerBox := fun r hk hr =>
      ⟨hr.1, by rw [abs_of_pos (he.levels hk).1]; linarith [(he.levels hk).2]⟩
    rw [show p = (p.1, g k) from Prod.ext rfl hkp.symm,
      show q = (q.1, g k') from Prod.ext rfl hkq.symm, heq, heq] at h
    rw [← hkp, ← hkq]
    exact congrArg g (he.height_inj _ (hkb p hk hp) _ (hkb q hk' hq) hp1 hq1 hk hk' h)
  · obtain ⟨s, hs⟩ := he.climbs
    refine ⟨fun y => s (g.symm y), fun p hp hpL => ?_⟩
    obtain ⟨k, hk, hkp⟩ := Finset.mem_image.1 hpL
    have hbk : (p.1, k) ∈ fingerBox :=
      ⟨hp.1, by rw [abs_of_pos (he.levels hk).1]; linarith [(he.levels hk).2]⟩
    have hsk := hs _ hbk hk
    rw [← hkp]
    simp only [g.symm_apply_apply]
    set u := fun x => (φ (e (p.1, x))).im
    have hu : HasDerivAt u (deriv u k) k := (differentiableAt_of_deriv_ne_zero
      (right_ne_zero_of_mul hsk.ne')).hasDerivAt
    have hgk : HasDerivAt g.symm (deriv g k)⁻¹ (g k) := HasDerivAt.of_local_left_inverse
      g.symm.continuous.continuousAt
      (by rw [g.symm_apply_apply]; exact (hg.differentiable (by simp) k).hasDerivAt) (hd k).ne'
      (Eventually.of_forall g.apply_symm_apply)
    have hfun : (fun y => (φ (e' (p.1, y))).im) = u ∘ g.symm := funext fun y => by
      conv_lhs => rw [← g.apply_symm_apply y]
      rw [heq]
      rfl
    rw [hfun, (HasDerivAt.comp_of_eq (g k) hu hgk (g.symm_apply_apply k).symm).deriv, ← mul_assoc]
    exact mul_pos hsk (inv_pos.2 (hd k))
  · obtain ⟨x, -, hbx, hx0, hex⟩ := hmem p hp h0
    rw [hex]
    exact he.disc_iff _ hbx hx0
  · obtain ⟨x, hx, -, hzero, hb, -⟩ := hpre p
    rw [show e' p = e (p.1, x) by rw [← heq, hx]]
    exact he.off_sutures _ (hb hp) (hzero.2 h0)
  · rw [hT']; linarith
  · rw [hT']; linarith
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    rcases hlev k hk with ⟨h, -⟩ | ⟨h, hk'⟩
    · exact hm.monotone h
    · linarith [(he.levels hk).1]
  · obtain ⟨x, hx⟩ := g.surjective y
    subst hx
    have hxT : T < x := hm.lt_iff_lt.1 hy.1
    have hxb : x < b := hm.lt_iff_lt.1 (hy.2.trans_lt (by
      rw [hhigh b ⟨le_rfl, hb⟩]; linarith))
    exact ⟨x, ⟨hxT, by linarith⟩, fun l hl hlx => not_lt.1 fun h =>
      (hnext l hl h).not_gt (hlx.trans_lt hxb), fun w => heq w x⟩

end Canon.Sutured

end
