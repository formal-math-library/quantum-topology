/-
A function on a glued manifold that is the signed distance to the seam.
-/
import Canon.Lemmas.Bordism.Boundary
import Canon.Lemmas.Bordism.SeamTopology
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SeamTriple
import Canon.Lemmas.Manifold.EmbeddedPushforward
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The distance to a seam

A manifold made of two pieces glued along a face has a smooth function that is the coordinate of the
two-sided collar near the face, negative on the first piece and positive on the second.

## Main definitions and results

* `Supplements.clampStep`: a smooth function that is the identity near `0` and constant far out.
* `Supplements.exists_seamFunction`: the function on the glued manifold.
* `Supplements.IsSidePair w₀ w₁`: two functions with no critical points where they are small,
  one of them being `2` at every point, such as the distances to two seams.
-/

open Set Function Filter Topology BordismB BordismPresentation.Signature
open Manifold (halfLineMk)
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

section Extend

variable {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H H' H'' : Type*}
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H''] {I : ModelWithCorners ℝ E H}
  {I' : ModelWithCorners ℝ E' H'} {I'' : ModelWithCorners ℝ E'' H''} {P W Z : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace W] [ChartedSpace H' W]
  [TopologicalSpace Z] [ChartedSpace H'' Z] {e : P → W} {f : P → Z} {g : W → Z}

/-- A map that is given along an injective local diffeomorphism `e` is smooth at the points `e p`
where it is smooth in `p`. -/
theorem contMDiffAt_extend_apply (he : Injective e) {p : P} (hp : IsLocalDiffeomorphAt I I' ∞ e p)
    (hf : ContMDiffAt I I'' ∞ f p) : ContMDiffAt I' I'' ∞ (extend e f g) (e p) := by
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (Manifold.extend_eventuallyEq_comp_localInverse he f g hp)
  refine ContMDiffAt.comp (e p) ?_ hp.localInverse_contMDiffAt
  rwa [hp.localInverse_left_inv hp.localInverse_mem_target]

omit [ChartedSpace H P] [ChartedSpace H' W] [TopologicalSpace Z] [ChartedSpace H'' Z]
  [TopologicalSpace P] in
/-- A map that is given along `e`, and by `g` elsewhere, is `g` off the closed set where the two
differ. -/
theorem extend_eventuallyEq (he : Injective e) {K : Set P} (hK : IsClosed (e '' K))
    (h : ∀ p ∉ K, f p = g (e p)) {w : W} (hw : w ∉ e '' K) : extend e f g =ᶠ[𝓝 w] g := by
  filter_upwards [hK.isOpen_compl.mem_nhds hw] with w' hw'
  by_cases h' : w' ∈ range e
  · obtain ⟨q, rfl⟩ := h'
    rw [he.extend_apply]
    exact h q fun hq => hw' ⟨q, hq, rfl⟩
  · exact extend_apply' _ _ _ h'

end Extend

section Step

/-- A smooth function that is the identity on `[-1/2, 1/2]`, `1` from `1` on and `-1` up to
`-1`. -/
def clampStep (t : ℝ) : ℝ :=
  t + (1 - t) * Real.smoothTransition (2 * t - 1) - (1 + t) * Real.smoothTransition (-2 * t - 1)

theorem contDiff_clampStep : ContDiff ℝ ∞ clampStep := by
  have h : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  unfold clampStep
  fun_prop

theorem clampStep_neg (t : ℝ) : clampStep (-t) = -clampStep t := by
  unfold clampStep
  ring_nf

theorem clampStep_of_abs_le {t : ℝ} (h : |t| ≤ 1 / 2) : clampStep t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold clampStep
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem clampStep_of_one_le {t : ℝ} (h : 1 ≤ t) : clampStep t = 1 := by
  unfold clampStep
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem clampStep_mem_Icc {t : ℝ} (h : 1 / 2 ≤ t) : clampStep t ∈ Icc (1 / 2) 1 := by
  rcases le_total 1 t with h1 | h1
  · rw [clampStep_of_one_le h1]
    norm_num
  · unfold clampStep
    rw [Real.smoothTransition.zero_of_nonpos (x := -2 * t - 1) (by linarith)]
    have h2 := Real.smoothTransition.nonneg (2 * t - 1)
    have h3 := Real.smoothTransition.le_one (2 * t - 1)
    constructor <;> nlinarith

/-- Every value of the function lies on the side of its argument. -/
theorem clampStep_cases (t : ℝ) : |t| < 1 / 2 ∧ clampStep t = t ∨
    1 / 2 ≤ t ∧ clampStep t ∈ Icc (1 / 2) 1 ∨ t ≤ -1 / 2 ∧ clampStep t ∈ Icc (-1) (-1 / 2) := by
  rcases lt_or_ge |t| (1 / 2) with h | h
  · exact .inl ⟨h, clampStep_of_abs_le h.le⟩
  · rcases le_abs'.1 h with h | h
    · have h1 := clampStep_mem_Icc (t := -t) (by linarith)
      rw [clampStep_neg] at h1
      exact .inr (.inr ⟨by linarith, by linarith [h1.2], by linarith [h1.1]⟩)
    · exact .inr (.inl ⟨h, clampStep_mem_Icc h⟩)

theorem abs_clampStep_le_one (t : ℝ) : |clampStep t| ≤ 1 := by
  rw [abs_le]
  rcases clampStep_cases t with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h']
    constructor <;> linarith [abs_lt.1 h]
  · constructor <;> linarith [h'.1, h'.2]
  · constructor <;> linarith [h'.1, h'.2]

theorem abs_lt_of_abs_clampStep_lt {t : ℝ} (h : |clampStep t| < 1 / 2) : |t| < 1 / 2 := by
  rw [abs_lt] at h
  rcases clampStep_cases t with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨-, h'⟩
  · exact h'
  · linarith [h'.1]
  · linarith [h'.2]

theorem clampStep_nonneg_iff {t : ℝ} : 0 ≤ clampStep t ↔ 0 ≤ t := by
  rcases clampStep_cases t with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]
  · constructor <;> intro <;> linarith [h'.1]
  · constructor <;> intro <;> linarith [h'.2]

theorem clampStep_eq_zero_iff {t : ℝ} : clampStep t = 0 ↔ t = 0 := by
  rcases clampStep_cases t with ⟨-, h⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h]
  · constructor <;> intro <;> linarith [h'.1]
  · constructor <;> intro <;> linarith [h'.2]

theorem hasDerivAt_clampStep_zero : HasDerivAt clampStep 1 0 := by
  refine (hasDerivAt_id (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (show (-1 / 2 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num)] with t ht
  exact clampStep_of_abs_le (abs_le.2 ⟨by linarith [ht.1], ht.2.le⟩)

end Step

/-- Two functions, one of which is `2` at every point, with values in `[-2, 2]` and with no critical
points with a value in `(-1, 1)`. -/
structure IsSidePair {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {K : Type*} [TopologicalSpace K] [ChartedSpace H K] (I : ModelWithCorners ℝ E H)
    (w₀ w₁ : K → ℝ) : Prop where
  contMDiff₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ w₀
  contMDiff₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ w₁
  abs_le₀ k : |w₀ k| ≤ 2
  abs_le₁ k : |w₁ k| ≤ 2
  eq_two k : w₀ k = 2 ∨ w₁ k = 2
  mfderiv_ne_zero₀ k : |w₀ k| < 1 → ∃ v, mfderiv I 𝓘(ℝ, ℝ) w₀ k v ≠ (0 : ℝ)
  mfderiv_ne_zero₁ k : |w₁ k| < 1 → ∃ v, mfderiv I 𝓘(ℝ, ℝ) w₁ k v ≠ (0 : ℝ)

section Seam

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace H' Y] [IsManifold J ∞ Y] [CompactSpace Y] {U : Type} [TopologicalSpace U]
  [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U] {V : Type} [TopologicalSpace V]
  [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V] {X : Type} [TopologicalSpace X]
  [ChartedSpace H X] [IsManifold I ∞ X] {cU : EuclideanHalfSpace 1 × Y → U}
  {cV : EuclideanHalfSpace 1 × Y → V} {oU : Manifold.Orientation I U}
  {oV : Manifold.Orientation I V} {oX : Manifold.Orientation I X} {u : U → X} {v : V → X}

/-- **The distance to a seam.**  A glued manifold has a smooth function that is the coordinate of
the two-sided collar, cut off at `-1` and `1`. -/
theorem exists_seamFunction (h : IsSeamGluing I J cU cV oU oV oX u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV) :
    ∃ f : X → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ p, f (seamBicollar cU cV u v p) = clampStep p.1) ∧ (∀ a ∉ range cU, f (u a) = -1) ∧
        ∀ b ∉ range cV, f (v b) = 1 := by
  classical
  have := h.t2Space
  have hi := injective_seamBicollar h hUi hVi
  have hd := isLocalDiffeomorph_seamBicollar h hU hUi hV hVi
  let g : X → ℝ := fun x => if x ∈ range v then 1 else -1
  have hleft : ∀ a, u a ∉ range (seamBicollar cU cV u v) → u a ∉ range v := by
    rintro a ha ⟨b, hb⟩
    obtain ⟨y, -, rfl⟩ := (h.2.2.1.2 a b).1 hb.symm
    exact ha ⟨(0, y), (seamBicollar_of_nonneg h le_rfl y).trans hb⟩
  have hnotU : ∀ a ∉ range cU, u a ∉ range (seamBicollar cU cV u v) := by
    rintro a ha ⟨⟨t, y⟩, ht⟩
    rcases le_total t 0 with h0 | h0
    · exact ha ⟨_, h.2.1.1 ((seamBicollar_of_nonpos_left cU cV u v h0 y).symm.trans ht)⟩
    · obtain ⟨z, hz, -⟩ := (h.2.2.1.2 a _).1 (ht.symm.trans (seamBicollar_of_nonneg h h0 y))
      exact ha ⟨_, hz.symm⟩
  have hnotV : ∀ b ∉ range cV, v b ∉ range (seamBicollar cU cV u v) := by
    rintro b hb ⟨⟨t, y⟩, ht⟩
    have h0 := (seamBicollar_mem_range_right_iff h hUi t y).1 ⟨b, ht.symm⟩
    exact hb ⟨_, h.2.1.2 ((seamBicollar_of_nonneg h h0 y).symm.trans ht)⟩
  have hK : IsClosed (seamBicollar cU cV u v '' (Icc (-1) 1 ×ˢ univ)) :=
    ((isCompact_Icc.prod isCompact_univ).image hd.contMDiff.continuous).isClosed
  have hg : ∀ p ∉ Icc (-1 : ℝ) 1 ×ˢ (univ : Set Y),
      clampStep p.1 = g (seamBicollar cU cV u v p) := by
    rintro ⟨t, y⟩ hp
    have hv := seamBicollar_mem_range_right_iff h hUi t y
    by_cases ht : 0 ≤ t
    · have h1 : 1 ≤ t := by
        by_contra! h1
        exact hp ⟨⟨by linarith, h1.le⟩, trivial⟩
      exact (clampStep_of_one_le h1).trans (if_pos (hv.2 ht)).symm
    · have h1 : 1 ≤ -t := by
        by_contra! h1
        exact hp ⟨⟨by linarith, by linarith⟩, trivial⟩
      have h2 := (clampStep_neg t).symm.trans (clampStep_of_one_le h1)
      exact (neg_eq_iff_eq_neg.1 h2).trans (if_neg (mt hv.1 ht)).symm
  refine ⟨extend (seamBicollar cU cV u v) (fun p => clampStep p.1) g, fun x => ?_,
    fun p => hi.extend_apply _ _ _, fun a ha => ?_, fun b hb => ?_⟩
  · by_cases hx : x ∈ range (seamBicollar cU cV u v)
    · obtain ⟨p, rfl⟩ := hx
      exact contMDiffAt_extend_apply hi (hd p)
        (contDiff_clampStep.contMDiff.comp contMDiff_fst).contMDiffAt
    · refine ContMDiffAt.congr_of_eventuallyEq ?_
        (extend_eventuallyEq hi hK hg fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩)
      rcases h.2.2.1.1.ge (mem_univ x) with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · refine (contMDiffAt_const (c := (-1 : ℝ))).congr_of_eventuallyEq ?_
        have ha : a ∉ cU '' {p | p.1.1 0 = 0} := by
          rintro ⟨⟨t, y⟩, ht, rfl⟩
          obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
          exact hleft _ hx ⟨_, ((h.2.2.1.2 _ _).2 ⟨y, rfl, rfl⟩).symm⟩
        have hc := h.2.2.2.2.2.2.1.1.isClosed_range.isOpen_compl.mem_nhds (x := a)
          fun ⟨y, hy⟩ => ha ⟨_, (halfLine_coord_eq_zero_iff _).2 rfl, hy⟩
        filter_upwards [h.image_left_mem_nhds ha hc] with _ ⟨a', ha', hx'⟩
        refine if_neg fun ⟨b, hb⟩ => ha' ?_
        obtain ⟨y, hy, -⟩ := (h.2.2.1.2 _ _).1 (hx'.trans hb.symm)
        exact ⟨y, hy.symm⟩
      · refine (contMDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
        have hb : b ∉ cV '' {p | p.1.1 0 = 0} := by
          rintro ⟨⟨t, y⟩, ht, rfl⟩
          obtain rfl : t = halfLineMk 0 := (halfLine_coord_eq_zero_iff t).1 ht
          exact hx ⟨(0, y), seamBicollar_of_nonneg h le_rfl y⟩
        filter_upwards [h.image_right_mem_nhds hb Filter.univ_mem] with _ ⟨b', _, hx'⟩
        exact if_pos ⟨b', hx'⟩
  · exact (extend_apply' _ _ _ (hnotU a ha)).trans (if_neg (hleft a (hnotU a ha)))
  · exact (extend_apply' _ _ _ (hnotV b hb)).trans (if_pos ⟨b, rfl⟩)

end Seam

end Supplements

end
