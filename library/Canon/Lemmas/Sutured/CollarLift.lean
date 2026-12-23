/-
Motions of the boundary of a sutured manifold along the collars of its annuli.
-/
import Canon.Lemmas.Sutured.CornerCoordinates
import Mathlib.Topology.Order.ProjIcc

/-!
# Motions along the collars

A map of the line that is the identity far out moves the boundary of a sutured manifold along the
collars of its annuli, the same in each.  We need the tents `shiftPos a`, which move the edge
`t = 1` to `1 + a`, and the inverse of the rise of the height across an annulus.

## Main definitions

* `Sutured.SuturedManifold.collarLift γ g`, `Sutured.SuturedManifold.collarValue γ g c`
* `Sutured.shiftPos a`, `Sutured.unshiftPos a`, `Sutured.riseInv`
-/

open scoped Manifold ContDiff
open Set Filter Function
open Topology

noncomputable section

namespace Sutured

/-! ### The line -/

/-- The tent motion that carries `1` to `1 + a` and rests for `|t - 1| ≥ 6`. -/
def shiftPos (a t : ℝ) : ℝ := t + a * max 0 (1 - |t - 1| / 6)

/-- The motion inverse to `shiftPos a`. -/
def unshiftPos (a s : ℝ) : ℝ := s - a * max 0 (min ((s + 5) / (6 + a)) ((7 - s) / (6 - a)))

theorem continuous_shiftPos : Continuous fun p : ℝ × ℝ => shiftPos p.1 p.2 := by
  unfold shiftPos
  fun_prop

theorem shiftPos_one (a : ℝ) : shiftPos a 1 = 1 + a := by simp [shiftPos]

theorem shiftPos_zero (t : ℝ) : shiftPos 0 t = t := by simp [shiftPos]

theorem shiftPos_of_le {a t : ℝ} (h : 7 ≤ |t|) : shiftPos a t = t := by
  have h1 : 6 ≤ |t - 1| := by
    rcases le_abs.1 h with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _)
  rw [shiftPos, max_eq_left (by linarith), mul_zero, add_zero]

theorem unshiftPos_of_le {a s : ℝ} (ha : 0 ≤ a) (ha' : a < 6) (h : 7 ≤ |s|) :
    unshiftPos a s = s := by
  rw [unshiftPos, max_eq_left, mul_zero, sub_zero]
  rcases le_abs.1 h with h | h
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem continuousOn_unshiftPos :
    ContinuousOn (fun p : ℝ × ℝ => unshiftPos p.1 p.2) (Ioo (-6) 6 ×ˢ univ) := by
  unfold unshiftPos
  refine continuousOn_snd.sub (continuousOn_fst.mul
    ((continuous_const.max continuous_id).comp_continuousOn (continuous_min.comp_continuousOn
      (((continuousOn_snd.add continuousOn_const).div (continuousOn_const.add continuousOn_fst)
        fun p hp => ?_).prodMk ((continuousOn_const.sub continuousOn_snd).div
          (continuousOn_const.sub continuousOn_fst) fun p hp => ?_)))))
  · exact ne_of_gt (show (0 : ℝ) < 6 + p.1 by linarith [hp.1.1])
  · exact ne_of_gt (show (0 : ℝ) < 6 - p.1 by linarith [hp.1.2])

theorem unshiftPos_shiftPos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 6) (t : ℝ) :
    unshiftPos a (shiftPos a t) = t := by
  have h6 : (0 : ℝ) < 6 + a := by linarith
  have h6' : (0 : ℝ) < 6 - a := by linarith
  rcases le_or_gt 6 |t - 1| with h | h
  · have hs : shiftPos a t = t := by rw [shiftPos, max_eq_left (by linarith), mul_zero, add_zero]
    rw [hs, unshiftPos, max_eq_left, mul_zero, sub_zero]
    rcases le_abs.1 h with h | h
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h6'.le)
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h6.le)
  · obtain ⟨h1, h2⟩ := abs_lt.1 h
    have hw : 0 < 1 - |t - 1| / 6 := by linarith
    rcases le_or_gt 1 t with ht | ht
    · have hs : shiftPos a t = t + a * (1 - (t - 1) / 6) := by
        rw [shiftPos, max_eq_right hw.le, abs_of_nonneg (by linarith)]
      have e : (7 - shiftPos a t) / (6 - a) = 1 - (t - 1) / 6 := by
        rw [hs, div_eq_iff h6'.ne']
        ring
      have hle : (7 - shiftPos a t) / (6 - a) ≤ (shiftPos a t + 5) / (6 + a) := by
        rw [e, le_div_iff₀ h6, hs]
        nlinarith
      rw [unshiftPos, min_eq_right hle, e, max_eq_right (by linarith), hs]
      ring
    · have hs : shiftPos a t = t + a * (1 + (t - 1) / 6) := by
        rw [shiftPos, max_eq_right hw.le, abs_of_neg (by linarith)]
        ring
      have e : (shiftPos a t + 5) / (6 + a) = 1 + (t - 1) / 6 := by
        rw [hs, div_eq_iff h6.ne']
        ring
      have hle : (shiftPos a t + 5) / (6 + a) ≤ (7 - shiftPos a t) / (6 - a) := by
        rw [e, le_div_iff₀ h6', hs]
        nlinarith
      rw [unshiftPos, min_eq_left hle, e, max_eq_right (by linarith), hs]
      ring

theorem shiftPos_unshiftPos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 6) (s : ℝ) :
    shiftPos a (unshiftPos a s) = s := by
  have hc : Continuous (shiftPos a) :=
    continuous_shiftPos.comp (continuous_const.prodMk continuous_id)
  obtain ⟨t, ht⟩ : ∃ t, shiftPos a t = s := by
    rcases le_or_gt 7 |s| with h | h
    · exact ⟨s, shiftPos_of_le h⟩
    · obtain ⟨h1, h2⟩ := abs_lt.1 h
      obtain ⟨t, -, ht⟩ := intermediate_value_Icc (a := (-7 : ℝ)) (b := 7) (by norm_num)
        hc.continuousOn (show s ∈ Icc (shiftPos a (-7)) (shiftPos a 7) by
          rw [shiftPos_of_le (by norm_num), shiftPos_of_le (by norm_num)]
          exact ⟨h1.le, h2.le⟩)
      exact ⟨t, ht⟩
  rw [← ht, unshiftPos_shiftPos ha ha']

theorem strictMono_shiftPos {a : ℝ} (ha : 0 ≤ a) (ha' : a < 6) : StrictMono (shiftPos a) := by
  intro s t hst
  have hlip : max 0 (1 - |s - 1| / 6) - max 0 (1 - |t - 1| / 6) ≤ (t - s) / 6 := by
    have h := abs_max_sub_max_le_abs (1 - |s - 1| / 6) (1 - |t - 1| / 6) 0
    rw [max_comm 0, max_comm 0]
    refine (le_abs_self _).trans (h.trans ?_)
    rw [show 1 - |s - 1| / 6 - (1 - |t - 1| / 6) = (|t - 1| - |s - 1|) / 6 by ring, abs_div,
      abs_of_pos (show (0 : ℝ) < 6 by norm_num)]
    refine div_le_div_of_nonneg_right ((abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_) (by norm_num)
    rw [show t - 1 - (s - 1) = t - s by ring, abs_of_pos (sub_pos.2 hst)]
  have := mul_le_mul_of_nonneg_left hlip ha
  simp only [shiftPos]
  nlinarith

theorem one_add_le_shiftPos_iff {a t : ℝ} (ha : 0 ≤ a) (ha' : a < 6) :
    1 + a ≤ shiftPos a t ↔ 1 ≤ t := by
  rw [← shiftPos_one a]
  exact (strictMono_shiftPos ha ha').le_iff_le

theorem one_le_unshiftPos_iff {a s : ℝ} (ha : 0 ≤ a) (ha' : a < 6) :
    1 ≤ unshiftPos a s ↔ 1 + a ≤ s := by
  rw [← one_add_le_shiftPos_iff ha ha', shiftPos_unshiftPos ha ha']

/-- The rise of the height across an annulus as a homeomorphism of the interval. -/
theorem exists_riseHomeomorph :
    ∃ φ : Icc (-1 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1, ∀ t, (φ t : ℝ) = Profile.rise t := by
  let φ : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1 := fun t =>
    ⟨Profile.rise t, abs_le.1 (Profile.abs_rise_le _)⟩
  have hc : Continuous φ :=
    (Profile.contDiff_rise.continuous.comp continuous_subtype_val).subtype_mk _
  have hb : Bijective φ := by
    refine ⟨fun s t h => Subtype.ext (strictMonoOn_rise.injOn s.2 t.2
      (congrArg Subtype.val h)), fun u => ?_⟩
    obtain ⟨t, ht, htu⟩ := intermediate_value_Icc (a := (-1 : ℝ)) (b := 1) (by norm_num)
      Profile.contDiff_rise.continuous.continuousOn (show (u : ℝ) ∈
        Icc (Profile.rise (-1)) (Profile.rise 1) by
        rw [Profile.rise_of_le le_rfl, Profile.rise_of_ge le_rfl]
        exact u.2)
    exact ⟨⟨t, ht⟩, Subtype.ext htu⟩
  exact ⟨(show Continuous (Equiv.ofBijective φ hb) from hc).homeoOfEquivCompactToT2, fun _ => rfl⟩

/-- The position across an annulus with a given height. -/
def riseInv (c : ℝ) : ℝ :=
  (exists_riseHomeomorph.choose.symm (projIcc (-1) 1 (by norm_num) c) : ℝ)

theorem continuous_riseInv : Continuous riseInv :=
  continuous_subtype_val.comp
    ((exists_riseHomeomorph.choose.symm.continuous).comp continuous_projIcc)

theorem riseInv_mem (c : ℝ) : riseInv c ∈ Icc (-1 : ℝ) 1 := Subtype.prop _

theorem rise_riseInv {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : Profile.rise (riseInv c) = c := by
  rw [riseInv, ← exists_riseHomeomorph.choose_spec, Homeomorph.apply_symm_apply,
    projIcc_of_mem _ hc]

theorem riseInv_rise {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : riseInv (Profile.rise t) = t :=
  strictMonoOn_rise.injOn (riseInv_mem _) ht
    (rise_riseInv (abs_le.1 (Profile.abs_rise_le t)))

theorem strictMonoOn_riseInv : StrictMonoOn riseInv (Icc (-1) 1) := fun c hc d hd h => by
  by_contra h'
  have := strictMonoOn_rise.monotoneOn (riseInv_mem d) (riseInv_mem c) (not_lt.1 h')
  rw [rise_riseInv hc, rise_riseInv hd] at this
  linarith

theorem riseInv_one : riseInv 1 = 1 := by
  conv_lhs => rw [← Profile.rise_of_ge (t := 1) le_rfl]
  exact riseInv_rise ⟨by norm_num, le_rfl⟩

theorem riseInv_neg_one : riseInv (-1) = -1 := by
  conv_lhs => rw [← Profile.rise_of_le (t := -1) le_rfl]
  exact riseInv_rise ⟨le_rfl, by norm_num⟩

/-! ### The boundary -/

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]
  {o : Manifold.Orientation (𝓡∂ 3) M} (γ : SuturedManifold o)

namespace SuturedManifold

open Classical in
/-- A motion of the line applied in every collar, the identity off them. -/
def collarLift (g : ℝ → ℝ) (y : (𝓡∂ 3).boundary M) : (𝓡∂ 3).boundary M :=
  if h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y then
    γ.collarToBoundary h.choose (h.choose_spec.choose.1, g h.choose_spec.choose.2)
  else y

open Classical in
/-- A function of the collar position, with the value `c` off the collars. -/
def collarValue (g : ℝ → ℝ) (c : ℝ) (y : (𝓡∂ 3).boundary M) : ℝ :=
  if h : ∃ (i : Fin γ.numAnnuli) (p : Circle × ℝ), γ.collarToBoundary i p = y then
    g h.choose_spec.choose.2
  else c

theorem collarLift_apply (g : ℝ → ℝ) (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.collarLift g (γ.collarToBoundary i (z, t)) = γ.collarToBoundary i (z, g t) := by
  have h : ∃ (j : Fin γ.numAnnuli) (q : Circle × ℝ),
      γ.collarToBoundary j q = γ.collarToBoundary i (z, t) := ⟨i, (z, t), rfl⟩
  obtain ⟨hj, hp⟩ := γ.eq_of_collarToBoundary_eq h.choose_spec.choose_spec
  rw [collarLift, dif_pos h, hp]
  exact congrArg (fun j => γ.collarToBoundary j (z, g t)) hj

theorem collarValue_apply (g : ℝ → ℝ) (c : ℝ) (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.collarValue g c (γ.collarToBoundary i (z, t)) = g t := by
  have h : ∃ (j : Fin γ.numAnnuli) (q : Circle × ℝ),
      γ.collarToBoundary j q = γ.collarToBoundary i (z, t) := ⟨i, (z, t), rfl⟩
  rw [collarValue, dif_pos h, (γ.eq_of_collarToBoundary_eq h.choose_spec.choose_spec).2]

theorem collarLift_of_notMem (g : ℝ → ℝ) {y : (𝓡∂ 3).boundary M}
    (h : ∀ i, y ∉ range (γ.collarToBoundary i)) : γ.collarLift g y = y :=
  dif_neg fun ⟨i, p, hp⟩ => h i ⟨p, hp⟩

theorem collarValue_of_notMem (g : ℝ → ℝ) (c : ℝ) {y : (𝓡∂ 3).boundary M}
    (h : ∀ i, y ∉ range (γ.collarToBoundary i)) : γ.collarValue g c y = c :=
  dif_neg fun ⟨i, p, hp⟩ => h i ⟨p, hp⟩

theorem collarLift_collarLift (g h : ℝ → ℝ) (y : (𝓡∂ 3).boundary M) :
    γ.collarLift g (γ.collarLift h y) = γ.collarLift (fun t => g (h t)) y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    simp only [collarLift_apply]
  · push Not at hy
    rw [γ.collarLift_of_notMem h hy, γ.collarLift_of_notMem g hy, γ.collarLift_of_notMem _ hy]

theorem collarLift_congr {g h : ℝ → ℝ} {y : (𝓡∂ 3).boundary M}
    (hgh : ∀ i z t, γ.collarToBoundary i (z, t) = y → g t = h t) :
    γ.collarLift g y = γ.collarLift h y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [collarLift_apply, collarLift_apply, hgh i z t rfl]
  · push Not at hy
    rw [γ.collarLift_of_notMem h hy, γ.collarLift_of_notMem g hy]

theorem collarLift_eq_self {g : ℝ → ℝ} {y : (𝓡∂ 3).boundary M}
    (hg : ∀ i z t, γ.collarToBoundary i (z, t) = y → g t = t) : γ.collarLift g y = y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [collarLift_apply, hg i z t rfl]
  · push Not at hy
    exact γ.collarLift_of_notMem g hy

/-- The parametrisations of the collars in the boundary are open embeddings. -/
theorem isOpenEmbedding_collarToBoundary (i : Fin γ.numAnnuli) :
    IsOpenEmbedding (γ.collarToBoundary i) :=
  (γ.isLocalDiffeomorph_collarToBoundary i).isLocalHomeomorph.isOpenEmbedding_of_injective
    (γ.injective_collarToBoundary i)

/-- The part `|t| ≤ K` of the collars is closed. -/
theorem isClosed_collarPart (K : ℝ) :
    IsClosed (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-K) K)) :=
  isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod isCompact_Icc).image
    (γ.contMDiff_collarToBoundary i).continuous).isClosed

theorem continuous_collarLift {Y : Type*} [TopologicalSpace Y] {G : Y → ℝ → ℝ}
    (hG : Continuous (uncurry G)) {K : ℝ} (hK : ∀ u t, K ≤ |t| → G u t = t) :
    Continuous fun p : Y × (𝓡∂ 3).boundary M => γ.collarLift (G p.1) p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨u, y⟩ => ?_
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    refine ((IsOpenEmbedding.id.prodMap
      (γ.isOpenEmbedding_collarToBoundary i)).continuousAt_iff (x := (u, (z, t)))).1 ?_
    refine (show Continuous fun q : Y × Circle × ℝ => γ.collarLift (G q.1)
      (γ.collarToBoundary i q.2) from ?_).continuousAt
    refine ((γ.contMDiff_collarToBoundary i).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk
        (hG.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))).congr ?_
    intro q
    exact (γ.collarLift_apply _ _ _ _).symm
  · refine continuousAt_snd.congr ?_
    have hmem : y ∈ (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-K) K))ᶜ := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hy ⟨i, p, hp⟩
    filter_upwards [(γ.isClosed_collarPart K).isOpen_compl.preimage continuous_snd |>.mem_nhds
      hmem] with q hq
    refine (γ.collarLift_eq_self fun i z t h => hK _ _ ?_).symm
    by_contra ht
    obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 ht)
    exact hq (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, h1.le, h2.le⟩, h⟩)

theorem continuous_collarValue {g : ℝ → ℝ} (hg : Continuous g) {c K : ℝ}
    (hK : ∀ t, K ≤ |t| → g t = c) : Continuous (γ.collarValue g c) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [← (γ.isOpenEmbedding_collarToBoundary i).continuousAt_iff]
    exact ((hg.comp continuous_snd).congr fun q =>
      (γ.collarValue_apply g c i q.1 q.2).symm).continuousAt
  · refine continuousAt_const.congr (f := fun _ => c) ?_
    have hmem : y ∈ (⋃ i, γ.collarToBoundary i '' (univ ×ˢ Icc (-K) K))ᶜ := fun h => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h
      exact hy ⟨i, p, hp⟩
    filter_upwards [(γ.isClosed_collarPart K).isOpen_compl.mem_nhds hmem] with q hq
    by_cases hq' : ∃ i, q ∈ range (γ.collarToBoundary i)
    · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hq'
      rw [collarValue_apply, hK]
      by_contra ht
      obtain ⟨h1, h2⟩ := abs_lt.1 (not_le.1 ht)
      exact hq (mem_iUnion.2 ⟨i, (z, t), ⟨mem_univ _, h1.le, h2.le⟩, rfl⟩)
    · push Not at hq'
      exact (γ.collarValue_of_notMem g c hq').symm

theorem collarToBoundary_mem_rPlus_iff (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    (γ.collarToBoundary i (z, t) : M) ∈ γ.rPlus ↔ 1 ≤ t :=
  γ.mem_rPlus_iff i (z, t)

theorem collarToBoundary_mem_rMinus_iff (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    (γ.collarToBoundary i (z, t) : M) ∈ γ.rMinus ↔ t ≤ -1 :=
  γ.mem_rMinus_iff i (z, t)

/-- A motion of the line fixing the side `t ≥ 1` as a set keeps `R₊`. -/
theorem collarLift_mem_rPlus_iff {g : ℝ → ℝ} (hg : ∀ t, 1 ≤ g t ↔ 1 ≤ t)
    (y : (𝓡∂ 3).boundary M) : (γ.collarLift g y : M) ∈ γ.rPlus ↔ (y : M) ∈ γ.rPlus := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [collarLift_apply, collarToBoundary_mem_rPlus_iff, collarToBoundary_mem_rPlus_iff, hg]
  · push Not at hy
    rw [γ.collarLift_of_notMem g hy]

/-- The distance from the upper edge along the collars, capped at eight. -/
def edgeDist : (𝓡∂ 3).boundary M → ℝ := γ.collarValue (fun t => min |t - 1| 8) 8

theorem edgeDist_apply (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    γ.edgeDist (γ.collarToBoundary i (z, t)) = min |t - 1| 8 :=
  γ.collarValue_apply _ _ _ _ _

theorem continuous_edgeDist : Continuous γ.edgeDist :=
  γ.continuous_collarValue (by fun_prop) (K := 9) fun t ht => min_eq_right (by
    rcases le_abs.1 ht with h | h
    · exact le_trans (by linarith) (le_abs_self _)
    · exact le_trans (by linarith) (neg_le_abs _))

theorem edgeDist_nonneg (y : (𝓡∂ 3).boundary M) : 0 ≤ γ.edgeDist y := by
  by_cases hy : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy
    rw [edgeDist_apply]
    exact le_min (abs_nonneg _) (by norm_num)
  · push Not at hy
    rw [edgeDist, γ.collarValue_of_notMem _ _ hy]
    norm_num

/-- A point of `R₊` nearer than `a < 8` to the edge is the collar point at that distance. -/
theorem exists_eq_collarToBoundary {y : (𝓡∂ 3).boundary M} (hy : (y : M) ∈ γ.rPlus)
    (h : γ.edgeDist y < 8) :
    ∃ i z, y = γ.collarToBoundary i (z, 1 + γ.edgeDist y) := by
  by_cases hy' : ∃ i, y ∈ range (γ.collarToBoundary i)
  · obtain ⟨i, ⟨z, t⟩, rfl⟩ := hy'
    rw [collarToBoundary_mem_rPlus_iff] at hy
    rw [edgeDist_apply] at h ⊢
    rw [abs_of_nonneg (by linarith)] at h ⊢
    refine ⟨i, z, ?_⟩
    rw [min_eq_left (le_of_lt ((min_lt_iff.1 h).resolve_right (lt_irrefl _))),
      show (1 : ℝ) + (t - 1) = t by ring]
  · push Not at hy'
    rw [edgeDist, γ.collarValue_of_notMem _ _ hy'] at h
    exact absurd h (lt_irrefl _)

end SuturedManifold

end Sutured
