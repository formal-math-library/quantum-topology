/-
Pushing a segment across a half disc without moving a closed set.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Normed.Field.Lemmas

/-!
# Pushing a segment across a half disc

Let a copy of space be embedded in a compact Hausdorff space, and let a closed set avoid the half
disc `0 ≤ y ≤ √(1 - x²)` of the horizontal plane apart from its two corners. Then an isotopy of
the whole space fixes the closed set and carries the diameter onto the half circle. The support
tapers towards the corners, so the closed set may run into them from any side.

## Main results

* `Manifold3.SeifertIsotopy.HalfDiscPush.exists_isotopicThrough_push`
-/

open Set Function Filter Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy.HalfDiscPush

/-- The height of the half disc. -/
def chordHeight (x : ℝ) : ℝ :=
  Real.sqrt (1 - x ^ 2)

/-- The height of the half disc is positive exactly over the open diameter. -/
theorem chordHeight_pos_iff {x : ℝ} : 0 < chordHeight x ↔ x ∈ Ioo (-1 : ℝ) 1 := by
  rw [chordHeight, Real.sqrt_pos, sub_pos, sq_lt_one_iff_abs_lt_one, abs_lt]
  rfl

/-- The half disc has height at most one. -/
theorem chordHeight_le_one (x : ℝ) : chordHeight x ≤ 1 :=
  (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg x])).trans_eq Real.sqrt_one

/-- The profile of a push from `0` to `w`: one at `0`, zero outside `(-e, w + e)`. -/
def tent (e w y : ℝ) : ℝ :=
  max 0 (min ((y + e) / e) ((w + e - y) / (w + e)))

/-- The profile is at most one. -/
theorem tent_le_one {e w : ℝ} (he : 0 < e) (hw : 0 ≤ w) (y : ℝ) : tent e w y ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_total y 0 with h | h
  · exact (min_le_left _ _).trans ((div_le_one he).2 (by linarith))
  · exact (min_le_right _ _).trans ((div_le_one (by linarith)).2 (by linarith))

/-- The profile is nonnegative. -/
theorem tent_nonneg (e w y : ℝ) : 0 ≤ tent e w y :=
  le_max_left _ _

/-- The profile is one at `0`. -/
theorem tent_zero {e w : ℝ} (he : 0 < e) (hw : 0 ≤ w) : tent e w 0 = 1 := by
  rw [tent, zero_add, sub_zero, div_self he.ne', div_self (by linarith : w + e ≠ 0), min_self,
    max_eq_right zero_le_one]

/-- The profile vanishes outside `(-e, w + e)`. -/
theorem tent_eq_zero {e w y : ℝ} (he : 0 < e) (hw : 0 ≤ w) (h : y ≤ -e ∨ w + e ≤ y) :
    tent e w y = 0 := by
  refine max_eq_left ?_
  rcases h with h | h
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The profile descends no faster than `1 / (w + e)`. -/
theorem tent_sub_le {e w y y' : ℝ} (he : 0 < e) (hw : 0 ≤ w) (h : y ≤ y') :
    tent e w y - tent e w y' ≤ (y' - y) / (w + e) := by
  have hd : 0 < w + e := by linarith
  have h0 : 0 ≤ (y' - y) / (w + e) := div_nonneg (by linarith) hd.le
  have h1 : (w + e - y) / (w + e) = (w + e - y') / (w + e) + (y' - y) / (w + e) := by
    rw [← add_div]; congr 1; ring
  rw [sub_le_iff_le_add', tent, tent]
  refine max_le (by linarith [le_max_left 0 (min ((y' + e) / e) ((w + e - y') / (w + e)))]) ?_
  refine le_trans ?_ (add_le_add (le_max_right _ _) le_rfl)
  rw [← min_add_add_right, ← h1]
  exact min_le_min_right _ <| by
    have : (y + e) / e ≤ (y' + e) / e := by gcongr
    linarith

/-- The push at time `t`, with taper `e`, as a displacement in the second coordinate. -/
def displacement (e : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  if 0 < chordHeight p.1 then
    t * chordHeight p.1 * max 0 (1 - |p.2.2| / e p.1) * tent (e p.1) (chordHeight p.1) p.2.1
  else 0

/-- The push at time `t`. -/
def pushMap (e : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, p.2.1 + displacement e t p, p.2.2)

variable {e : ℝ → ℝ}

/-- The displacement is at most the height of the half disc. -/
theorem abs_displacement_le (he : ∀ x, 0 < chordHeight x → 0 < e x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) : |displacement e t p| ≤ chordHeight p.1 := by
  rw [displacement]
  split_ifs with hw
  · have hm : max 0 (1 - |p.2.2| / e p.1) ≤ 1 :=
      max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (he _ hw).le))
    have hT : tent (e p.1) (chordHeight p.1) p.2.1 ≤ 1 := tent_le_one (he _ hw) hw.le _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ht.1 hw.le) (le_max_left _ _))
      (tent_nonneg _ _ _))]
    calc t * chordHeight p.1 * max 0 (1 - |p.2.2| / e p.1) * tent (e p.1) (chordHeight p.1) p.2.1
        ≤ 1 * chordHeight p.1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hw.le) hm (le_max_left _ _)
            (by linarith)) hT (tent_nonneg _ _ _) (by linarith)
      _ = chordHeight p.1 := by ring
  · simp [chordHeight, Real.sqrt_nonneg]

/-- The push is continuous in time and point. -/
theorem continuous_pushMap (hec : Continuous e) (he : ∀ x, 0 < chordHeight x → 0 < e x) :
    Continuous fun q : unitInterval × ℝ × ℝ × ℝ => pushMap e q.1 q.2 := by
  suffices h : Continuous fun q : unitInterval × ℝ × ℝ × ℝ => displacement e q.1 q.2 by
    exact (continuous_snd.fst).prodMk ((continuous_snd.snd.fst.add h).prodMk continuous_snd.snd.snd)
  have hw : Continuous fun q : unitInterval × ℝ × ℝ × ℝ => chordHeight q.2.1 := by
    unfold chordHeight; fun_prop
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases h : 0 < chordHeight q.2.1
  · have hev : ∀ᶠ q' in 𝓝 q, displacement e (q'.1 : ℝ) q'.2 = (q'.1 : ℝ) * chordHeight q'.2.1 *
        max 0 (1 - |q'.2.2.2| / e q'.2.1) * tent (e q'.2.1) (chordHeight q'.2.1) q'.2.2.1 :=
      (hw.continuousAt.eventually (lt_mem_nhds h)).mono fun q' h' => by
        rw [displacement, if_pos h']
    refine ContinuousAt.congr ?_ (hev.mono fun _ h => h.symm)
    have he' : e q.2.1 ≠ 0 := (he _ h).ne'
    have hd : chordHeight q.2.1 + e q.2.1 ≠ 0 := (add_pos h (he _ h)).ne'
    unfold tent
    fun_prop (disch := assumption)
  · have hz : chordHeight q.2.1 = 0 := le_antisymm (not_lt.1 h) (Real.sqrt_nonneg _)
    have hq : displacement e (q.1 : ℝ) q.2 = 0 := if_neg h
    rw [ContinuousAt, hq]
    refine squeeze_zero_norm (fun q' : unitInterval × ℝ × ℝ × ℝ =>
      (Real.norm_eq_abs _).trans_le (abs_displacement_le he q'.1.2 q'.2)) ?_
    simpa [hz] using hw.tendsto q

/-- Every stage of the push is injective. -/
theorem injective_pushMap (he : ∀ x, 0 < chordHeight x → 0 < e x) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : Injective (pushMap e t) := by
  rintro ⟨x, y, u⟩ ⟨x', y', u'⟩ h
  simp only [pushMap, Prod.mk.injEq] at h
  obtain ⟨rfl, hy, rfl⟩ := h
  have mono : StrictMono fun s : ℝ => s + displacement e t (x, s, u) := by
    intro a b hab
    simp only [displacement]
    split_ifs with hw
    · have hd : 0 < chordHeight x + e x := add_pos hw (he _ hw)
      have hm : max 0 (1 - |u| / e x) ≤ 1 :=
        max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) (he _ hw).le))
      have hs : t * chordHeight x * max 0 (1 - |u| / e x) ≤ chordHeight x := by
        calc t * chordHeight x * max 0 (1 - |u| / e x) ≤ 1 * chordHeight x * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht.2 hw.le) hm (le_max_left _ _) (by linarith)
          _ = chordHeight x := by ring
      set s := t * chordHeight x * max 0 (1 - |u| / e x)
      have hs0 : 0 ≤ s := mul_nonneg (mul_nonneg ht.1 hw.le) (le_max_left _ _)
      have hT := mul_le_mul_of_nonneg_left (tent_sub_le (e := e x) (he _ hw) hw.le hab.le) hs0
      have hlt : s * ((b - a) / (chordHeight x + e x)) < b - a := by
        rw [← mul_div_assoc, div_lt_iff₀ hd, mul_comm]
        exact mul_lt_mul_of_pos_left (hs.trans_lt (lt_add_of_pos_right _ (he _ hw))) (by linarith)
      rw [mul_sub] at hT
      linarith
    · simpa using hab
  rw [mono.injective hy]

/-- Every stage of the push is onto. -/
theorem surjective_pushMap (hec : Continuous e) (he : ∀ x, 0 < chordHeight x → 0 < e x)
    (t : unitInterval) : Surjective (pushMap e t) := by
  rintro ⟨x, y, u⟩
  have hc : Continuous fun s : ℝ => s + displacement e t (x, s, u) :=
    ((continuous_pushMap hec he).comp (Continuous.prodMk (continuous_const (y := t))
      (Continuous.prodMk (continuous_const (y := x))
        (continuous_id.prodMk (continuous_const (y := u)))))).snd.fst
  have hb : ∀ s, |displacement e t (x, s, u)| ≤ 1 := fun s =>
    (abs_displacement_le he t.2 _).trans (chordHeight_le_one x)
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith) hc.continuousOn
    (show y ∈ Icc _ _ from ⟨by linarith [(abs_le.1 (hb (y - 1))).2],
      by linarith [(abs_le.1 (hb (y + 1))).1]⟩)
  exact ⟨(x, s, u), by simp [pushMap, hs]⟩

/-- The push moves only points of the tapered boxes over the open diameter. -/
theorem pushMap_eq_self (he : ∀ x, 0 < chordHeight x → 0 < e x) (t : ℝ) {p : ℝ × ℝ × ℝ}
    (h : 0 < chordHeight p.1 → p.2.1 ≤ -e p.1 ∨ chordHeight p.1 + e p.1 ≤ p.2.1 ∨
      e p.1 ≤ |p.2.2|) : pushMap e t p = p := by
  obtain ⟨x, y, u⟩ := p
  rw [pushMap, displacement]
  split_ifs with hw
  · rcases h hw with h' | h' | h'
    · simp [tent_eq_zero (he _ hw) hw.le (Or.inl h')]
    · simp [tent_eq_zero (he _ hw) hw.le (Or.inr h')]
    · simp [max_eq_left (sub_nonpos.2 ((one_le_div (he _ hw)).2 h'))]
  · simp

/-- A closed set off the half disc leaves room for a taper. -/
theorem exists_taper {C : Set (ℝ × ℝ × ℝ)} (hC : IsClosed C)
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Icc 0 (chordHeight x), (x, y, 0) ∉ C) :
    ∃ e : ℝ → ℝ, Continuous e ∧ (∀ x, 0 < chordHeight x → 0 < e x) ∧ (∀ x, e x ≤ 1) ∧
      ∀ p ∈ C, 0 < chordHeight p.1 →
        p.2.1 ≤ -e p.1 ∨ chordHeight p.1 + e p.1 ≤ p.2.1 ∨ e p.1 ≤ |p.2.2| := by
  set C' : Set (ℝ × ℝ × ℝ) := insert (2, 0, 0) C with hC'def
  have hC' : IsClosed C' := by
    rw [hC'def, insert_eq]
    exact isClosed_singleton.union hC
  have hf : Continuous fun q : ℝ × ℝ => infDist (q.1, q.2 * chordHeight q.1, (0 : ℝ)) C' := by
    unfold chordHeight
    exact (continuous_infDist_pt C').comp (by fun_prop)
  set d : ℝ → ℝ := fun x =>
    sInf ((fun s => infDist (x, s * chordHeight x, (0 : ℝ)) C') '' Icc (0 : ℝ) 1)
  have hdc : Continuous d := isCompact_Icc.continuous_sInf hf
  have hne : (Icc (0 : ℝ) 1).Nonempty := nonempty_Icc.2 zero_le_one
  have hdpos : ∀ x, 0 < chordHeight x → 0 < d x := fun x hx => by
    obtain ⟨s, hs, hsd⟩ := isCompact_Icc.exists_sInf_image_eq hne
      (hf.comp (Continuous.prodMk (continuous_const (y := x)) continuous_id)).continuousOn
    rw [show d x = _ from hsd]
    refine (hC'.notMem_iff_infDist_pos (insert_nonempty _ _)).1 ?_
    rintro (heq | hmem)
    · rw [Prod.mk.injEq] at heq
      linarith [(chordHeight_pos_iff.1 hx).2, heq.1]
    · exact h x (chordHeight_pos_iff.1 hx) _
        ⟨mul_nonneg hs.1 hx.le, mul_le_of_le_one_left hx.le hs.2⟩ hmem
  refine ⟨fun x => min (chordHeight x) (d x / 2), ?_, fun x hx => lt_min hx (half_pos (hdpos x hx)),
    fun x => (min_le_left _ _).trans (chordHeight_le_one x), ?_⟩
  · unfold chordHeight
    fun_prop
  rintro ⟨x, y, u⟩ hp hx
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨h1, h2, h3⟩ := hcon
  have hle : min (chordHeight x) (d x / 2) ≤ d x / 2 := min_le_right _ _
  have hepos : 0 < min (chordHeight x) (d x / 2) := lt_min hx (half_pos (hdpos x hx))
  obtain ⟨s, hs, hsy⟩ : ∃ s ∈ Icc (0 : ℝ) 1,
      |y - s * chordHeight x| ≤ min (chordHeight x) (d x / 2) := by
    rcases le_total y 0 with hy | hy
    · exact ⟨0, by simp, by rw [zero_mul, sub_zero, abs_le]; constructor <;> linarith⟩
    rcases le_total y (chordHeight x) with hy' | hy'
    · refine ⟨y / chordHeight x, ⟨div_nonneg hy hx.le, (div_le_one hx).2 hy'⟩, ?_⟩
      rw [div_mul_cancel₀ _ hx.ne', sub_self, abs_zero]
      exact hepos.le
    · exact ⟨1, by simp, by rw [one_mul, abs_le]; constructor <;> linarith⟩
  have hd_le : d x ≤ infDist (x, s * chordHeight x, (0 : ℝ)) C' :=
    csInf_le ((isCompact_Icc.image (hf.comp (Continuous.prodMk (continuous_const (y := x))
      continuous_id))).bddBelow) (mem_image_of_mem _ hs)
  have hdist : dist ((x, s * chordHeight x, (0 : ℝ)) : ℝ × ℝ × ℝ) (x, y, u) ≤ d x / 2 := by
    simp only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero, zero_sub, abs_neg]
    refine max_le (half_pos (hdpos x hx)).le (max_le ?_ (h3.le.trans hle))
    rw [abs_sub_comm]
    exact hsy.trans hle
  linarith [infDist_le_dist_of_mem (x := ((x, s * chordHeight x, (0 : ℝ)) : ℝ × ℝ × ℝ))
    (mem_insert_of_mem _ hp : (x, y, u) ∈ C'), hdpos x hx]

/-- The half disc is the set of points `(x, y)` with `-1 ≤ x ≤ 1` and `0 ≤ y ≤ √(1 - x²)`. -/
def halfDisc : Set (ℝ × ℝ) :=
  {q | q.1 ∈ Icc (-1 : ℝ) 1 ∧ q.2 ∈ Icc 0 (chordHeight q.1)}

/-- The half disc is compact. -/
theorem isCompact_halfDisc : IsCompact halfDisc := by
  refine (((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).of_isClosed_subset ?_ fun q hq => ⟨hq.1, hq.2.1, hq.2.2.trans (chordHeight_le_one _)⟩)
  refine (isClosed_Icc.preimage continuous_fst).inter ?_
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd (by unfold chordHeight; fun_prop))

/-- **A segment is pushed across a half disc, fixing a closed set off the half disc.** -/
theorem exists_isotopicThrough_push {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {Φ : ℝ × ℝ × ℝ → M} {W : Set (ℝ × ℝ × ℝ)} (hW : IsOpen W)
    (hΦ : IsOpenEmbedding (W.domRestrict Φ)) (hdisc : ∀ q ∈ halfDisc, (q.1, q.2, 0) ∈ W)
    {C : Set M} (hC : IsClosed C)
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Icc 0 (chordHeight x), Φ (x, y, 0) ∉ C) :
    ∃ f : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ f 1 ∧ EqOn f id C ∧
      ∀ x ∈ Icc (-1 : ℝ) 1, f (Φ (x, 0, 0)) = Φ (x, chordHeight x, 0) := by
  have hΦc : ContinuousOn Φ W := continuousOn_iff_continuous_domRestrict.2 hΦ.continuous
  set C' : Set (ℝ × ℝ × ℝ) := closure (W ∩ Φ ⁻¹' C) ∪ Wᶜ
  have hC' : IsClosed C' := isClosed_closure.union hW.isClosed_compl
  have havoid : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ Icc 0 (chordHeight x), (x, y, 0) ∉ C' := by
    intro x hx y hy hmem
    have hw : (x, y, (0 : ℝ)) ∈ W := hdisc (x, y) ⟨Ioo_subset_Icc_self hx, hy⟩
    rcases hmem with hmem | hmem
    · refine h x hx y hy ?_
      have := ((hΦc _ hw).mono inter_subset_left).mem_closure (t := C) hmem fun p hp => hp.2
      rwa [hC.closure_eq] at this
    · exact hmem hw
  obtain ⟨e₀, hec₀, he₀, he1, hsep⟩ := exists_taper hC' havoid
  set e : ℝ → ℝ := fun x => min (e₀ x) (chordHeight x) / 2 with he_def
  have hec : Continuous e := by
    simp only [he_def]; unfold chordHeight; fun_prop
  have he : ∀ x, 0 < chordHeight x → 0 < e x := fun x hx => half_pos (lt_min (he₀ x hx) hx)
  have hfixC : ∀ t : ℝ, ∀ p ∈ C', pushMap e t p = p := fun t p hp => pushMap_eq_self he t fun hw =>
    have := (min_le_left (e₀ p.1) (chordHeight p.1))
    have := lt_min (he₀ p.1 hw) hw
    (hsep p hp hw).imp (fun h' => by simp only [he_def]; linarith)
      (Or.imp (fun h' => by simp only [he_def]; linarith) (fun h' => by simp only [he_def]; linarith))
  have hbij : ∀ t : unitInterval, Bijective (pushMap e t) := fun t =>
    ⟨injective_pushMap he t.2, surjective_pushMap hec he t⟩
  have hmaps : ∀ t : unitInterval, ∀ p ∈ W, pushMap e t p ∈ W := fun t p hp => by
    by_contra hcon
    have := (hbij t).1 (hfixC t _ (Or.inr hcon))
    exact hcon (this.symm ▸ hp)
  have hGb : ∀ t : unitInterval, Bijective fun p : W => (⟨_, hmaps t p p.2⟩ : W) := fun t => by
    refine ⟨fun p q hpq => Subtype.ext ((hbij t).1 (congrArg Subtype.val hpq)), fun q => ?_⟩
    obtain ⟨p, hp⟩ := (hbij t).2 q
    refine ⟨⟨p, ?_⟩, Subtype.ext hp⟩
    by_contra hcon
    rw [hfixC t p (Or.inr hcon)] at hp
    exact hcon (hp.symm ▸ q.2)
  set B : Set (ℝ × ℝ × ℝ) :=
    {p | p.1 ∈ Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Icc (-e p.1) (chordHeight p.1 + e p.1) ∧ |p.2.2| ≤ e p.1}
  have hB1 : ∀ x, e x ≤ 1 := fun x => by
    have := min_le_left (e₀ x) (chordHeight x)
    have := he1 x
    simp only [he_def]
    linarith
  have hBW : B ⊆ W := fun p ⟨hx, ⟨hy, hy'⟩, hu⟩ => by
    by_cases hw : 0 < chordHeight p.1
    · by_contra hcon
      have := min_le_left (e₀ p.1) (chordHeight p.1)
      have := lt_min (he₀ p.1 hw) hw
      simp only [he_def] at hy hy' hu
      rcases hsep p (Or.inr hcon) hw with h' | h' | h' <;> linarith
    · have hz : chordHeight p.1 = 0 := le_antisymm (not_lt.1 hw) (Real.sqrt_nonneg _)
      have he0 : e p.1 ≤ 0 := by
        have := min_le_right (e₀ p.1) (chordHeight p.1)
        simp only [he_def]
        linarith
      have hp : p = (p.1, 0, 0) := Prod.ext rfl (Prod.ext
        (le_antisymm (by linarith) (by linarith)) (abs_nonpos_iff.1 (hu.trans he0)))
      rw [hp]
      exact hdisc (p.1, 0) ⟨hx, le_rfl, hz.ge⟩
  have hBc : IsCompact B := by
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      ((isCompact_Icc (a := (-1 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
      ).of_isClosed_subset ?_ fun p ⟨hx, hy, hu⟩ => ⟨hx, ⟨by linarith [hy.1, hB1 p.1],
        by linarith [hy.2, hB1 p.1, chordHeight_le_one p.1]⟩, abs_le.1 (hu.trans (hB1 _))⟩
    have hwc : Continuous fun p : ℝ × ℝ × ℝ => chordHeight p.1 := by unfold chordHeight; fun_prop
    exact (isClosed_Icc.preimage continuous_fst).inter
      (((isClosed_le (hec.comp continuous_fst).neg continuous_snd.fst).inter
        (isClosed_le continuous_snd.fst (hwc.add (hec.comp continuous_fst)))).inter
      (isClosed_le continuous_snd.snd.abs (hec.comp continuous_fst)))
  have hout : ∀ t : ℝ, ∀ p ∉ B, pushMap e t p = p := fun t p hp => pushMap_eq_self he t fun hw => by
    by_contra hcon
    simp only [not_or, not_le] at hcon
    exact hp ⟨Ioo_subset_Icc_self (chordHeight_pos_iff.1 hw), ⟨hcon.1.le, hcon.2.1.le⟩, hcon.2.2.le⟩
  obtain ⟨f, hf, hfΦ, hffix⟩ := exists_isotopicThrough_of_supported hΦ
    (G := fun q : unitInterval × W => (⟨_, hmaps q.1 q.2 q.2.2⟩ : W))
    (((continuous_pushMap hec he).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)
    hGb (fun p => Subtype.ext (by simp [pushMap, displacement]))
    (Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hBW]) :
      IsCompact (Subtype.val ⁻¹' B : Set W))
    fun t p hp => Subtype.ext (hout t p hp)
  refine ⟨f, hf, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hr : x ∈ range (W.domRestrict Φ)
    · obtain ⟨p, rfl⟩ := hr
      refine (hfΦ p).trans (congrArg (W.domRestrict Φ) (Subtype.ext ?_))
      exact hfixC _ _ (Or.inl (subset_closure ⟨p.2, hx⟩))
    · exact hffix x fun h => hr (image_subset_range _ _ h)
  · have hw : (x, (0 : ℝ), (0 : ℝ)) ∈ W := hdisc (x, 0) ⟨hx, le_rfl, Real.sqrt_nonneg _⟩
    refine (hfΦ ⟨_, hw⟩).trans (congrArg Φ ?_)
    simp only [pushMap, displacement, Prod.mk.injEq, true_and, and_true, Set.Icc.coe_one, one_mul,
      abs_zero, zero_div, sub_zero, zero_add]
    split_ifs with hw
    · rw [max_eq_right zero_le_one, mul_one, tent_zero (he _ hw) hw.le, mul_one]
    · exact le_antisymm (Real.sqrt_nonneg _) (not_lt.1 hw)

end Manifold3.SeifertIsotopy.HalfDiscPush
