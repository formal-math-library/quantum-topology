/-
Disjoint arcs across a periodic strip.
-/
import Canon.Lemmas.Jordan.ChordStraightening
import Canon.Lemmas.Jordan.StripCrossing
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Arcs across a periodic strip

The strip `0 ≤ re z ≤ 1` of the plane modulo the translation by `I` is an annulus. An arc across
it is a barrier for the continua of the strip, so two arcs with a third between them, off their
interiors, have disjoint interiors.

Route: the barrier is the crossing lemma for a continuum and a path.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStripArc`: an arc across the strip.

## Main results

* `Manifold3.SeifertIsotopy.IsStripArc.inter_nonempty`: the barrier.
* `Manifold3.SeifertIsotopy.IsStripArc.ne_of_between`: arcs on either side of a third.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Jordan Complex
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- An arc across the strip `0 ≤ re z ≤ 1`, from left to right. -/
structure IsStripArc (a : ℝ → ℂ) : Prop where
  /-- The arc is continuous. -/
  continuousOn : ContinuousOn a (Icc 0 1)
  /-- The arc is simple. -/
  injOn : InjOn a (Icc 0 1)
  /-- It starts on the left side. -/
  left : (a 0).re = 0
  /-- It ends on the right side. -/
  right : (a 1).re = 1
  /-- It runs through the open strip. -/
  re_mem : ∀ t ∈ Ioo (0 : ℝ) 1, (a t).re ∈ Ioo (0 : ℝ) 1

/-- The translate of an arc by a number of periods. -/
def stripShift (n : ℤ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  a t + (n : ℂ) * I

@[simp] theorem stripShift_re (n : ℤ) (a : ℝ → ℂ) (t : ℝ) :
    (stripShift n a t).re = (a t).re := by simp [stripShift]

@[simp] theorem stripShift_im (n : ℤ) (a : ℝ → ℂ) (t : ℝ) :
    (stripShift n a t).im = (a t).im + n := by simp [stripShift]

theorem stripShift_shift (m n : ℤ) (a : ℝ → ℂ) :
    stripShift m (stripShift n a) = stripShift (m + n) a := by
  funext t
  simp only [stripShift, Int.cast_add]
  ring

theorem stripShift_zero (a : ℝ → ℂ) : stripShift 0 a = a := by
  funext t
  simp [stripShift]

namespace IsStripArc

variable {a b c d : ℝ → ℂ}

theorem shift (ha : IsStripArc a) (n : ℤ) : IsStripArc (stripShift n a) where
  continuousOn := ha.continuousOn.add continuousOn_const
  injOn := fun _ hx _ hy h => ha.injOn hx hy (add_right_cancel h)
  left := by simp [ha.left]
  right := by simp [ha.right]
  re_mem := fun t ht => by simpa using ha.re_mem t ht

/-- The arc stays in the closed strip. -/
theorem re_mem_Icc (ha : IsStripArc a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (a t).re ∈ Icc (0 : ℝ) 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp [ha.left]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · simp [ha.right]
  exact Ioo_subset_Icc_self (ha.re_mem t ⟨h0, h1⟩)

/-- The only points on the sides are the ends. -/
theorem eq_zero_of_re_eq_zero (ha : IsStripArc a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (a t).re = 0) : t = 0 := by
  by_contra h0
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · rw [ha.right] at h; exact one_ne_zero h
  · exact absurd h (ha.re_mem t ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), h1⟩).1.ne'

theorem eq_one_of_re_eq_one (ha : IsStripArc a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : (a t).re = 1) : t = 1 := by
  by_contra h1
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · rw [ha.left] at h; exact zero_ne_one h
  · exact absurd h (ha.re_mem t ⟨h0, lt_of_le_of_ne ht.2 h1⟩).2.ne

/-- Where a vertical half line below an end of the arc meets it, that is the end. -/
theorem im_eq_of_re_side (ha : IsStripArc a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((a t).re = 0 → a t = a 0) ∧ ((a t).re = 1 → a t = a 1) :=
  ⟨fun h => by rw [ha.eq_zero_of_re_eq_zero ht h], fun h => by rw [ha.eq_one_of_re_eq_one ht h]⟩

/-- **The barrier**: a continuum of the strip with a point on a side not above the end there of an
arc, and one on a side not below the end there, meets the arc. -/
theorem inter_nonempty (ha : IsStripArc a) {P : Set ℂ} (hP : IsCompact P)
    (hPc : IsPreconnected P) (hPs : ∀ z ∈ P, z.re ∈ Icc (0 : ℝ) 1) {p q : ℂ} (hp : p ∈ P)
    (hq : q ∈ P) (hlo : p.re = 0 ∧ p.im ≤ (a 0).im ∨ p.re = 1 ∧ p.im ≤ (a 1).im)
    (hhi : q.re = 0 ∧ (a 0).im ≤ q.im ∨ q.re = 1 ∧ (a 1).im ≤ q.im) :
    (a '' Icc 0 1 ∩ P).Nonempty := by
  obtain ⟨N, hN⟩ := ((isCompact_Icc.image_of_continuousOn ha.continuousOn).union
    hP).exists_bound_of_continuousOn (f := fun z : ℂ => z.im) continuous_im.continuousOn
  have hNa : ∀ t ∈ Icc (0 : ℝ) 1, |(a t).im| ≤ N := fun t ht =>
    hN _ (Or.inl (mem_image_of_mem a ht))
  have hNP : ∀ z ∈ P, |z.im| ≤ N := fun z hz => hN _ (Or.inr hz)
  -- the continuum prolonged along the sides, and the arc along the ends
  set lo : ℝ → ℂ := fun y => (p.re : ℂ) + y * I with hlo'
  set hi : ℝ → ℂ := fun y => (q.re : ℂ) + y * I with hhi'
  set K := lo '' Icc (-N) p.im ∪ P ∪ hi '' Icc q.im N with hK
  have hpl : p = lo p.im := by simp [hlo', re_add_im]
  have hqh : q = hi q.im := by simp [hhi', re_add_im]
  have hpN := abs_le.1 (hNP p hp)
  have hqN := abs_le.1 (hNP q hq)
  have hKc : IsCompact K := ((isCompact_Icc.image (by fun_prop)).union hP).union
    (isCompact_Icc.image (by fun_prop))
  have hKp : IsPreconnected K := by
    refine IsPreconnected.union q (Or.inr hq) ⟨q.im, left_mem_Icc.2 hqN.2, hqh.symm⟩ ?_
      (isPreconnected_Icc.image _ (by fun_prop))
    exact IsPreconnected.union p ⟨p.im, right_mem_Icc.2 hpN.1, hpl.symm⟩ hp
      (isPreconnected_Icc.image _ (by fun_prop)) hPc
  set ā : ℝ → ℂ := IccExtend (zero_le_one : (0 : ℝ) ≤ 1) ((Icc 0 1).domRestrict a) with hā
  have hāc : Continuous ā :=
    (continuousOn_iff_continuous_domRestrict.1 ha.continuousOn).Icc_extend'
  have hāe : ∀ t ∈ Icc (0 : ℝ) 1, ā t = a t := fun t ht => by
    rw [hā, IccExtend_of_mem _ _ ht]
    rfl
  set γ : ℝ → ℂ := fun s => if s ≤ 1 / 3 then ((3 * s - 1 : ℝ) : ℂ) + (a 0).im * I
    else if s ≤ 2 / 3 then ā (3 * s - 1) else ((3 * s - 1 : ℝ) : ℂ) + (a 1).im * I with hγ
  have hγc : Continuous γ := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const fun s hs => ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
        fun s hs => ?_
      subst hs
      rw [hāe _ ⟨by norm_num, by norm_num⟩]
      apply Complex.ext <;> norm_num [ha.right]
    · subst hs
      rw [if_pos (by norm_num), hāe _ ⟨by norm_num, by norm_num⟩]
      apply Complex.ext <;> norm_num [ha.left]
  have hpts : ∀ s ∈ Icc (0 : ℝ) 1,
      (∃ t ∈ Icc (0 : ℝ) 1, γ s = a t) ∨ ((γ s).re < 0 ∧ (γ s).im = (a 0).im) ∨
        (1 < (γ s).re ∧ (γ s).im = (a 1).im) := by
    intro s hs
    simp only [hγ]
    split_ifs with h1 h2
    · rcases eq_or_lt_of_le h1 with rfl | h
      · exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, Complex.ext (by norm_num [ha.left]) (by simp)⟩
      · exact Or.inr (Or.inl ⟨by simp; linarith, by simp⟩)
    · exact Or.inl ⟨_, ⟨by linarith, by linarith⟩, hāe _ ⟨by linarith, by linarith⟩⟩
    · exact Or.inr (Or.inr ⟨by simp; linarith [not_le.1 h2], by simp⟩)
  have hside : ∀ z ∈ K, z.re ∈ Icc (0 : ℝ) 1 := by
    rintro z ((⟨y, -, rfl⟩ | hz) | ⟨y, -, rfl⟩)
    · simpa [hlo'] using hPs p hp
    · exact hPs z hz
    · simpa [hhi'] using hPs q hq
  have hg0 : (γ 0).re = -1 := by simp [hγ]
  have hg1 : (γ 1).re = 2 := by norm_num [hγ]
  obtain ⟨z, ⟨s, hs, rfl⟩, hzK⟩ := inter_nonempty_of_crossing hKc hKp hγc.continuousOn
    (b := -N) (t := N) (Or.inl (Or.inl ⟨-N, left_mem_Icc.2 hpN.1, rfl⟩)) (by simp [hlo'])
    (Or.inr ⟨N, right_mem_Icc.2 hqN.2, rfl⟩) (by simp [hhi'])
    (fun s hs => by
      rcases hpts s hs with ⟨t, ht, he⟩ | ⟨-, he⟩ | ⟨-, he⟩ <;> rw [he] <;>
        first
        | exact abs_le.1 (hNa t ht)
        | exact abs_le.1 (hNa 0 ⟨le_rfl, zero_le_one⟩)
        | exact abs_le.1 (hNa 1 ⟨zero_le_one, le_rfl⟩))
    (fun z hz => by rw [hg0]; linarith [(hside z hz).1])
    (fun z hz => by rw [hg1]; linarith [(hside z hz).2])
  obtain ⟨t, ht, he⟩ : ∃ t ∈ Icc (0 : ℝ) 1, γ s = a t := by
    rcases hpts s hs with h | ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · linarith [(hside _ hzK).1]
    · linarith [(hside _ hzK).2]
  rw [he] at hzK
  refine ⟨a t, mem_image_of_mem a ht, ?_⟩
  rcases hzK with (⟨y, hy, hye⟩ | hz) | ⟨y, hy, hye⟩
  · have hre := congrArg Complex.re hye
    have him := congrArg Complex.im hye
    simp [hlo'] at hre him
    have : a t = p := by
      rcases hlo with ⟨hr, hl⟩ | ⟨hr, hl⟩
      · obtain rfl := ha.eq_zero_of_re_eq_zero ht (by linarith)
        exact Complex.ext (by linarith) (by linarith [hy.2])
      · obtain rfl := ha.eq_one_of_re_eq_one ht (by linarith)
        exact Complex.ext (by linarith) (by linarith [hy.2])
    rwa [this]
  · exact hz
  · have hre := congrArg Complex.re hye
    have him := congrArg Complex.im hye
    simp [hhi'] at hre him
    have : a t = q := by
      rcases hhi with ⟨hr, hl⟩ | ⟨hr, hl⟩
      · obtain rfl := ha.eq_zero_of_re_eq_zero ht (by linarith)
        exact Complex.ext (by linarith) (by linarith [hy.1])
      · obtain rfl := ha.eq_one_of_re_eq_one ht (by linarith)
        exact Complex.ext (by linarith) (by linarith [hy.1])
    rwa [this]

/-- Two arcs with an arc between them on a side and off their interiors have disjoint
interiors. -/
theorem ne_of_between (ha : IsStripArc a) (hc : IsStripArc c) (hd : IsStripArc d)
    (hca : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, c s ≠ a u)
    (hda : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, d s ≠ a u)
    (hsep : ((c 0).im < (a 0).im ∧ (a 0).im < (d 0).im) ∨
      ((c 1).im < (a 1).im ∧ (a 1).im < (d 1).im))
    {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) : c t ≠ d s := by
  intro he
  -- the halves towards the side of separation make a continuum off the arc
  obtain ⟨e, T, S, heT, hTs, htT, hsS, heS, hTc, hSc, hre, hlt⟩ :
      ∃ (e : ℝ) (T S : Set ℝ), e ∈ T ∧ T ⊆ Icc 0 1 \ ({0, 1} \ {e}) ∧ t ∈ T ∧ s ∈ S ∧
        e ∈ S ∧ T.OrdConnected ∧ (S.OrdConnected ∧ S ⊆ Icc 0 1 \ ({0, 1} \ {e})) ∧
        (IsCompact T ∧ IsCompact S ∧ (e = 0 ∨ e = 1)) ∧
        ((c e).im < (a e).im ∧ (a e).im < (d e).im) := by
    rcases hsep with h | h
    · refine ⟨0, Icc 0 t, Icc 0 s, left_mem_Icc.2 ht.1.le, fun x hx => ⟨⟨hx.1, ?_⟩, ?_⟩,
        right_mem_Icc.2 ht.1.le, right_mem_Icc.2 hs.1.le, left_mem_Icc.2 hs.1.le, ordConnected_Icc,
        ⟨ordConnected_Icc, fun x hx => ⟨⟨hx.1, ?_⟩, ?_⟩⟩,
        ⟨isCompact_Icc, isCompact_Icc, Or.inl rfl⟩, h⟩
      · linarith [hx.2, ht.2]
      · rintro ⟨rfl | rfl, hne⟩
        · exact hne rfl
        · linarith [hx.2, ht.2]
      · linarith [hx.2, hs.2]
      · rintro ⟨rfl | rfl, hne⟩
        · exact hne rfl
        · linarith [hx.2, hs.2]
    · refine ⟨1, Icc t 1, Icc s 1, right_mem_Icc.2 ht.2.le, fun x hx => ⟨⟨?_, hx.2⟩, ?_⟩,
        left_mem_Icc.2 ht.2.le, left_mem_Icc.2 hs.2.le, right_mem_Icc.2 hs.2.le, ordConnected_Icc,
        ⟨ordConnected_Icc, fun x hx => ⟨⟨?_, hx.2⟩, ?_⟩⟩,
        ⟨isCompact_Icc, isCompact_Icc, Or.inr rfl⟩, h⟩
      · linarith [hx.1, ht.1]
      · rintro ⟨rfl | rfl, hne⟩
        · linarith [hx.1, ht.1]
        · exact hne rfl
      · linarith [hx.1, hs.1]
      · rintro ⟨rfl | rfl, hne⟩
        · linarith [hx.1, hs.1]
        · exact hne rfl
  obtain ⟨hSo, hSs⟩ := hSc
  obtain ⟨hTk, hSk, hecase⟩ := hre
  have hcT := hc.continuousOn.mono fun x hx => (hTs hx).1
  have hdS := hd.continuousOn.mono fun x hx => (hSs hx).1
  obtain ⟨_, ⟨u, hu, rfl⟩, hw⟩ := ha.inter_nonempty (P := c '' T ∪ d '' S)
    ((hTk.image_of_continuousOn hcT).union (hSk.image_of_continuousOn hdS))
    (IsPreconnected.union (c t) (mem_image_of_mem c htT) ⟨s, hsS, he.symm⟩
      (hTc.isPreconnected.image _ hcT) (hSo.isPreconnected.image _ hdS))
    (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      exacts [hc.re_mem_Icc (hTs hx).1, hd.re_mem_Icc (hSs hx).1])
    (Or.inl (mem_image_of_mem c heT)) (Or.inr (mem_image_of_mem d heS))
    (by
      rcases hecase with rfl | rfl
      exacts [Or.inl ⟨hc.left, hlt.1.le⟩, Or.inr ⟨hc.right, hlt.1.le⟩])
    (by
      rcases hecase with rfl | rfl
      exacts [Or.inl ⟨hd.left, hlt.2.le⟩, Or.inr ⟨hd.right, hlt.2.le⟩])
  -- no point of the continuum is on the arc
  have off : ∀ {f : ℝ → ℂ} {U : Set ℝ}, IsStripArc f →
      (∀ x ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, f x ≠ a v) → (f e).im ≠ (a e).im →
      U ⊆ Icc 0 1 \ ({0, 1} \ {e}) → ∀ x ∈ U, f x ≠ a u := by
    intro f U hf hfa hne hU x hx hfe
    obtain ⟨hx1, hx2⟩ := hU hx
    have hr := congrArg Complex.re hfe
    have hend : x = e → False := by
      rintro rfl
      rcases hecase with rfl | rfl
      · obtain rfl := ha.eq_zero_of_re_eq_zero hu (hr ▸ hf.left)
        exact hne (congrArg Complex.im hfe)
      · obtain rfl := ha.eq_one_of_re_eq_one hu (hr ▸ hf.right)
        exact hne (congrArg Complex.im hfe)
    have hx01 : x ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hx1.1 fun h => hx2 ⟨Or.inl h.symm, fun h' => hend h'⟩,
        lt_of_le_of_ne hx1.2 fun h => hx2 ⟨Or.inr h, fun h' => hend h'⟩⟩
    have hfr := hf.re_mem x hx01
    rw [hr] at hfr
    refine hfa x hx01 u ⟨lt_of_le_of_ne hu.1 ?_, lt_of_le_of_ne hu.2 ?_⟩ hfe
    · rintro rfl; linarith [hfr.1, ha.left]
    · rintro rfl; linarith [hfr.2, ha.right]
  rcases hw with ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
  · exact off hc hca hlt.1.ne hTs x hx hxe
  · exact off hd hda hlt.2.ne' hSs x hx hxe

end IsStripArc

end Manifold3.SeifertIsotopy

end
