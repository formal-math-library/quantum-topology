/-
New links from a link by moving one end, or adding a loop, in a part of a ball.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Germ
import Canon.Lemmas.Skein.RogerYang.Quantum.Models
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Family

/-!
# Local changes of a link in a ball

If in a part `K` of a ball a link is one strand which ends on the axis, any band in `K` which
starts flat along the strand and ends vertically on the axis may take its place, and the class
does not change along a smooth family of such bands.  In a part of the ball which the link misses
a closed band may be added, likewise.

## Main definitions and statements

* `Skein.RogerYang.Quantum.IsEndIn`, `IsEndBand`: one strand in `K`, and the bands which can
  take its place.
* `Skein.RogerYang.Quantum.IsEndIn.exists_isLinkParam_endBand`, `IsEndIn.mk_eq_of_bands`.
* `Skein.RogerYang.Quantum.IsLoopBand`: a closed band in `K` off the axis.
* `Skein.RogerYang.Quantum.exists_isLinkParam_loop`, `mk_eq_of_loops`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten RibbonSurgery

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} {j : Fin m} {h c₀ : ℝ}

/-- The `j`-th arc ends as the standing strand of height `h` over the negative first axis of the
ball `φ`, whose axis lies over the puncture `v` and increases; in the part `K` of the ball the
link has no other point. -/
structure IsEndIn (o : Manifold.Orientation (𝓡 2) Sbar) (V : Set Sbar) (v : Sbar)
    (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) {n m : ℕ}
    (c : Fin n → ℝ × ℝ → Sbar × ℝ) (a : Fin m → ℝ × ℝ → Sbar × ℝ) (j : Fin m) (h c₀ : ℝ) :
    Prop where
  isLinkParam : IsLinkParam V c a
  isOrientedBall : IsOrientedBall (thickenedOrientation o) φ
  mem_iff : ∀ p ∈ K, (φ p).1 ∈ V ↔ p 0 = 0 ∧ p 1 = 0
  fst_axis : ∀ z ∈ Icc (-3 : ℝ) 3, (φ !₂[0, 0, z]).1 = v
  strictMonoOn_axis : StrictMonoOn (fun z : ℝ => (φ !₂[0, 0, z]).2) (Icc (-3) 3)
  inter_ball : bandSystemSet c a ∩ φ '' K = φ '' (sideStrand h ∩ standardBall)
  height_mem : |h| ≤ 11 / 4
  speed_mem : c₀ ∈ Ioo 0 (1 / 6)
  isEndGerm : IsEndGerm φ h c₀ (a j)

/-- A band in the part `K` of the standard ball which is the strand of height `h` left of `-1` and
ends vertically on the axis at `0`, meeting it only there. -/
structure IsEndBand (K : Set (EuclideanSpace ℝ (Fin 3))) (h : ℝ)
    (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ W
  apply_of_le : ∀ x s, x ≤ -1 → W (x, s) = !₂[x, 0, h + s / 4]
  mem : ∀ p ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1, W p ∈ K ∩ standardBall
  injOn : InjOn W (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1)
  injective_fderiv : ∀ p ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1, Injective (fderiv ℝ W p)
  axis_iff : ∀ p ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1, W p 0 = 0 ∧ W p 1 = 0 ↔ p.1 = 0
  strictMonoOn : StrictMonoOn (fun s => W (0, s) 2) (Icc (-1) 1)

/-- The arc `A` up to the window, the band `W` in it. -/
def endBand (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (c₀ : ℝ) (A : ℝ × ℝ → Sbar × ℝ) (p : ℝ × ℝ) : Sbar × ℝ :=
  if p.1 ≤ 1 - 2 * c₀ then A p else φ (W ((p.1 - 1) / c₀, p.2))

namespace IsEndIn

variable {W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (H : IsEndIn o V v φ K c a j h c₀)
include H

/-- A point of an arc in `K` lies on the germ of the strand. -/
theorem mem_strand {i : Fin m} {p : ℝ × ℝ} (hp : p ∈ bandRect) (hb : a i p ∈ φ '' K) :
    i = j ∧ 1 - 3 * c₀ ≤ p.1 := by
  obtain ⟨q, ⟨⟨hy, hx0, hz⟩, hqb⟩, e⟩ :=
    H.inter_ball.subset ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩), hb⟩
  have hc := H.speed_mem
  have h0 := abs_le.1 (hqb 0)
  have hs : 4 * (q 2 - h) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [abs_le.1 hz]
  have hm : ((1 + c₀ * q 0, 4 * (q 2 - h)) : ℝ × ℝ) ∈ bandRect :=
    ⟨⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1]⟩, hs⟩
  have e' : a i p = a j (1 + c₀ * q 0, 4 * (q 2 - h)) := by
    rw [H.isEndGerm _ ⟨h0.1, hx0⟩ _ hs, ← e]
    congr 1
    ext k
    fin_cases k <;> simp [hy]
  obtain ⟨rfl, rfl⟩ := H.isLinkParam.2.2.2.2.1 _ _ p hp _ hm e'
  exact ⟨rfl, by nlinarith [hc.1]⟩

/-- The germ of the strand lies in `K`. -/
theorem germ_mem {t s : ℝ} (ht : t ∈ Icc (1 - 3 * c₀) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    a j (t, s) ∈ φ '' K := by
  have hc := H.speed_mem.1
  have hx : (t - 1) / c₀ ∈ Icc (-3 : ℝ) 0 :=
    ⟨(le_div_iff₀ hc).2 (by linarith [ht.1]), (div_le_iff₀ hc).2 (by linarith [ht.2])⟩
  obtain ⟨hh1, hh2⟩ := abs_le.1 H.height_mem
  refine (H.inter_ball.symm.subset ⟨!₂[(t - 1) / c₀, 0, h + s / 4], ⟨⟨by simp, by simpa using hx.2,
    ?_⟩, fun k => ?_⟩, ?_⟩).2
  · simp [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  · fin_cases k <;> simp [abs_le]
    · exact ⟨hx.1, hx.2.trans (by norm_num)⟩
    · constructor <;> linarith [hs.1, hs.2]
  · rw [← H.isEndGerm _ hx s hs, mul_div_cancel₀ _ hc.ne', add_sub_cancel]

/-- The closed components miss `K`. -/
theorem notMem_of_mem_bandSet {x : Sbar × ℝ} (hx : x ∈ bandSet c) : x ∉ φ '' K := fun hb => by
  obtain ⟨q, ⟨⟨hy, hx0, hz⟩, hqb⟩, rfl⟩ := H.inter_ball.subset ⟨Or.inl hx, hb⟩
  have hc := H.speed_mem
  have h0 := abs_le.1 (hqb 0)
  have hs : 4 * (q 2 - h) ∈ Icc (-1 : ℝ) 1 := by
    constructor <;> linarith [abs_le.1 hz]
  refine disjoint_left.1 H.isLinkParam.2.2.2.2.2.2.2.2 hx (mem_iUnion.2 ⟨j,
    (1 + c₀ * q 0, 4 * (q 2 - h)), ⟨⟨by nlinarith [hc.1, hc.2], by nlinarith [hc.1]⟩, hs⟩, ?_⟩)
  rw [H.isEndGerm _ ⟨h0.1, hx0⟩ _ hs]
  congr 1
  ext k
  fin_cases k <;> simp [hy]

theorem endBand_left (hW : IsEndBand K h W) {p : ℝ × ℝ} (hp : p.1 ≤ 1 - c₀)
    (hs : p.2 ∈ Icc (-1 : ℝ) 1) : endBand φ W c₀ (a j) p = a j p := by
  by_cases h' : p.1 ≤ 1 - 2 * c₀
  · exact if_pos h'
  · have hc := H.speed_mem.1
    have hx : (p.1 - 1) / c₀ ∈ Icc (-3 : ℝ) (-1) := by
      rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
      constructor <;> linarith
    rw [endBand, if_neg h', hW.apply_of_le _ _ hx.2,
      ← H.isEndGerm _ ⟨hx.1, hx.2.trans (by norm_num)⟩ _ hs, mul_div_cancel₀ _ hc.ne',
      add_sub_cancel]

theorem endBand_mid (hW : IsEndBand K h W) {p : ℝ × ℝ} (hp : p.1 ∈ Icc (1 - 3 * c₀) 1)
    (hs : p.2 ∈ Icc (-1 : ℝ) 1) :
    endBand φ W c₀ (a j) p = φ (W ((p.1 - 1) / c₀, p.2)) := by
  by_cases h' : p.1 ≤ 1 - 2 * c₀
  · have hc := H.speed_mem.1
    have hx : (p.1 - 1) / c₀ ∈ Icc (-3 : ℝ) (-1) := by
      rw [mem_Icc, le_div_iff₀ hc, div_le_iff₀ hc]
      constructor <;> linarith [hp.1]
    rw [endBand, if_pos h', hW.apply_of_le _ _ hx.2,
      ← H.isEndGerm _ ⟨hx.1, hx.2.trans (by norm_num)⟩ _ hs, mul_div_cancel₀ _ hc.ne',
      add_sub_cancel]
  · exact if_neg h'

theorem scale_mem {t s : ℝ} (ht : t ∈ Icc (1 - 3 * c₀) 1) (hs : s ∈ Icc (-1 : ℝ) 1) :
    (((t - 1) / c₀, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨⟨(le_div_iff₀ H.speed_mem.1).2 (by linarith [ht.1]),
    (div_le_iff₀ H.speed_mem.1).2 (by linarith [ht.2])⟩, hs⟩

/-- Off the window the new arc is outside `K`, in it it is the band. -/
theorem endBand_mem (hW : IsEndBand K h W) {p : ℝ × ℝ} (hp : p ∈ bandRect) :
    (p.1 < 1 - 3 * c₀ ∧ endBand φ W c₀ (a j) p = a j p ∧ a j p ∉ φ '' K) ∨
      (1 - 3 * c₀ ≤ p.1 ∧ endBand φ W c₀ (a j) p = φ (W ((p.1 - 1) / c₀, p.2)) ∧
        endBand φ W c₀ (a j) p ∈ φ '' K) := by
  rcases lt_or_ge p.1 (1 - 3 * c₀) with h' | h'
  · exact Or.inl ⟨h', H.endBand_left hW (by linarith [H.speed_mem.1]) hp.2,
      fun hb => h'.not_ge (H.mem_strand hp hb).2⟩
  · have e := H.endBand_mid hW ⟨h', hp.1.2⟩ hp.2
    exact Or.inr ⟨h', e, e ▸ mem_image_of_mem φ (hW.mem _ (H.scale_mem ⟨h', hp.1.2⟩ hp.2)).1⟩

/-- The new arc is an arc. -/
theorem isArcParam_endBand (hW : IsEndBand K h W) :
    IsArcParam V (endBand φ W c₀ (a j)) := by
  have hA := H.isLinkParam.isArcParam j
  have hc := H.speed_mem
  set S : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - 1) / c₀, p.2) with hS
  have hP : ContDiff ℝ ∞ fun p => W (S p) :=
    hW.contDiff.comp (((contDiff_fst.sub contDiff_const).div_const c₀).prodMk contDiff_snd)
  have hcases : ∀ q ∈ bandRect,
      (q.1 < 1 - c₀ ∧ endBand φ W c₀ (a j) =ᶠ[𝓝[bandRect] q] a j) ∨
      (1 - 3 * c₀ < q.1 ∧ endBand φ W c₀ (a j) =ᶠ[𝓝[bandRect] q] fun p => φ (W (S p))) := by
    intro q _
    rcases lt_or_ge q.1 (1 - c₀) with h' | h'
    · refine Or.inl ⟨h', eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds h'] with p hp hpS
      exact H.endBand_left hW (le_of_lt hp) hpS.2
    · have h'' : 1 - 3 * c₀ < q.1 := by linarith [hc.1]
      refine Or.inr ⟨h'', eventually_nhdsWithin_iff.2 ?_⟩
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds h''] with p hp hpS
      exact H.endBand_mid hW ⟨le_of_lt hp, hpS.1.2⟩ hpS.2
  have hφ := H.isOrientedBall
  have hmono : StrictMonoOn (fun s => (endBand φ W c₀ (a j) (1, s)).2) (Icc (-1) 1) := by
    intro s hs s' hs' hlt
    have hval : ∀ s ∈ Icc (-1 : ℝ) 1, endBand φ W c₀ (a j) (1, s) = φ !₂[0, 0, W (0, s) 2] ∧
        W (0, s) 2 ∈ Icc (-3 : ℝ) 3 := fun s hs => by
      have hm : ((0, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 := ⟨by simp, hs⟩
      obtain ⟨e0, e1⟩ := (hW.axis_iff _ hm).2 rfl
      refine ⟨?_, abs_le.1 ((hW.mem _ hm).2 2)⟩
      rw [H.endBand_mid hW ⟨by linarith [hc.1], le_rfl⟩ hs]
      simp only [sub_self, zero_div]
      congr 1
      ext k
      fin_cases k <;> simp [e0, e1]
    simp only [(hval s hs).1, (hval s' hs').1]
    exact H.strictMonoOn_axis (hval s hs).2 (hval s' hs').2 (hW.strictMonoOn hs hs' hlt)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun p hp p' hp' e => ?_, fun p hp => ?_,
    fun t ht s hs => ?_, fun t ht => ?_⟩
  · rcases hcases q hq with ⟨-, he⟩ | ⟨-, he⟩
    · exact (hA.contMDiffOn q hq).congr_of_eventuallyEq he (he.self_of_nhdsWithin hq)
    · exact ((hφ.1.comp hP.contMDiff) q).contMDiffWithinAt.congr_of_eventuallyEq he
        (he.self_of_nhdsWithin hq)
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) bandRect q :=
      (uniqueDiffOn_bandRect q hq).uniqueMDiffWithinAt
    rcases hcases q hq with ⟨-, he⟩ | ⟨hlt, he⟩
    · rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hq)]
      exact hA.injective_mfderivWithin q hq
    · rw [he.mfderivWithin_eq (he.self_of_nhdsWithin hq)]
      change Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (φ ∘ fun p => W (S p)) bandRect q)
      rw [mfderivWithin_eq_mfderiv hu ((hφ.1.comp hP.contMDiff).mdifferentiable (by simp) q),
        mfderiv_comp q (hφ.1.mdifferentiable (by simp) _)
          (hP.contMDiff.mdifferentiable (by simp) q), mfderiv_eq_fderiv]
      refine (hφ.bijective_mfderiv _).1.comp ?_
      have hSd : HasFDerivAt S ((c₀⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
        refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
        simpa only [div_eq_inv_mul] using (hasFDerivAt_fst.sub_const (1 : ℝ)).const_mul c₀⁻¹
      have hB : HasFDerivAt (fun p => W (S p)) _ q :=
        (hW.contDiff.differentiable (by simp) _).hasFDerivAt.comp q hSd
      rw [hB.fderiv]
      refine (hW.injective_fderiv _ (H.scale_mem ⟨hlt.le, hq.1.2⟩ hq.2)).comp ?_
      rintro ⟨x, y⟩ ⟨x', y'⟩ h'
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h'
      exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc.1.ne') (by simpa using e1))
        (by simpa using e2)
  · rcases H.endBand_mem hW hp with ⟨h1, e1, n1⟩ | ⟨h1, e1, m1⟩ <;>
      rcases H.endBand_mem hW hp' with ⟨h2, e2, n2⟩ | ⟨h2, e2, m2⟩
    · exact hA.injOn hp hp' (by rw [← e1, ← e2, e])
    · exact absurd (e1 ▸ e ▸ m2) n1
    · exact absurd (e2 ▸ e ▸ m1) n2
    · rw [e1, e2] at e
      have hm := H.scale_mem ⟨h1, hp.1.2⟩ hp.2
      have hm' := H.scale_mem ⟨h2, hp'.1.2⟩ hp'.2
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (hW.injOn hm hm'
        (hφ.2.2 (hW.mem _ hm).2 (hW.mem _ hm').2 e))
      refine Prod.ext ?_ e4
      have := congrArg (· * c₀) e3
      simpa [div_mul_cancel₀ _ hc.1.ne'] using this
  · rcases H.endBand_mem hW hp with ⟨h1, e1, -⟩ | ⟨h1, e1, -⟩ <;> rw [e1]
    · exact hA.mem_iff p hp
    · have hm := H.scale_mem ⟨h1, hp.1.2⟩ hp.2
      rw [H.mem_iff _ (hW.mem _ hm).1, hW.axis_iff _ hm]
      simp only [div_eq_zero_iff, hc.1.ne', or_false, sub_eq_zero]
      exact ⟨Or.inr, fun h' => h'.elim (fun h' => by linarith [hc.2]) id⟩
  · rcases ht with rfl | rfl
    · rw [H.endBand_left hW (p := (0, s)) (by linarith [hc.2]) hs,
        H.endBand_left hW (p := (0, 0)) (by linarith [hc.2]) (by norm_num)]
      exact hA.vertical 0 (Or.inl rfl) s hs
    · have hval : ∀ s ∈ Icc (-1 : ℝ) 1, (endBand φ W c₀ (a j) (1, s)).1 = v := fun s hs => by
        have hm : ((0, s) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1 := ⟨by simp, hs⟩
        obtain ⟨e0, e1⟩ := (hW.axis_iff _ hm).2 rfl
        rw [H.endBand_mid hW ⟨by linarith [hc.1], le_rfl⟩ hs]
        simp only [sub_self, zero_div]
        rw [show W (0, s) = !₂[0, 0, W (0, s) 2] by ext k; fin_cases k <;> simp [e0, e1]]
        exact H.fst_axis _ (abs_le.1 ((hW.mem _ hm).2 2))
      rw [hval s hs, hval 0 (by norm_num)]
  · rcases ht with rfl | rfl
    · refine (hA.strictMonoOn 0 (Or.inl rfl)).congr fun s hs => ?_
      exact congrArg Prod.snd (H.endBand_left hW (p := (0, s)) (by linarith [hc.2]) hs).symm
    · exact hmono

/-- The new arc misses the other components. -/
theorem disjoint_endBand (hW : IsEndBand K h W) :
    Disjoint (endBand φ W c₀ (a j) '' bandRect) (restSet c a j) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hx
  rcases H.endBand_mem hW hp with ⟨-, e, -⟩ | ⟨-, -, hm⟩
  · exact disjoint_left.1 (H.isLinkParam.disjoint_image_restSet j)
      (mem_image_of_mem _ hp) (e ▸ hx)
  · rcases hx with hx | hx
    · exact H.notMem_of_mem_bandSet hx hm
    · simp only [mem_iUnion] at hx
      obtain ⟨i, hi, q, hq, e⟩ := hx
      exact hi (H.mem_strand hq (e ▸ hm)).1

/-- The points of the new link. -/
theorem bandSystemSet_update_endBand (hW : IsEndBand K h W) :
    bandSystemSet c (update a j (endBand φ W c₀ (a j))) =
      (bandSystemSet c a \ φ '' K) ∪ φ '' (W '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1)) := by
  classical
  ext x
  constructor
  · rintro (hx | hx)
    · exact Or.inl ⟨Or.inl hx, H.notMem_of_mem_bandSet hx⟩
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne i j with rfl | hi
      · rw [update_self]
        rcases H.endBand_mem hW hp with ⟨-, e, hn⟩ | ⟨h1, e, -⟩ <;> rw [e]
        · exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨_, mem_image_of_mem _ hp⟩), hn⟩
        · exact Or.inr (mem_image_of_mem φ (mem_image_of_mem W (H.scale_mem ⟨h1, hp.1.2⟩ hp.2)))
      · rw [update_of_ne hi]
        exact Or.inl ⟨Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hp⟩),
          fun hb => hi (H.mem_strand hp hb).1⟩
  · rintro (⟨hx | hx, hn⟩ | ⟨_, ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩, rfl⟩)
    · exact Or.inl hx
    · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hx
      refine Or.inr (mem_iUnion.2 ⟨i, p, hp, ?_⟩)
      rcases eq_or_ne i j with rfl | hi
      · rw [update_self]
        rcases lt_or_ge p.1 (1 - 3 * c₀) with h' | h'
        · exact H.endBand_left hW (by linarith [H.speed_mem.1]) hp.2
        · exact absurd (H.germ_mem ⟨h', hp.1.2⟩ hp.2) hn
      · rw [update_of_ne hi]
    · have hc := H.speed_mem
      have ht : 1 + c₀ * y ∈ Icc (1 - 3 * c₀) 1 :=
        ⟨by nlinarith [hy.1, hc.1], by nlinarith [hy.2, hc.1]⟩
      refine Or.inr (mem_iUnion.2 ⟨j, (1 + c₀ * y, s), ⟨⟨by linarith [ht.1, hc.2], ht.2⟩, hs⟩, ?_⟩)
      rw [update_self, H.endBand_mid hW (p := (1 + c₀ * y, s)) ht hs]
      congr 3
      field_simp [hc.1.ne']
      ring

/-- **An end band takes the place of a strand.**  The straight pieces of the band, of the arcs
outside `K` and of the closed components are straight pieces of the new components. -/
theorem exists_isLinkParam_endBand (hW : IsEndBand K h W) :
    ∃ a' : Fin m → ℝ × ℝ → Sbar × ℝ, IsLinkParam V c a' ∧ bandSystemSet c a' =
        (bandSystemSet c a \ φ '' K) ∪ φ '' (W '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1)) ∧
      ∀ (χ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ) (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
        ((∃ t₀ w e : ℝ, w ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
              t₀ + w * t ∈ Icc (-3 : ℝ) 0 ∧ φ (W (t₀ + w * t, e * s)) = χ (σ (t, s))) ∨
          ∃ (i : Fin m) (t₀ w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧
            ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, t₀ + w * t ∈ Icc (0 : ℝ) 1 ∧
              a i (t₀ + w * t, e * s) = χ (σ (t, s)) ∧ χ (σ (t, s)) ∉ φ '' K) →
        IsArcCrossStrip a' χ σ := by
  classical
  have hc := H.speed_mem
  have hes : ∀ {e s : ℝ}, |e| = 1 → s ∈ Icc (-1 : ℝ) 1 → e * s ∈ Icc (-1 : ℝ) 1 :=
    fun {e s} he hs => abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  refine ⟨_, H.isLinkParam.update_arc j (H.isArcParam_endBand hW) (H.disjoint_endBand hW),
    H.bandSystemSet_update_endBand hW, fun χ σ hσ => ?_⟩
  rcases hσ with ⟨t₀, w, e, hw, he, hi⟩ | ⟨i, t₀, w, e, hw, he, hi⟩
  · refine ⟨j, 1 + c₀ * t₀, c₀ * w, e, mul_ne_zero hc.1.ne' hw, he, fun t ht s hs => ?_⟩
    obtain ⟨hb, hv⟩ := hi t ht s hs
    have ht' : 1 + c₀ * t₀ + c₀ * w * t ∈ Icc (1 - 3 * c₀) 1 :=
      ⟨by nlinarith [hb.1, hc.1], by nlinarith [hb.2, hc.1]⟩
    refine ⟨by linarith [ht'.1, hc.2], ht'.2, ?_⟩
    rw [update_self, H.endBand_mid hW (p := (1 + c₀ * t₀ + c₀ * w * t, e * s)) ht' (hes he hs),
      ← hv]
    congr 3
    field_simp [hc.1.ne']
    ring
  · refine ⟨i, t₀, w, e, hw, he, fun t ht s hs => ?_⟩
    obtain ⟨hb, hv, hn⟩ := hi t ht s hs
    refine ⟨hb.1, hb.2, ?_⟩
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, ← hv]
      refine H.endBand_left hW (p := (t₀ + w * t, e * s)) ?_ (hes he hs)
      by_contra hlt
      exact hn (hv ▸ H.germ_mem ⟨by linarith [not_le.1 hlt, hc.1], hb.2⟩ (hes he hs))
    · rw [update_of_ne hij, hv]

variable [T2Space Sbar]

/-- **Along a family of end bands the class is constant.** -/
theorem mk_eq_of_bands {W : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hWs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W q.1 q.2) (hW : ∀ u, IsEndBand K h (W u))
    (L : ℝ → Link V)
    (hL : ∀ u, (L u).1 = (bandSystemSet c a \ φ '' K) ∪
      φ '' (W u '' (Icc (-3 : ℝ) 0 ×ˢ Icc (-1 : ℝ) 1))) :
    LinkClass.mk (L 0) = LinkClass.mk (L 1) := by
  classical
  have hc := H.speed_mem
  have hd := fun u => H.disjoint_endBand (hW u)
  have harc := fun u => H.isArcParam_endBand (hW u)
  refine Quot.sound ⟨n, m, fun _ => c, fun u => update a j (endBand φ (W u) c₀ (a j)),
    ⟨H.isLinkParam.isSmoothBandDeformation_const.1, fun k => ?_⟩,
    fun u _ => H.isLinkParam.update_arc j (harc u) (hd u), ?_, ?_⟩
  · rcases eq_or_ne k j with rfl | hk
    · simp only [update_self]
      set D : Set (ℝ × ℝ × ℝ) := univ ×ˢ bandRect
      rintro ⟨u₀, x₀, s₀⟩ ⟨-, hq⟩
      have hx : Continuous fun q : ℝ × ℝ × ℝ => q.2.1 := continuous_fst.comp continuous_snd
      rcases lt_or_ge x₀ (1 - c₀) with h' | h'
      · refine (H.isLinkParam.isSmoothBandDeformation_const.2 k (u₀, x₀, s₀)
          ⟨trivial, hq⟩).congr_of_eventuallyEq ?_ (H.endBand_left (hW u₀) h'.le hq.2)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt hx continuous_const).mem_nhds h')] with q hqD hq'
        exact H.endBand_left (hW q.1) (le_of_lt hq') hqD.2.2
      · have h'' : 1 - 3 * c₀ < x₀ := by linarith [hc.1]
        have hcd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => W q.1 ((q.2.1 - 1) / c₀, q.2.2) :=
          hWs.comp (contDiff_fst.prodMk ((((contDiff_fst.comp contDiff_snd).sub
            contDiff_const).div_const c₀).prodMk (contDiff_snd.comp contDiff_snd)))
        refine ((H.isOrientedBall.1.comp hcd.contMDiff) _).contMDiffWithinAt.congr_of_eventuallyEq
          ?_ (H.endBand_mid (hW u₀) ⟨h''.le, hq.1.2⟩ hq.2)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt continuous_const hx).mem_nhds h'')] with q hqD hq'
        exact H.endBand_mid (hW q.1) ⟨le_of_lt hq', hqD.2.1.2⟩ hqD.2.2
    · simp only [update_of_ne hk]
      exact H.isLinkParam.isSmoothBandDeformation_const.2 k
  · rw [hL 0, H.bandSystemSet_update_endBand (hW 0)]
  · rw [hL 1, H.bandSystemSet_update_endBand (hW 1)]

end IsEndIn

/-! ### Loops -/

/-- An embedded closed band of period `1` in the part `K` of the standard ball, off the axis. -/
structure IsLoopBand (K : Set (EuclideanSpace ℝ (Fin 3)))
    (ℓ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ ℓ
  periodic : ∀ x t, ℓ (x + 1, t) = ℓ (x, t)
  mem : ∀ x t, |t| ≤ 1 → ℓ (x, t) ∈ K ∩ standardBall
  inj : ∀ x t x' t', |t| ≤ 1 → |t'| ≤ 1 → ℓ (x, t) = ℓ (x', t') →
    t = t' ∧ ∃ k : ℤ, x' = x + k
  injective_fderiv : ∀ x t, |t| ≤ 1 → Injective (fderiv ℝ ℓ (x, t))
  ne_axis : ∀ x t, |t| ≤ 1 → ¬(ℓ (x, t) 0 = 0 ∧ ℓ (x, t) 1 = 0)

variable {ℓ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A loop band in a ball is a band family off the lines over the punctures. -/
theorem IsLoopBand.isBandFamily (hℓ : IsLoopBand K ℓ)
    (hφ : IsOrientedBall (thickenedOrientation o) φ) :
    IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun _ : Fin 1 => φ ∘ ℓ) := by
  refine ⟨fun _ => hφ.1.comp hℓ.contDiff.contMDiff, fun _ x t => congrArg φ (hℓ.periodic x t),
    fun _ x t ht => ?_, fun i i' x t x' t' ht ht' e => ⟨Subsingleton.elim i i', ?_⟩,
    fun _ x t _ => BoundarylessManifold.isInteriorPoint⟩
  · rw [mfderiv_comp (x, t) (hφ.1.mdifferentiable (by simp) _)
      (hℓ.contDiff.contMDiff.mdifferentiable (by simp) _), mfderiv_eq_fderiv]
    exact (hφ.bijective_mfderiv _).1.comp (hℓ.injective_fderiv x t ht)
  · exact hℓ.inj x t x' t' ht ht' (hφ.2.2 (hℓ.mem x t ht).2 (hℓ.mem x' t' ht').2 e)

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] in
theorem bandSet_comp_loop (φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ)
    (ℓ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    bandSet (fun _ : Fin 1 => φ ∘ ℓ) = φ '' (ℓ '' (univ ×ˢ Icc (-1) 1)) := by
  ext y
  constructor
  · rintro ⟨-, x, t, ht, rfl⟩
    exact ⟨_, ⟨(x, t), ⟨trivial, abs_le.1 ht⟩, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩, rfl⟩
    exact ⟨0, x, t, abs_le.2 ht, rfl⟩

/-- **A loop band may be added in a part of the ball which the link misses.** -/
theorem exists_isLinkParam_loop (hP : IsLinkParam V c a)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hax : ∀ p ∈ K, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0)
    (hd : Disjoint (bandSystemSet c a) (φ '' K)) (hℓ : IsLoopBand K ℓ) :
    IsLinkParam V (Fin.append c fun _ : Fin 1 => φ ∘ ℓ)
        (Fin.append a fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ)) ∧
      bandSystemSet (Fin.append c fun _ : Fin 1 => φ ∘ ℓ)
          (Fin.append a fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ)) =
        bandSystemSet c a ∪ φ '' (ℓ '' (univ ×ˢ Icc (-1) 1)) := by
  have hmem : bandSet (fun _ : Fin 1 => φ ∘ ℓ) ⊆ φ '' K := by
    rintro _ ⟨-, x, t, ht, rfl⟩
    exact mem_image_of_mem φ (hℓ.mem x t ht).1
  refine ⟨hP.append (isLinkParam_bands (hℓ.isBandFamily hφ) ?_) ?_, ?_⟩
  · intro y hy hV
    obtain ⟨i, x, t, ht, rfl⟩ := hy
    exact hℓ.ne_axis x t ht (hax _ (hℓ.mem x t ht).1 hV)
  · rw [bandSystemSet_bands]
    exact hd.mono_right hmem
  · rw [TangleStack.bandSystemSet_append, bandSystemSet_bands, bandSet_comp_loop]

/-- **Along a family of loop bands the class is constant.** -/
theorem mk_eq_of_loops [T2Space Sbar] (hP : IsLinkParam V c a)
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hax : ∀ p ∈ K, (φ p).1 ∈ V → p 0 = 0 ∧ p 1 = 0)
    (hd : Disjoint (bandSystemSet c a) (φ '' K)) {ℓ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hℓs : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => ℓ q.1 q.2) (hℓ : ∀ u, IsLoopBand K (ℓ u))
    (L : ℝ → Link V)
    (hL : ∀ u, (L u).1 = bandSystemSet c a ∪ φ '' (ℓ u '' (univ ×ˢ Icc (-1) 1))) :
    LinkClass.mk (L 0) = LinkClass.mk (L 1) := by
  refine Quot.sound ⟨_, _, fun u => Fin.append c fun _ : Fin 1 => φ ∘ ℓ u,
    fun _ => Fin.append a fun i : Fin 0 => (i.elim0 : ℝ × ℝ → Sbar × ℝ),
    TangleStack.isSmoothBandDeformation_append hP.isSmoothBandDeformation_const
      ⟨fun _ => hφ.1.comp hℓs.contMDiff, fun i => i.elim0⟩,
    fun u _ => (exists_isLinkParam_loop hP hφ hax hd (hℓ u)).1, ?_, ?_⟩
  · rw [hL 0, (exists_isLinkParam_loop hP hφ hax hd (hℓ 0)).2]
  · rw [hL 1, (exists_isLinkParam_loop hP hφ hax hd (hℓ 1)).2]

end Skein.RogerYang.Quantum
