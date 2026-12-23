/-
A link of the half-plane with one marked point: two loops which cross.
-/
import Canon.Lemmas.Skein.MarkedLinkMap
import Canon.Lemmas.Skein.MarkedLinkStack
import Canon.Lemmas.MixedLemmas.Skein.EdgeChart
import Canon.Lemmas.MixedLemmas.Skein.LoopBand

/-!
# Two loops over one marked point

Over the marked point `(0, 5)` of the half-plane there are two loops.  One leaves the vertical line
over this point at the height `log 4` and comes back at the height `log 6`, the other one leaves it
at the height `log 3` and comes back at the height `log 5`.

## Main definition

* `MixedLemmas.Skein.Loop.twoLoops`: the link of the two loops.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.SurfaceDiagram.Parabolas _root_.Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein.Loop

/-- The second loop: the loop about the boundary point `(0, 4)`, moved up by one. -/
def upLoop (p : ℝ × ℝ) : EuclideanHalfSpace 2 × ℝ :=
  Prod.map (slideFlow 1 1) (id : ℝ → ℝ) (loop 4 p)

/-- The half-plane moved up by one has the point `(0, 5)` in the place of `(0, 4)`. -/
theorem slideFlow_eq_b₀_iff {x : EuclideanHalfSpace 2} : slideFlow 1 1 x = b₀ ↔ x = bpt 4 := by
  constructor
  · intro hx
    have h := congrArg (slideFlow 1 (-1)) hx
    rw [← slideFlow_add, neg_add_cancel, slideFlow_zero] at h
    exact h.trans ((slideFlow_bpt 1 (-1) 5).trans (congrArg bpt (by norm_num)))
  · rintro rfl
    exact (slideFlow_bpt 1 1 4).trans (congrArg bpt (by norm_num))

/-- The second loop is a link of the half-plane with the marked point `(0, 5)`. -/
theorem isMarkedLinkParam_upLoop : IsMarkedLinkParam (𝓡∂ 2) B₀
    (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) (fun _ : Fin 1 => upLoop) := by
  have hinv : ∀ x, slideFlow 1 (-1) (slideFlow 1 1 x) = x := fun x => by
    rw [← slideFlow_add, neg_add_cancel, slideFlow_zero]
  have hd : ∀ x, Function.Injective (mfderiv (𝓡∂ 2) (𝓡∂ 2) (slideFlow 1 1) x) := fun x => by
    have h := mfderiv_comp x ((contMDiff_slideFlow_apply 1 (-1)).mdifferentiableAt (by simp))
      ((contMDiff_slideFlow_apply 1 1).mdifferentiableAt (by simp))
    rw [show slideFlow 1 (-1) ∘ slideFlow 1 1 = id from funext hinv, mfderiv_id] at h
    exact Function.LeftInverse.injective fun v => (DFunLike.congr_fun h v).symm
  have h := IsMarkedLinkParam.map (B' := B₀) (contMDiff_slideFlow_apply 1 1)
    (Function.LeftInverse.injective hinv) hd (fun x => ?_) (fun x => slideFlow_eq_b₀_iff)
    (isMarkedLinkParam_loop (k := 4) (b := 4) (by norm_num) (by norm_num))
  · rwa [show (fun i => Prod.map (slideFlow 1 1) (id : ℝ → ℝ) ∘
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) i) = Fin.elim0 from
        funext fun i => i.elim0] at h
  · rw [Surface.HalfSpace.mem_boundary_iff, Surface.HalfSpace.mem_boundary_iff, slideFlow_val_zero]

/-- The two loops do not meet. -/
theorem disjoint_loops : Disjoint (loop 5 '' bandRect) (upLoop '' bandRect) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
  have e0 : loopX q = loopX p := by
    have h : (slideFlow 1 1 (HalfPlaneBand.pt (loopX q) (loopY 4 q))).1 0 =
        (HalfPlaneBand.pt (loopX p) (loopY 5 p)).1 0 :=
      congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 0) e
    rwa [slideFlow_val_zero, HalfPlaneBand.pt_val_zero, HalfPlaneBand.pt_val_zero,
      max_eq_left (loopX_nonneg hp), max_eq_left (loopX_nonneg hq)] at h
  have e1 : loopY 4 q + 1 = loopY 5 p := by
    have h : (slideFlow 1 1 (HalfPlaneBand.pt (loopX q) (loopY 4 q))).1 1 =
        (HalfPlaneBand.pt (loopX p) (loopY 5 p)).1 1 :=
      congrArg (fun x : EuclideanHalfSpace 2 × ℝ => x.1.1 1) e
    rwa [slideFlow_val_one, HalfPlaneBand.pt_val_one, HalfPlaneBand.pt_val_one, one_mul] at h
  have e2 := Real.log_injOn_pos (exp_loopZ_pos (k := 4) (by norm_num) (sq_le_one hq))
    (exp_loopZ_pos (k := 5) (by norm_num) (sq_le_one hp)) (congrArg Prod.snd e)
  obtain ⟨t, s⟩ := p
  obtain ⟨t', s'⟩ := q
  obtain ⟨hs0, hs1⟩ : s ∈ Icc (-1 : ℝ) 1 := hp.2
  obtain ⟨hs0', hs1'⟩ : s' ∈ Icc (-1 : ℝ) 1 := hq.2
  unfold loopX at e0
  unfold loopY at e1
  dsimp only at e0 e1 e2
  set u := 1 - 2 * t
  set v := 1 - 2 * t'
  -- the second coordinate of the point to which both slide down
  set a := u * (1 + s / 8) with ha
  have h1 : v * (1 + s' / 8) = a - 1 := by linear_combination e1 - e2
  have h2 : (1 + s / 8) ^ 2 - (1 + s' / 8) ^ 2 = 2 * a - 1 := by
    linear_combination -e0 + (u * (1 + s / 8) + a) * ha - (v * (1 + s' / 8) + (a - 1)) * h1
  have ha0 : 1 / 4 ≤ a := by nlinarith
  have ha1 : a ≤ 3 / 4 := by nlinarith
  have hu : 0 ≤ u ∧ u ≤ 8 / 7 * a := by
    have h3 : 0 ≤ u := by
      by_contra h
      nlinarith
    exact ⟨h3, by nlinarith⟩
  have hv : 0 ≤ -v ∧ -v ≤ 8 / 7 * (1 - a) := by
    have h3 : 0 ≤ -v := by
      by_contra h
      nlinarith
    exact ⟨h3, by nlinarith⟩
  have h3 := pow_le_pow_left₀ hu.1 hu.2 3
  have h4 := pow_le_pow_left₀ hv.1 hv.2 3
  nlinarith [mul_nonneg (sub_nonneg.2 ha0) (sub_nonneg.2 ha1)]

/-- The bands of the two loops. -/
theorem isMarkedLinkParam_loops : IsMarkedLinkParam (𝓡∂ 2) B₀
    (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) ![loop 5, upLoop] := by
  have h5 : IsMarkedLinkParam (𝓡∂ 2) B₀ (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      (fun _ : Fin 1 => loop 5) := isMarkedLinkParam_loop (by norm_num) (by norm_num)
  have h := h5.append isMarkedLinkParam_upLoop (by
    rw [HalfPlaneBand.bandSystemSet_single, HalfPlaneBand.bandSystemSet_single]
    exact disjoint_loops)
  convert h using 1
  exact funext fun j => by fin_cases j <;> rfl

/-- The two loops as a link of the half-plane with the marked point `(0, 5)`. -/
def twoLoops : MarkedLink (𝓡∂ 2) B₀ :=
  ⟨_, _, _, _, _, isMarkedLinkParam_loops, rfl⟩

/-- The points of the two loops. -/
theorem twoLoops_val : twoLoops.1 = loop 5 '' bandRect ∪ upLoop '' bandRect := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, -⟩ | hx : x ∈ bandSystemSet (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanHalfSpace 2 × ℝ)
      ![loop 5, upLoop] := hx
    · exact i.elim0
    · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx
      fin_cases j
      exacts [Or.inl ⟨p, hp, rfl⟩, Or.inr ⟨p, hp, rfl⟩]
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    exacts [Or.inr (mem_iUnion.2 ⟨0, p, hp, rfl⟩), Or.inr (mem_iUnion.2 ⟨1, p, hp, rfl⟩)]

/-- The loop about the boundary point `(0, k)` passes over it at two heights. -/
theorem bpt_mem_loop_iff {k h : ℝ} :
    (bpt k, h) ∈ loop k '' bandRect ↔ h = Real.log (k - 1) ∨ h = Real.log (k + 1) := by
  have e0 : (loop k (0, 0)).2 = Real.log (k - 1) := by
    show Real.log _ = _
    norm_num
  have e1 : (loop k (1, 0)).2 = Real.log (k + 1) := by
    show Real.log _ = _
    norm_num
  constructor
  · rintro ⟨⟨t, s⟩, hp, e⟩
    have hb : (loop k (t, s)).1 = bpt k := congrArg Prod.fst e
    have h0 : loopX (t, s) = 0 := by
      have h1 : (HalfPlaneBand.pt (loopX (t, s)) (loopY k (t, s))).1 0 = (bpt k).1 0 :=
        congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) hb
      rwa [HalfPlaneBand.pt_val_zero, max_eq_left (loopX_nonneg hp), bpt_val_zero] at h1
    have h01 := (loopX_eq_zero_iff hp).1 h0
    obtain rfl : s = 0 := ((loop_fst_eq_bpt_iff hp h01).1 hb).trans (by simp)
    rw [← show (loop k (t, 0)).2 = h from congrArg Prod.snd e]
    rcases h01 with h1 | h1 <;> obtain rfl : t = _ := h1
    exacts [Or.inl e0, Or.inr e1]
  · rintro (rfl | rfl)
    · exact ⟨(0, 0), mk_zero_mem_bandRect (by norm_num), Prod.ext (loop_fst_zero (Or.inl rfl)) e0⟩
    · exact ⟨(1, 0), mk_zero_mem_bandRect (by norm_num), Prod.ext (loop_fst_zero (Or.inr rfl)) e1⟩

/-- The two loops pass over the marked point at four heights. -/
theorem mem_twoLoops_iff {h : ℝ} : (b₀, h) ∈ twoLoops.1 ↔
    h = Real.log 3 ∨ h = Real.log 4 ∨ h = Real.log 5 ∨ h = Real.log 6 := by
  have h1 : (b₀, h) ∈ loop 5 '' bandRect ↔ h = Real.log 4 ∨ h = Real.log 6 := by
    have h2 := bpt_mem_loop_iff (k := 5) (h := h)
    rwa [show (5 : ℝ) - 1 = 4 by norm_num, show (5 : ℝ) + 1 = 6 by norm_num] at h2
  have h2 : (b₀, h) ∈ upLoop '' bandRect ↔ h = Real.log 3 ∨ h = Real.log 5 := by
    have h3 := bpt_mem_loop_iff (k := 4) (h := h)
    rw [show (4 : ℝ) - 1 = 3 by norm_num, show (4 : ℝ) + 1 = 5 by norm_num] at h3
    rw [← h3]
    constructor
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, Prod.ext (slideFlow_eq_b₀_iff.1 (congrArg Prod.fst e))
        (show (upLoop p).2 = h from congrArg Prod.snd e)⟩
    · rintro ⟨p, hp, e⟩
      exact ⟨p, hp, Prod.ext (slideFlow_eq_b₀_iff.2 (congrArg Prod.fst e))
        (show (loop 4 p).2 = h from congrArg Prod.snd e)⟩
  rw [twoLoops_val, mem_union, h1, h2]
  tauto

end MixedLemmas.Skein.Loop
