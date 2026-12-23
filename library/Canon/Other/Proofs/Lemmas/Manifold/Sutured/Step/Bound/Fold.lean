import Canon.Other.Proofs.Lemmas.Analysis.StairFold
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.DoubleSum

/-!
# Folding a double sum back onto the two sheets

In the box about the crossing the fold of the smoothed cross, done over each point of the crossing
curve, carries the double sum continuously onto the two sheets. It is the identity outside the
square of the windows and one-to-one except on the middles of the smoothed arcs, which are copies
of the crossing curve and go onto it.

## Main definitions

* `Canon.Sutured.Piece.middles`

## Main results

* `Canon.Sutured.Piece.IsLiftedPair.exists_fold`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ ψ : N → ℂ} {v : N → ℝ} {V : Set N} {w r : ℝ}

/-- The middles of the two smoothed arcs over the crossing curve. -/
def middles (P : Piece N) (w r : ℝ) (v : N → ℝ) (φ ψ : N → ℂ) : Set N :=
  {x | x ∈ P.doubleSum w v φ ψ ∧ x ∈ P.crossBox φ ψ r ∧ turn (φ x) + turn (ψ x) = 0}

/-- The fold of the double sum onto the sheets. -/
theorem IsLiftedPair.exists_fold (hd : P.IsLiftedPair φ ψ v V) (hw : 0 < w) (hwr : w < r)
    (hr4 : r ≤ 1 / 4)
    (e : P.crossBox φ ψ r ≃ₜ ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r)
    (he : ∀ x, ((e x).2 : ℝ × ℝ) = (turn (φ x.1), turn (ψ x.1)) ∧
      (P.height x.1 = 0 ↔ P.height (e x).1.1 = 0)) :
    ∃ M : N → N, ContinuousOn M (P.doubleSum w v φ ψ) ∧
      (∀ x ∈ P.doubleSum w v φ ψ, M x ∈ P.sheet φ ∪ P.sheet ψ ∧
        (P.height (M x) = 0 ↔ P.height x = 0) ∧
        (M x ∈ P.sheet φ ∩ P.sheet ψ ↔ x ∈ P.middles w r v φ ψ) ∧
        (x ∉ P.crossBox φ ψ r → M x = x)) ∧
      (∀ x ∈ P.doubleSum w v φ ψ, ∀ y ∈ P.doubleSum w v φ ψ,
        M x ∉ P.sheet φ ∩ P.sheet ψ → M x = M y → x = y) ∧
      ∀ x ∈ P.middles w r v φ ψ, ∀ y ∈ P.middles w r v φ ψ,
        turn (φ x) = turn (φ y) → M x = M y → x = y := by
  classical
  have hw4 : w ≤ 1 / 4 := hwr.le.trans hr4
  set L := P.doubleSum w v φ ψ
  set τ : N → ℝ × ℝ := fun x => (turn (φ x), turn (ψ x))
  obtain ⟨U₁, U₂, hU₁, hU₂, hU⟩ := exists_isOpen_turns hd.isSheet_left hd.isSheet_right hw.le hwr
    (hr4.trans (by norm_num))
  have hnorm : ∀ q : ℝ × ℝ, ‖q‖ = max |q.1| |q.2| := fun q => rfl
  have hdiff : ∀ {x}, x ∈ L → |riseWindow w (τ x).1 - riseWindow w (τ x).2| = 1 / 2 :=
    fun {x} hx => (hd.mem_doubleSum_iff hw hw4 hx.1).1 hx
  have hzero : ∀ {z : ℂ}, ‖z‖ = 1 → (turn z = 0 ↔ z = 1) := fun hz =>
    ⟨eq_one_of_turn_eq_zero hz, fun h => by simp [h, turn]⟩
  have hfold : ∀ (x : N), x ∈ L → x ∈ P.crossBox φ ψ r → foldCross (τ x) ∈ ball (0 : ℝ × ℝ) r :=
    fun x hx hxb => mem_ball_zero_iff.2 ((norm_foldCross_le hw (hdiff hx)).trans_lt
      (by rw [hnorm]; exact max_lt hxb.2.1 hxb.2.2))
  let M : N → N := fun x =>
    if h : x ∈ L ∧ x ∈ P.crossBox φ ψ r then
      (e.symm ((e ⟨x, h.2⟩).1, ⟨foldCross (τ x), hfold x h.1 h.2⟩)).1
    else x
  have hτM : ∀ q, τ (e.symm q).1 = q.2.1 := fun q => by
    rw [show τ (e.symm q).1 = ((e (e.symm q)).2 : ℝ × ℝ) from (he _).1.symm, e.apply_symm_apply]
  have hMin : ∀ {x} (hx : x ∈ L) (hb : x ∈ P.crossBox φ ψ r),
      M x = (e.symm ((e ⟨x, hb⟩).1, ⟨foldCross (τ x), hfold x hx hb⟩)).1 := fun hx hb =>
    dif_pos ⟨hx, hb⟩
  have hMout : ∀ {x}, x ∉ P.crossBox φ ψ r → M x = x := fun hb => dif_neg fun h => hb h.2
  have hoff : ∀ {x}, x ∈ L → x ∈ U₂ → (τ x).1 = 0 ∨ (τ x).2 = 0 := fun {x} hx hx₂ =>
    (abs_riseWindow_sub_eq_half_iff hw ((hU x hx.1).2.1 hx₂)).1 (hdiff hx)
  have hid : ∀ {x}, x ∈ L → x ∈ U₂ → M x = x := fun {x} hx hx₂ => by
    by_cases hb : x ∈ P.crossBox φ ψ r
    · rw [hMin hx hb]
      have h2 : (⟨foldCross (τ x), hfold x hx hb⟩ : ball (0 : ℝ × ℝ) r) = (e ⟨x, hb⟩).2 :=
        Subtype.ext (by rw [(he ⟨x, hb⟩).1]; exact foldCross_eq_self (hoff hx hx₂))
      rw [h2, Prod.mk.eta, e.symm_apply_apply]
    · exact hMout hb
  have hbox₁ : ∀ {x}, x ∈ L → (x ∈ U₁ ↔ x ∈ P.crossBox φ ψ r) := fun {x} hx =>
    ⟨fun h => ⟨hx.1, (hU x hx.1).1.1 h⟩, fun h => (hU x hx.1).1.2 h.2⟩
  refine ⟨M, fun x hx => ?_, fun x hx => ?_, fun x hx y hy hnot hxy => ?_,
    fun x ⟨hx, hxb, hxs⟩ y ⟨hy, hyb, hys⟩
    hτe hxy => ?_⟩
  · by_cases hb : x ∈ P.crossBox φ ψ r
    · refine continuousWithinAt_inter (hU₁.mem_nhds ((hbox₁ hx).2 hb)) |>.1
        ((continuousOn_iff_continuous_domRestrict.2 ?_) x ⟨hx, (hbox₁ hx).2 hb⟩)
      have hmem : ∀ z : ↥(L ∩ U₁), (z : N) ∈ P.crossBox φ ψ r := fun z => (hbox₁ z.2.1).1 z.2.2
      have hι : Continuous fun z : ↥(L ∩ U₁) => (⟨z, hmem z⟩ : P.crossBox φ ψ r) :=
        continuous_subtype_val.subtype_mk _
      have hτc : Continuous fun z : ↥(L ∩ U₁) => τ z :=
        (continuous_subtype_val.comp (continuous_snd.comp (e.continuous.comp hι))).congr
          fun z => (he _).1
      refine (continuous_subtype_val.comp (e.symm.continuous.comp
        ((continuous_fst.comp (e.continuous.comp hι)).prodMk
          (Continuous.subtype_mk (f := fun z : ↥(L ∩ U₁) => foldCross (τ z)) ?_
            fun z => hfold z z.2.1 (hmem z))))).congr
        fun z => (hMin z.2.1 (hmem z)).symm
      refine continuous_iff_continuousAt.2 fun z => ?_
      refine ContinuousAt.comp (f := fun z : ↥(L ∩ U₁) => τ z) (continuousAt_foldCross ?_)
        hτc.continuousAt
      rcases smoothedCrossing_cases hw (hdiff z.2.1) with h | h
      · exact h.1.ne'
      · exact h.1.ne
    · have hx₂ : x ∈ U₂ := (hU x hx.1).2.2 fun h =>
        hb ⟨hx.1, h.1.trans_lt hwr, h.2.trans_lt hwr⟩
      exact continuousWithinAt_inter (hU₂.mem_nhds hx₂) |>.1
        (continuousWithinAt_id.congr (fun z hz => hid hz.1 hz.2) (hid hx hx₂))
  · by_cases hb : x ∈ P.crossBox φ ψ r
    · set q : ↥(P.sheet φ ∩ P.sheet ψ) × ball (0 : ℝ × ℝ) r :=
        ((e ⟨x, hb⟩).1, ⟨foldCross (τ x), hfold x hx hb⟩)
      set y := e.symm q
      have hyeq : M x = y.1 := hMin hx hb
      have hy : τ y.1 = foldCross (τ x) := hτM q
      have hn₁ := hd.isSheet_left.norm_eq_one y.1 y.2.1
      have hn₂ := hd.isSheet_right.norm_eq_one y.1 y.2.1
      refine ⟨?_, ?_, ?_, fun h => absurd hb h⟩
      · rw [hyeq]
        exact (foldCross_fst_eq_zero_or (τ x)).imp
          (fun h => ⟨y.2.1, (hzero hn₁).1 (by rwa [← hy] at h)⟩)
          fun h => ⟨y.2.1, (hzero hn₂).1 (by rwa [← hy] at h)⟩
      · rw [hyeq, (he y).2, e.apply_symm_apply]
        exact (he ⟨x, hb⟩).2.symm
      · rw [hyeq]
        refine ⟨fun h => ⟨hx, hb, foldCross_eq_zero_iff.1 (hy.symm.trans ?_)⟩,
          fun h => ?_⟩
        · simp [τ, h.1.2, h.2.2, turn]
        · have h0 := hy.trans (foldCross_eq_zero_iff.2 h.2.2)
          exact ⟨⟨y.2.1, (hzero hn₁).1 (congrArg Prod.fst h0)⟩,
            y.2.1, (hzero hn₂).1 (congrArg Prod.snd h0)⟩
    · have hx₂ : x ∈ U₂ := (hU x hx.1).2.2 fun h =>
        hb ⟨hx.1, h.1.trans_lt hwr, h.2.trans_lt hwr⟩
      have hMx := hMout hb
      refine ⟨?_, by rw [hMx], ?_, fun _ => hMx⟩
      · rw [hMx]
        exact (hoff hx hx₂).imp
          (fun h => ⟨hx.1, (hzero (hd.isSheet_left.norm_eq_one x hx.1)).1 h⟩)
          fun h => ⟨hx.1, (hzero (hd.isSheet_right.norm_eq_one x hx.1)).1 h⟩
      · rw [hMx]
        refine ⟨fun h => absurd ⟨hx.1, ?_, ?_⟩ hb, fun h => absurd h.2.1 hb⟩ <;>
          simp [h.1.2, h.2.2, turn, hw.trans hwr]
  · have hbox : ∀ {z} (hz : z ∈ L) (hb : z ∈ P.crossBox φ ψ r), M z ∈ P.crossBox φ ψ r :=
      fun hz hb => by rw [hMin hz hb]; exact Subtype.coe_prop _
    by_cases hxb : x ∈ P.crossBox φ ψ r
    · by_cases hyb : y ∈ P.crossBox φ ψ r
      · have h := e.symm.injective (Subtype.ext
          ((hMin hx hxb).symm.trans (hxy.trans (hMin hy hyb))))
        obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        have hne : foldCross (τ x) ≠ 0 := fun h0 => hnot (by
          have h' : τ (M x) = 0 := by rw [hMin hx hxb, hτM]; exact h0
          have hs : 0 ≤ P.height (M x) := (hbox hx hxb).1
          exact ⟨⟨hs, (hzero (hd.isSheet_left.norm_eq_one _ hs)).1 (congrArg Prod.fst h')⟩,
            hs, (hzero (hd.isSheet_right.norm_eq_one _ hs)).1 (congrArg Prod.snd h')⟩)
        have hq := eq_of_foldCross_eq hw (hdiff hx) (hdiff hy) (congrArg Subtype.val h2) hne
        exact congrArg Subtype.val (e.injective (a₁ := ⟨x, hxb⟩) (a₂ := ⟨y, hyb⟩)
          (Prod.ext h1 (Subtype.ext (by rw [(he _).1, (he _).1]; exact hq))))
      · exact absurd (hMout hyb ▸ hxy ▸ hbox hx hxb) hyb
    · by_cases hyb : y ∈ P.crossBox φ ψ r
      · exact absurd (hMout hxb ▸ hxy.symm ▸ hbox hy hyb) hxb
      · rwa [hMout hxb, hMout hyb] at hxy
  · have h := e.symm.injective (Subtype.ext
      ((hMin hx hxb).symm.trans (hxy.trans (hMin hy hyb))))
    refine congrArg Subtype.val (e.injective (a₁ := ⟨x, hxb⟩) (a₂ := ⟨y, hyb⟩)
      (Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_)))
    rw [(he _).1, (he _).1]
    exact Prod.ext hτe (show turn (ψ x) = turn (ψ y) by linarith)

end Canon.Sutured.Piece

end
