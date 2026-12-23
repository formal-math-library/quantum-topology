import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Thin
import Mathlib.Topology.Order.IntermediateValue

/-!
# A thin cut near the edge is a graph

The part of a thin cut below the small height lies in the collar and is projected homeomorphically
to the part of the edge where the gauge is at least the width over the height.

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_project`
-/

noncomputable section

open Set Function Topology Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon.Sutured.CutCollar.Bounds

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {C : CutCollar P φ} {B : C.Bounds} {c ε : ℝ}

/-- The point of the collar over `x` at level `t` is on the cut below the height `c`. -/
structure IsOnCut (C : CutCollar P φ) (c ε : ℝ) (x : P.edge) (t : Ioo (-1 : ℝ) 1) : Prop where
  pos : 0 < t.1
  le : C.depth * t ≤ c
  eq : cutGauge φ (C.collar (x, t)) * (C.depth * t) = ε

namespace IsOnCut

variable {x : P.edge} {t : Ioo (-1 : ℝ) 1}

/-- Off the window the gauge of such a point is bounded below. -/
theorem le_gauge (h : IsOnCut C c ε x t) (hx : x ∉ range C.window) :
    C.width ^ 2 / 2 ≤ cutGauge φ (C.collar (x, t)) :=
  C.gauge_collar x t hx h.pos.le

/-- On the window it is the gauge of the edge. -/
theorem gauge_eq (h : IsOnCut C c ε x t) (hx : x ∈ range C.window) :
    cutGauge φ (C.collar (x, t)) = cutGauge φ x.1 := by
  simp only [cutGauge, C.apply_collar_of_mem hx h.pos.le]

/-- On the window the level is the width over the gauge. -/
theorem depth_mul_eq (h : IsOnCut C c ε x t) (hε : 0 < ε) (hx : x ∈ range C.window) :
    0 < cutGauge φ x.1 ∧ C.depth * t = ε / cutGauge φ x.1 := by
  have he := h.eq
  rw [h.gauge_eq hx] at he
  have hd : 0 < cutGauge φ x.1 := by
    rcases (Complex.normSq_nonneg (φ x.1 - 1)).lt_or_eq with h0 | h0
    · exact h0
    · rw [show cutGauge φ x.1 = 0 from h0.symm, zero_mul] at he
      exact absurd he hε.ne
  exact ⟨hd, by rw [eq_div_iff hd.ne', mul_comm]; exact he⟩

/-- Off the window the level is at most twice the width over its gauge bound. -/
theorem depth_mul_le (h : IsOnCut C c ε x t) (hx : x ∉ range C.window) :
    C.depth * t ≤ 2 * ε / C.width ^ 2 := by
  rw [le_div_iff₀ (pow_pos C.width_pos 2)]
  nlinarith [h.eq, mul_le_mul_of_nonneg_right (h.le_gauge hx)
    (mul_pos C.depth_pos h.pos).le]

end IsOnCut

namespace IsThin

variable (hB : B.IsThin c ε)
include hB

/-- The gauge of the edge is large off the window. -/
theorem div_lt_cutGauge {x : P.edge} (hx : x ∉ range C.window) : ε / c < cutGauge φ x.1 := by
  refine lt_of_lt_of_le ?_ (C.le_cutGauge_edge hx)
  rw [div_lt_iff₀ hB.height_pos]
  nlinarith [hB.width_height, hB.width_pos, mul_pos hB.height_pos (pow_pos C.width_pos 2)]

/-- A point of the edge of large gauge is the foot of one point of the cut below the height. -/
theorem exists_isOnCut (hφ : P.IsSheet φ) {x : P.edge} (hx : ε / c ≤ cutGauge φ x.1) :
    ∃ t, IsOnCut C c ε x t := by
  have hc := hB.height_pos
  have hd := C.depth_pos
  have hc1 : c / C.depth < 1 := by
    rw [div_lt_one hd]
    linarith [hB.height_lt_depth]
  have hcd : 0 < c / C.depth := div_pos hc hd
  let lev : ℝ → Ioo (-1 : ℝ) 1 := fun s => ⟨max 0 (min (c / C.depth) s),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt zero_lt_one (min_lt_of_left_lt hc1)⟩
  set f : ℝ → ℝ := fun s => cutGauge φ (C.collar (x, lev s)) * (C.depth * lev s)
  have hf : Continuous f := by
    have hlev : Continuous lev := by fun_prop
    exact ((contMDiff_cutGauge hφ.contMDiff).continuous.comp
      (C.isOpenEmbedding_collar.continuous.comp (continuous_const.prodMk hlev))).mul
        (continuous_const.mul (continuous_subtype_val.comp hlev))
  have hlev : ∀ s ∈ Icc 0 (c / C.depth), (lev s).1 = s := fun s hs => by
    simp [lev, min_eq_right hs.2, hs.1]
  have h0 : f 0 = 0 := by simp [f, hlev 0 ⟨le_rfl, hcd.le⟩]
  have h1 : ε ≤ f (c / C.depth) := by
    show ε ≤ cutGauge φ _ * _
    rw [hlev _ ⟨hcd.le, le_rfl⟩, mul_div_cancel₀ _ hd.ne']
    have hpos : 0 ≤ (lev (c / C.depth)).1 := le_max_left _ _
    by_cases hxw : x ∈ range C.window
    · rw [show cutGauge φ (C.collar (x, lev (c / C.depth))) = cutGauge φ x.1 by
        simp only [cutGauge, C.apply_collar_of_mem hxw hpos]]
      rwa [div_le_iff₀ hc] at hx
    · nlinarith [C.gauge_collar x _ hxw hpos, hB.width_height, hB.width_pos]
  obtain ⟨s, hs, hse⟩ := intermediate_value_Icc hcd.le hf.continuousOn
    (show ε ∈ Icc (f 0) (f (c / C.depth)) from ⟨h0.symm ▸ hB.width_pos.le, h1⟩)
  have hs0 : s ≠ 0 := fun h => hB.width_pos.ne (by rw [← hse, h, h0])
  refine ⟨lev s, ?_, ?_, hse⟩
  · rw [hlev s hs]
    exact lt_of_le_of_ne hs.1 hs0.symm
  · rw [hlev s hs, ← le_div_iff₀' hd]
    exact hs.2

/-- There is only one such point. -/
theorem isOnCut_unique {x : P.edge} {t t' : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε x t)
    (h' : IsOnCut C c ε x t') : t = t' := by
  refine Subtype.ext ?_
  by_cases hx : x ∈ range C.window
  · exact mul_left_cancel₀ C.depth_pos.ne'
      ((h.depth_mul_eq hB.width_pos hx).2.trans (h'.depth_mul_eq hB.width_pos hx).2.symm)
  · by_contra hne
    have habs : 0 < |(t : ℝ) - t'| := abs_pos.2 (sub_ne_zero.2 hne)
    have hd := C.depth_pos
    have hgl := h.le_gauge hx
    have key : cutGauge φ (C.collar (x, t)) * ((t : ℝ) - t') =
        t' * (cutGauge φ (C.collar (x, t')) - cutGauge φ (C.collar (x, t))) := by
      have := h.eq.trans h'.eq.symm
      refine mul_left_cancel₀ hd.ne' ?_
      linear_combination this
    have h1 : C.width ^ 2 / 2 * |(t : ℝ) - t'| ≤ t' * (B.speed * |(t : ℝ) - t'|) := by
      refine le_trans (mul_le_mul_of_nonneg_right hgl habs.le) ?_
      calc cutGauge φ (C.collar (x, t)) * |(t : ℝ) - t'|
          = |cutGauge φ (C.collar (x, t)) * ((t : ℝ) - t')| := by
            rw [abs_mul, abs_of_nonneg (show 0 ≤ cutGauge φ _ from Complex.normSq_nonneg _)]
        _ = t' * |cutGauge φ (C.collar (x, t')) - cutGauge φ (C.collar (x, t))| := by
            rw [key, abs_mul, abs_of_pos h'.pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact B.gauge_collar x t t')
            h'.pos.le
    have h2 : C.width ^ 2 / 2 ≤ t' * B.speed :=
      le_of_mul_le_mul_right (by linarith) habs
    nlinarith [hB.height_speed, h'.le, B.one_le_speed, mul_pos hd (pow_pos C.width_pos 2),
      mul_le_mul_of_nonneg_left h2 hd.le]

/-- The foot of a point of the cut has large gauge, above the bound below the height. -/
theorem gauge_of_isOnCut {x : P.edge} {t : Ioo (-1 : ℝ) 1} (h : IsOnCut C c ε x t) :
    ε / c ≤ cutGauge φ x.1 ∧ (C.depth * t < c ↔ ε / c < cutGauge φ x.1) := by
  have hc := hB.height_pos
  by_cases hx : x ∈ range C.window
  · obtain ⟨hd, he⟩ := h.depth_mul_eq hB.width_pos hx
    have hle := h.le
    rw [he, div_le_iff₀ hd] at hle
    refine ⟨by rw [div_le_iff₀ hc]; linarith, ?_⟩
    rw [he, div_lt_iff₀ hd, div_lt_iff₀ hc]
    constructor <;> intro <;> linarith
  · refine ⟨(hB.div_lt_cutGauge hx).le, iff_of_true ?_ (hB.div_lt_cutGauge hx)⟩
    refine lt_of_le_of_lt (h.depth_mul_le hx) ?_
    rw [div_lt_iff₀ (pow_pos C.width_pos 2)]
    linarith [hB.width_height, hB.width_pos]

/-- The cut below the height is projected homeomorphically to the part of the edge of large
gauge. -/
theorem exists_project [T2Space N] (hφ : P.IsSheet φ) :
    ∃ e : {z // 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0} ≃ₜ
        {x : P.edge // ε / c ≤ cutGauge φ x.1},
      ∀ z, ∃ t, IsOnCut C c ε (e z).1 t ∧ C.collar ((e z).1, t) = z.1 := by
  have hd := C.depth_pos
  set A : Set N := {z | 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0}
  have hA : IsCompact A := by
    refine P.isCompact_side.of_isClosed_subset ?_ fun z hz => hz.1
    exact (isClosed_le continuous_const P.continuous_height).inter
      ((isClosed_le P.continuous_height continuous_const).inter
        (isClosed_eq (P.continuous_cutHeight hφ.contMDiff.continuous ε) continuous_const))
  have hmem : ∀ z : A, ∃ p, C.collar p = z.1 := fun z =>
    C.mem_range_collar z z.2.1 (lt_of_le_of_lt z.2.2.1 (by linarith [hB.height_lt_depth,
      hB.height_pos]))
  choose p hp using hmem
  have hon : ∀ z : A, IsOnCut C c ε (p z).1 (p z).2 := fun z => by
    have hh : P.height z.1 = C.depth * (p z).2 := by rw [← hp z, C.height_collar]
    have he : cutGauge φ z.1 * P.height z.1 - ε = 0 := z.2.2.2
    have hpos : 0 < P.height z.1 := lt_of_le_of_ne z.2.1 fun h => by
      rw [← h] at he
      linarith [hB.width_pos, mul_zero (cutGauge φ z.1)]
    refine ⟨?_, hh ▸ z.2.2.1, ?_⟩
    · exact pos_of_mul_pos_right (hh ▸ hpos) hd.le
    · rw [hp z, ← hh]
      linarith
  let f : A → {x : P.edge // ε / c ≤ cutGauge φ x.1} := fun z =>
    ⟨(p z).1, (hB.gauge_of_isOnCut (hon z)).1⟩
  have hpc : Continuous p := C.isOpenEmbedding_collar.isEmbedding.continuous_iff.2
    (continuous_subtype_val.congr fun z => (hp z).symm)
  have hfc : Continuous f := hpc.fst.subtype_mk _
  have hinj : Injective f := fun z z' hzz => by
    have h1 : (p z).1 = (p z').1 := congrArg Subtype.val hzz
    have h2 : (p z).2 = (p z').2 := hB.isOnCut_unique (hon z) (h1 ▸ hon z')
    exact Subtype.ext (by rw [← hp z, ← hp z', Prod.ext h1 h2])
  have hsurj : Surjective f := fun x => by
    obtain ⟨t, ht⟩ := hB.exists_isOnCut hφ x.2
    have hh := C.height_collar x.1 t
    have hz : C.collar (x.1, t) ∈ A := ⟨hh ▸ (mul_pos hd ht.pos).le, hh ▸ ht.le, by
      show cutGauge φ _ * _ - ε = 0
      rw [hh, ht.eq, sub_self]⟩
    refine ⟨⟨_, hz⟩, Subtype.ext ?_⟩
    exact congrArg Prod.fst (C.isOpenEmbedding_collar.injective (hp ⟨_, hz⟩))
  have : CompactSpace {z // 0 ≤ P.height z ∧ P.height z ≤ c ∧ P.cutHeight φ ε z = 0} :=
    isCompact_iff_compactSpace.1 hA
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hfc,
    fun z => ⟨(p z).2, hon z, hp z⟩⟩

end IsThin

end Canon.Sutured.CutCollar.Bounds

end
