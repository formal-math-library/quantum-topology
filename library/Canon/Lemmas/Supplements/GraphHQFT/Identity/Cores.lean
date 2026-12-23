/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Beads
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Push

/-!
# The graph with coupons in a collar on the side of the manifold

A push off a collar keeps the coupons of a coloured cobordism.  Coupons are inserted in the arcs
that run in the collar.  What is left of an arc beyond them is the image of the arc under the push,
shortened, and so is the core of the half of a new coupon on that side.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.Beaded.exists_core_eq`: the rest of an arc.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_beadBox_eq_push`: half of a new coupon.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT Manifold
open FurtherTheorems.GraphHQFT (inward inward_inward inward_mem inward_level)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o}

/-- The arcs have the heights of the collar in their first half. -/
theorem Collar.height_mem {T : M.marks → ℝ × ℝ → M.M} (c : f.Collar T) (t : EuclideanHalfSpace 1) :
    c.height (halfLineCoord t) ∈ Icc (0 : ℝ) 1 :=
  ⟨c.height_zero.symm.trans_le (c.strictMono_height.monotone (halfLineCoord_nonneg t)),
    (c.height_lt _).le.trans (by norm_num)⟩

namespace Collar.Push

variable {T : M.marks → ℝ × ℝ → M.M} {c : f.Collar T} (D : c.Push)

/-- The coupons are not moved by the push. -/
theorem toFun_coupon (d : Fin P.graph.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    D.toFun (P.graph.coupon d p) = P.graph.coupon d p :=
  D.toFun_of_notMem _ fun ⟨⟨t, m⟩, h⟩ => c.notMem_coupon t m d ⟨p, hp, h.symm⟩

/-- The heights from one on are reached by the push. -/
theorem exists_shift_eq (m : M.M) {s : ℝ} (hs : 1 ≤ s) : ∃ t, D.shift (halfLineCoord t) = s := by
  have hs₀ : 0 ≤ s := zero_le_one.trans hs
  have hw : c.map (halfLineMk s, m) ∈ range D.toFun := by
    rw [D.range_toFun]
    rintro ⟨⟨t, m'⟩, ht, h⟩
    have ht : halfLineCoord t < 1 := ht
    rw [show t = halfLineMk s from congrArg Prod.fst (c.injective h),
      halfLineCoord_mk_of_nonneg hs₀] at ht
    exact hs.not_gt ht
  obtain ⟨w, hw⟩ := hw
  by_cases h : w ∈ range c.map
  · obtain ⟨⟨t, m'⟩, rfl⟩ := h
    rw [D.toFun_map] at hw
    have h₀ := D.shift_zero.symm.trans_le (D.strictMono_shift.monotone (halfLineCoord_nonneg t))
    have h₁ := congrArg halfLineCoord (congrArg Prod.fst (c.injective hw))
    rw [halfLineCoord_mk_of_nonneg (zero_le_one.trans h₀), halfLineCoord_mk_of_nonneg hs₀] at h₁
    exact ⟨t, h₁⟩
  · rw [D.toFun_of_notMem w h] at hw
    exact (h ⟨_, hw.symm⟩).elim

/-- The end of an arc at the surface, which the push moves into the interior. -/
theorem tip_mem (a : M.marks) : P.graph.tip (f.tip a) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
    D.toFun (P.graph.tip (f.tip a)) ∈ (𝓡∂ (2 + 1)).interior P.space.W := by
  have h : c.map (halfLineMk 0, T a (1 / 2, 0)) = P.graph.tip (f.tip a) := by
    refine (c.map_square a (1 / 2, 0) ⟨by norm_num, by norm_num⟩ _).trans ?_
    rw [halfLineCoord_mk_of_nonneg le_rfl, c.height_zero, RibbonGraph.tip]
    cases (f.tip a).2 <;> simp [inward, level]
  constructor
  · rw [← h, c.map_zero]
    refine P.space.range_union.subset ?_
    cases o
    exacts [.inl ⟨_, rfl⟩, .inr ⟨_, rfl⟩]
  · rw [← h, D.toFun_map, halfLineCoord_mk_of_nonneg le_rfl, D.shift_zero,
      ← ModelWithCorners.compl_boundary]
    intro hb
    have := halfLineCoord_eq_zero_of_mem_boundary c.isLocalDiffeomorph hb
    rw [halfLineCoord_mk_of_nonneg zero_le_one] at this
    exact one_ne_zero this

end Collar.Push

variable {r : M.marks → ℝ} {hr : M.AreSizes fun a => 3 * r a}
  {c : f.Collar fun a => M.tile a (r a)} (D : c.Push)

/-- The half of an arc next to an end is kept by the heights. -/
theorem Beaded.inward_lt {A : Finset M.marks} (B : Beaded hr c A) {b : Fin P.graph.arcs} {e : Bool}
    {t : ℝ} (ht : inward e (B.height b t) < 1 / 2) : inward e t < 1 / 2 := by
  have hn : ∀ t, inward (!e) t = 1 - inward e t := fun t => by cases e <;> simp [inward]
  by_contra! h
  have h' : inward (!e) t ≤ 1 / 2 := by rw [hn]; linarith
  by_cases hA : ∀ a ∈ A, f.tip a ≠ (b, !e)
  · rw [B.height_of_notMem b _ hA t h'] at ht
    exact h.not_gt ht
  push Not at hA
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨rfl, h₂⟩ := Prod.ext_iff.1 hA
  have h₃ := B.height_of_mem a ha t (by rwa [h₂])
  have h₄ := c.strictMono_coreHeight.monotone h'
  rw [c.coreHeight_of_ge le_rfl] at h₄
  rw [h₂, hn (B.height _ t)] at h₃
  linarith

variable (hr)

/-- **The rest of an arc of `P`** beyond the new coupons is its image under the push, where the arc
is shortened. -/
theorem Beaded.exists_core_eq {A : Finset M.marks} (hA : ∀ a, a ∈ A) (B : Beaded hr c A)
    (b : Fin P.graph.arcs) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
      B.graph.arc (B.core b) p = D.toFun (P.graph.arc b (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
        ∃ e, P.graph.tip (b, e) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∧
          D.toFun (P.graph.tip (b, e)) ∈ (𝓡∂ (2 + 1)).interior P.space.W ∧
            |p.2.1 - level e| < 1 / 2 ∧ |t - level e| < 1 / 2) := by
  have habs : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, |t - level e| = inward e t := fun e t ht => by
    cases e
    · simpa [level, inward] using ht.1
    · exact (abs_sub_comm t 1).trans (abs_of_nonneg (sub_nonneg.2 ht.2))
  have hm := B.height_mem (b := b) hp.2.1
  by_cases hw : P.graph.arc b (p.1, B.height b p.2.1, p.2.2) ∈ range c.map
  · obtain ⟨⟨t, m⟩, hw⟩ := hw
    obtain ⟨a, rfl, rfl, h₃⟩ := c.exists_of_map_eq t m b _ (B.core_mem hp b) hw
    have h₃ : B.height (f.tip a).1 p.2.1 = inward (f.tip a).2 (c.height (halfLineCoord t)) := h₃
    have h₄ : inward (f.tip a).2 (B.height (f.tip a).1 p.2.1) < 1 / 2 := by
      rw [h₃, inward_inward]
      exact c.height_lt _
    have h₅ := B.inward_lt h₄
    have h₆ := B.height_of_mem a (hA a) p.2.1 h₅.le
    rw [h₃, inward_inward] at h₆
    have h₇ := c.strictMono_coreHeight.monotone (inward_mem (e := (f.tip a).2) hp.2.1).1
    rw [← h₆, c.coreHeight_zero] at h₇
    obtain ⟨t', ht'⟩ := D.exists_shift_eq (a : M.M) ((by norm_num : (1 : ℝ) ≤ 5 / 4).trans
      (c.strictMono_height.le_iff_le.1 h₇))
    have h₈ := inward_mem (e := (f.tip a).2) (c.height_mem t')
    refine ⟨_, h₈, ?_, .inr ⟨(f.tip a).2,
      (D.tip_mem a).1, (D.tip_mem a).2, ?_, ?_⟩⟩
    · rw [B.arc_core, ← hw, ← c.map_square a (p.1, p.2.2) ⟨hp.1, hp.2.2⟩, D.toFun_map, ht',
        halfLineMk_coord]
    · rwa [habs _ _ hp.2.1]
    · rw [habs _ _ h₈, inward_inward]
      exact c.height_lt _
  · refine ⟨_, hm, (B.arc_core b p).trans (D.toFun_of_notMem _ hw).symm, ?_⟩
    obtain ⟨e, he⟩ : ∃ e, inward e p.2.1 ≤ 1 / 2 := (le_total p.2.1 (1 / 2)).elim
      (fun h => ⟨false, h⟩) fun h => ⟨true, by show 1 - p.2.1 ≤ 1 / 2; linarith⟩
    by_cases h : ∀ a ∈ A, f.tip a ≠ (b, e)
    · exact .inl (B.height_of_notMem b e h _ he)
    push Not at h
    obtain ⟨a, ha, h⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have h₁ := B.height_of_mem a ha _ he
    rcases he.lt_or_eq with he | he
    · refine .inr ⟨(f.tip a).2, (D.tip_mem a).1, (D.tip_mem a).2, ?_, ?_⟩
      · rwa [habs _ _ hp.2.1]
      · rw [habs _ _ hm, h₁]
        exact c.coreHeight_lt he
    · rw [he, c.coreHeight_of_ge le_rfl, ← he] at h₁
      left
      rw [← inward_inward (f.tip a).2 (B.height _ _), h₁, inward_inward]

/-- The half of a new coupon on the side of `P` follows the image of the arc. -/
theorem exists_beadBox_eq_push (a : M.marks) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : 1 / 2 ≤ inward o t) : ∃ t' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      beadBox hr c a (1 / 2, t, z) = D.toFun (P.graph.arc (f.tip a).1 (1 / 2, t', z)) := by
  obtain ⟨t', ht'⟩ := D.exists_shift_eq (a : M.M) (s := 3 / 4 + inward o t / 2) (by linarith)
  refine ⟨_, inward_mem (e := (f.tip a).2) (c.height_mem t'), fun z hz => ?_⟩
  have h₁ : MarkedSurface.across a (1 / 2) = 1 / 2 := by
    rw [MarkedSurface.across]
    cases M.sign a <;> norm_num [turned]
  rw [beadBox_apply hr c a ⟨by linarith [ht.1], by linarith [ht.2]⟩, h₁,
    ← c.map_square a (1 / 2, z) ⟨by norm_num, hz⟩, D.toFun_map, ht']

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
