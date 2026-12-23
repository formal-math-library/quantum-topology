/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.Supplements.GraphHQFT.Identity.Beads

/-!
# The arcs and coupons between a surface and the coupons at its marked points

The coupons that are inserted at the marked points of a surface leave a short arc between the
surface and each of them.  The cylinder over the surface is embedded in the collar up to the middle
of these coupons.  There the short arcs are the images of the segments over the marked points.

## Main results

* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_stub_eq`: the short arcs.
* `FurtherTheory.GraphHQFT.ColouredSurface.EndIso.exists_beadBox_eq_slice`: the halves of the
  coupons.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT Manifold
open FurtherTheorems.GraphHQFT (inward inward_inward inward_mem inward_level)
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredSurface.EndIso

variable {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool} {f : M.EndIso P o}
  {r : M.marks → ℝ} (hr : M.AreSizes fun a => 3 * r a) {c : f.Collar fun a => M.tile a (r a)}
  {n : ℕ} (e : M.marks ≃ Fin n) (hr' : M.AreSizes r)
  {j : M.bare.cylinderCobordism.W → P.space.W}
  (hj : ∀ t m, j (M.bare.slice t m) = c.map (halfLineMk (inward o t), m))

include hj

/-- The image of the segment over a marked point. -/
theorem map_segment (a : M.marks) {s t z : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    j ((M.cylinderGraph hr' e).graph.arc (e a) (s, t, z)) =
      c.map (halfLineMk (inward (f.tip a).2 t), M.tile a (r a) (s, z)) := by
  have h : ∀ e' : Bool, inward o (turned (e' == o) t) = inward e' t := fun e' => by
    cases e' <;> cases o <;> simp [inward, turned]
  refine (congrArg j (M.rise_cylinderGraph hr' e a (s, t) z)).trans ((hj _ _).trans ?_)
  rw [projIcc_of_mem _ (turned_mem ht), f.sign_eq, h]

/-- **The short arc** between the boundary and a new coupon is the image of the segment in the
cylinder, which is shortened. -/
theorem exists_stub_eq (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) : ∃ t ∈ Icc (0 : ℝ) 1,
    P.graph.arc (f.tip (e.symm i)).1
      (p.1, fromTip (f.tip (e.symm i)).2 (c.height ∘ stubHeight) p.2.1, p.2.2) =
        j ((M.cylinderGraph hr' e).graph.arc i (p.1, t, p.2.2)) ∧ (t = p.2.1 ∨
        ∃ e', (M.cylinderGraph hr' e).graph.tip (i, e') ∈
          (𝓡∂ (2 + 1)).boundary (M.cylinderGraph hr' e).space.W ∧
          j ((M.cylinderGraph hr' e).graph.tip (i, e')) ∈ (𝓡∂ (2 + 1)).interior P.space.W ∧
            |p.2.1 - level e'| < 1 / 2 ∧ |t - level e'| < 1 / 2) := by
  obtain ⟨a, rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  obtain ⟨h₀, h₁⟩ := inward_mem (e := (f.tip a).2) hp.2.1
  have hs₀ : 0 ≤ stubHeight (inward (f.tip a).2 p.2.1) :=
    (stubHeight_of_le (by norm_num)).symm.trans_le (strictMono_stubHeight.monotone h₀)
  have hs₁ := (strictMono_stubHeight.monotone h₁).trans_eq stubHeight_one
  have ht : fromTip (f.tip a).2 stubHeight p.2.1 ∈ Icc (0 : ℝ) 1 :=
    inward_mem ⟨hs₀, hs₁.trans (by norm_num)⟩
  refine ⟨_, ht, ?_, ?_⟩
  · rw [map_segment e hr' hj a ht, fromTip, fromTip, inward_inward, map_tile c a hp.1 hp.2.2 hs₀]
    rfl
  by_cases h : inward (f.tip a).2 p.2.1 ≤ 1 / 2
  · exact .inl (by rw [fromTip, stubHeight_of_le h, inward_inward])
  have h' := (stubHeight_of_le le_rfl).symm.trans_lt (strictMono_stubHeight (not_le.1 h))
  have hd : ∀ t : ℝ, |t - level (!(f.tip a).2)| = |inward (f.tip a).2 t - 1| := fun t => by
    cases (f.tip a).2
    · simp [inward, level]
    · simp [inward, level]
  refine .inr ⟨!(f.tip a).2, ?_, ?_, ?_, ?_⟩
  · have h : (M.sign a == !o) = !(f.tip a).2 := by
      rw [f.sign_eq]
      cases (f.tip a).2 <;> cases o <;> rfl
    exact h ▸ (congrArg (· ∈ (𝓡∂ (2 + 1)).boundary (M.cylinderGraph hr' e).space.W)
      ((M.cylinderEnd hr' e (!o)).apply_mark a)).mp ((M.cylinderEnd hr' e (!o)).mem_boundary a)
  · rw [← ModelWithCorners.compl_boundary]
    intro hb
    have hb' := (congrArg (· ∈ (𝓡∂ (2 + 1)).boundary P.space.W)
      (map_segment e hr' hj a (level_mem _))).mp hb
    have := halfLineCoord_eq_zero_of_mem_boundary c.isLocalDiffeomorph hb'
    rw [inward_level, Bool.xor_not_self, halfLineCoord_mk_of_nonneg (level_mem _).1] at this
    exact one_ne_zero this
  · rw [hd, abs_lt]
    constructor <;> linarith
  · rw [hd, fromTip, inward_inward, abs_lt]
    constructor <;> linarith

/-- The half of a new coupon on the side of the cylinder follows the segment. -/
theorem exists_beadBox_eq_slice (a : M.marks) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : inward o t ≤ 1 / 2) : ∃ t' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      beadBox hr c a (1 / 2, t, z) =
        j ((M.cylinderGraph hr' e).graph.arc (e a) (1 / 2, t', z)) := by
  have h₀ := (inward_mem (e := o) ht).1
  have ht' : inward (f.tip a).2 (3 / 4 + inward o t / 2) ∈ Icc (0 : ℝ) 1 :=
    inward_mem ⟨by linarith, by linarith⟩
  have h₁ : MarkedSurface.across a (1 / 2) = 1 / 2 := by
    rw [MarkedSurface.across]
    cases M.sign a <;> norm_num [turned]
  refine ⟨_, ht', fun z _ => ?_⟩
  rw [map_segment e hr' hj a ht', inward_inward,
    beadBox_apply hr c a ⟨by linarith [ht.1], by linarith [ht.2]⟩, h₁]

end ColouredSurface.EndIso

end FurtherTheory.GraphHQFT

end
