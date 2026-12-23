/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.Knot.Tangle.Category
import Canon.Lemmas.TangleSkeleton.Rescale

/-!
# The equivalence of tangles is symmetric and transitive

Two tangles that are vertical near their end points are equivalent, `Tangle.VerticalEquivalent`,
when a rescaling of the first in the directions of `x` and `z` is joined to the second by a
smooth family of such tangles with a fixed box and fixed end points. This file shows that the
relation is symmetric and transitive.

For the symmetry the family is run backwards and rescaled by the inverse rescaling; for the
transitivity the first family is rescaled by the second rescaling and followed by the second
family. In both cases the rescalings, which the definition constrains on the points of one
tangle only, are first replaced by rescalings of the whole box (`Tangle.exists_boxMap`), and
the arcs, which the definition constrains on the parameter interval `[0, 1]` only, are
continued as the target tangle asks (`Tangle.shiftArcs`).

## Main statements

* `Tangle.VerticalEquivalent.symm`, `Tangle.VerticalEquivalent.trans`.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace Tangle

variable {X : TangleSkeleton}

/-- A rescaling of the box keeps a tangle vertical near its end points. -/
theorem VerticalNearEnds.rescale {T : Tangle X} (hT : T.VerticalNearEnds) {w h w' h' : ℝ}
    (m : BoxMap w h w' h') (hw : T.width = w) (hh : T.height = h) :
    (T.rescale m hw hh).VerticalNearEnds := by
  obtain ⟨ε, hε, hv⟩ := hT
  exact ⟨ε, hε, fun j s hs => T.deriv_rescale_arc_apply m hw hh j (hv j s hs)⟩

/-- Other continuations of the arcs keep a tangle vertical near its end points. -/
theorem VerticalNearEnds.shiftArcs {T : Tangle X} (hT : T.VerticalNearEnds)
    (D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3)) (hD : ∀ j, ContDiff ℝ ∞ (D j))
    (hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0) : (T.shiftArcs D hD hD0).VerticalNearEnds := by
  obtain ⟨ε, hε, hv⟩ := hT
  refine ⟨min ε 1, lt_min hε one_pos, fun j s hs => ?_⟩
  have hs01 : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with hs | hs
    · exact ⟨hs.1, hs.2.trans (min_le_right _ _)⟩
    · exact ⟨by linarith [hs.1, min_le_right ε 1], hs.2⟩
  rw [T.deriv_shiftArcs_arc D hD hD0 j hs01]
  refine hv j s ?_
  rcases hs with hs | hs
  · exact Or.inl ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
  · exact Or.inr ⟨by linarith [hs.1, min_le_left ε 1], hs.2⟩

/-- Two smooth maps of the plane that agree on the strip `1 / 3 < u < 2 / 3` glue along the
line `u = 1 / 2` to a smooth map. -/
theorem contDiff_ite_of_eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A B : ℝ × ℝ → E} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAB : ∀ p : ℝ × ℝ, 1 / 3 < p.1 → p.1 < 2 / 3 → A p = B p) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => if p.1 ≤ 1 / 2 then A p else B p := by
  refine contDiff_iff_contDiffAt.2 fun p => ?_
  by_cases hp : p.1 < 2 / 3
  · refine hA.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hp] with q hq
    have hq2 : q.1 < 2 / 3 := hq
    by_cases hq' : q.1 ≤ 1 / 2
    · rw [if_pos hq']
    · rw [if_neg hq']
      exact (hAB q (by linarith [not_le.1 hq']) hq2).symm
  · refine hB.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show (1 / 2 : ℝ) < p.1 by linarith [not_lt.1 hp])] with q hq
    have hq2 : (1 / 2 : ℝ) < q.1 := hq
    rw [if_neg (not_le.2 hq2)]

/-- The equivalence of tangles is symmetric: the family of an equivalence, run backwards and
rescaled by the inverse of the rescaling of the box, is an equivalence in the other
direction. -/
theorem VerticalEquivalent.symm {T T' : Tangle X} (h : T.VerticalEquivalent T') :
    T'.VerticalEquivalent T := by
  obtain ⟨f, g, hf, hf', hg, hg', S, hS, H, h0, h1, hH, hHc, hHa⟩ := h
  obtain ⟨m, n, hm, hnφ, hnγ⟩ := exists_boxMap hf hf' hg hg' hS
  have hback : ∀ p, rescaleVec n.φ n.γ (S.toFun p) = T.toFun p := fun p => by
    rw [← hm p]
    exact (vec_congr (hnφ _) rfl (hnγ _)).trans (vec_apply_eq _)
  set D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j s => T.arc j s - rescaleVec n.φ n.γ (S.arc j s) with hD
  have hDs : ∀ j, ContDiff ℝ ∞ (D j) := fun j =>
    (T.arc_contDiff j).sub (contDiff_rescaleVec n.contDiff_φ n.contDiff_γ (S.arc_contDiff j))
  have hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0 := fun j s hs =>
    sub_eq_zero.2 (hback (.inr (j, ⟨s, hs⟩))).symm
  have e0 : H (1 - 0) = T' := by rw [sub_zero]; exact h1
  have e1 : H (1 - 1) = S := by rw [sub_self]; exact h0
  refine ⟨n.φ, n.γ, n.contDiff_φ, n.deriv_φ_pos, n.contDiff_γ, n.deriv_γ_pos,
    ((H (1 - 0)).rescale n (hH _).1 (hH _).2.1).shiftArcs D hDs hD0, fun p => ?_,
    fun u => ((H (1 - u)).rescale n (hH _).1 (hH _).2.1).shiftArcs D hDs hD0, rfl, ?_,
    fun u => ⟨rfl, rfl, ?_, ?_, ((hH _).2.2.2.2.rescale n _ _).shiftArcs D hDs hD0⟩,
    fun i => ?_, fun j => ?_⟩
  · rw [shiftArcs_toFun, rescale_toFun, e0]
    rfl
  · refine eq_of_fields_eq rfl rfl ?_ ?_ ?_ ?_
    · funext i z
      change rescaleVec n.φ n.γ ((H (1 - 1)).circ i z) = T.circ i z
      rw [e1]
      exact hback (.inl (i, z))
    · funext j s
      change rescaleVec n.φ n.γ ((H (1 - 1)).arc j s) + D j s = T.arc j s
      rw [e1]
      simp only [hD, add_sub_cancel]
    · funext k
      change n.φ ((H (1 - 1)).topX k) = T.topX k
      rw [e1]
      exact (topX_eq_of_toFun (fun p => (hback p).symm) k).symm
    · funext k
      change n.φ ((H (1 - 1)).bottomX k) = T.bottomX k
      rw [e1]
      exact (bottomX_eq_of_toFun (fun p => (hback p).symm) k).symm
  · funext k
    change n.φ ((H (1 - u)).topX k) = n.φ ((H (1 - 0)).topX k)
    rw [(hH _).2.2.1, (hH _).2.2.1]
  · funext k
    change n.φ ((H (1 - u)).bottomX k) = n.φ ((H (1 - 0)).bottomX k)
    rw [(hH _).2.2.2.1, (hH _).2.2.2.1]
  · exact contDiff_rescaleVec n.contDiff_φ n.contDiff_γ
      ((hHc i).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
  · exact (contDiff_rescaleVec n.contDiff_φ n.contDiff_γ
      ((hHa j).comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))).add
        ((hDs j).comp contDiff_snd)

/-- The equivalence of tangles is transitive: the family of a first equivalence, rescaled by
the rescaling of a second one, followed by the family of the second, is an equivalence. -/
theorem VerticalEquivalent.trans {T T' T'' : Tangle X} (h₁ : T.VerticalEquivalent T')
    (h₂ : T'.VerticalEquivalent T'') : T.VerticalEquivalent T'' := by
  obtain ⟨f₁, g₁, hf₁, hf₁', hg₁, hg₁', S₁, hS₁, H₁, h₁0, h₁1, hH₁, hH₁c, hH₁a⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hf₂', hg₂, hg₂', S₂, hS₂, H₂, h₂0, h₂1, hH₂, hH₂c, hH₂a⟩ := h₂
  obtain ⟨m, -, hm, -, -⟩ := exists_boxMap hf₂ hf₂' hg₂ hg₂' hS₂
  have hw : ∀ u, (H₁ u).width = T'.width := fun u => by rw [(hH₁ u).1, ← (hH₁ 1).1, h₁1]
  have hh : ∀ u, (H₁ u).height = T'.height := fun u => by
    rw [(hH₁ u).2.1, ← (hH₁ 1).2.1, h₁1]
  have htop : ∀ u k, m.φ ((H₁ u).topX k) = S₂.topX k := fun u k => by
    rw [(hH₁ u).2.2.1, ← (hH₁ 1).2.2.1, h₁1]
    exact (topX_eq_of_toFun (fun p => (hm p).symm) k).symm
  have hbot : ∀ u k, m.φ ((H₁ u).bottomX k) = S₂.bottomX k := fun u k => by
    rw [(hH₁ u).2.2.2.1, ← (hH₁ 1).2.2.2.1, h₁1]
    exact (bottomX_eq_of_toFun (fun p => (hm p).symm) k).symm
  -- a smooth step that is constant near `0` and near `1`
  set θ : ℝ → ℝ := fun u => Real.smoothTransition (3 * u - 1) with hθ
  have hθs : ContDiff ℝ ∞ θ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hθ0 : ∀ u, u ≤ 1 / 3 → θ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hθ1 : ∀ u, 2 / 3 ≤ u → θ u = 1 := fun u hu =>
    Real.smoothTransition.one_of_one_le (by linarith)
  -- the continuations of the arcs of the middle tangle
  set D : Fin X.arcs → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun j s => S₂.arc j s - rescaleVec m.φ m.γ (T'.arc j s) with hD
  have hDs : ∀ j, ContDiff ℝ ∞ (D j) := fun j =>
    (S₂.arc_contDiff j).sub (contDiff_rescaleVec m.contDiff_φ m.contDiff_γ (T'.arc_contDiff j))
  have hD0 : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, D j s = 0 := fun j s hs =>
    sub_eq_zero.2 (hm (.inr (j, ⟨s, hs⟩))).symm
  set K : ℝ → Tangle X := fun u => ((H₁ u).rescale m (hw u) (hh u)).shiftArcs D hDs hD0 with hK
  have hmid : K 1 = S₂ := by
    refine eq_of_fields_eq rfl rfl ?_ ?_ ?_ ?_
    · funext i z
      change rescaleVec m.φ m.γ ((H₁ 1).circ i z) = S₂.circ i z
      rw [h₁1]
      exact hm (.inl (i, z))
    · funext j s
      change rescaleVec m.φ m.γ ((H₁ 1).arc j s) + D j s = S₂.arc j s
      rw [h₁1]
      simp only [hD, add_sub_cancel]
    · funext k
      exact htop 1 k
    · funext k
      exact hbot 1 k
  set Hfam : ℝ → Tangle X := fun u => if u ≤ 1 / 2 then K (θ (2 * u)) else H₂ (θ (2 * u - 1))
    with hHfam
  have hfam0 : Hfam 0 = K 0 := by
    simp only [hHfam]
    rw [if_pos (by norm_num), hθ0 _ (by norm_num)]
  have hall : ∀ u, (Hfam u).width = S₂.width ∧ (Hfam u).height = S₂.height ∧
      (Hfam u).topX = S₂.topX ∧ (Hfam u).bottomX = S₂.bottomX ∧ (Hfam u).VerticalNearEnds := by
    intro u
    simp only [hHfam]
    split_ifs with hu
    · exact ⟨rfl, rfl, funext fun k => htop _ k, funext fun k => hbot _ k,
        ((hH₁ _).2.2.2.2.rescale m _ _).shiftArcs D hDs hD0⟩
    · exact hH₂ _
  refine ⟨m.φ ∘ f₁, m.γ ∘ g₁, m.contDiff_φ.comp hf₁, fun x => ?_, m.contDiff_γ.comp hg₁,
    fun z => ?_, Hfam 0, fun p => ?_, Hfam, rfl, ?_, fun u => ?_, fun i => ?_, fun j => ?_⟩
  · rw [((m.contDiff_φ.differentiable (by simp) (f₁ x)).hasDerivAt.comp x
      (hf₁.differentiable (by simp) x).hasDerivAt).deriv]
    exact mul_pos (m.deriv_φ_pos _) (hf₁' x)
  · rw [((m.contDiff_γ.differentiable (by simp) (g₁ z)).hasDerivAt.comp z
      (hg₁.differentiable (by simp) z).hasDerivAt).deriv]
    exact mul_pos (m.deriv_γ_pos _) (hg₁' z)
  · rw [hfam0]
    simp only [hK]
    rw [shiftArcs_toFun, rescale_toFun, h₁0, hS₁ p]
    rfl
  · simp only [hHfam]
    rw [if_neg (by norm_num), hθ1 _ (by norm_num)]
    exact h₂1
  · obtain ⟨a1, a2, a3, a4, a5⟩ := hall u
    obtain ⟨b1, b2, b3, b4, -⟩ := hall 0
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm, a5⟩
  · have e : (fun p : ℝ × ℝ => (Hfam p.1).circ i (Circle.exp p.2)) = fun p : ℝ × ℝ =>
        if p.1 ≤ 1 / 2 then rescaleVec m.φ m.γ ((H₁ (θ (2 * p.1))).circ i (Circle.exp p.2))
        else (H₂ (θ (2 * p.1 - 1))).circ i (Circle.exp p.2) := by
      funext p
      simp only [hHfam]
      split_ifs <;> rfl
    rw [e]
    refine contDiff_ite_of_eqOn (contDiff_rescaleVec m.contDiff_φ m.contDiff_γ
      ((hH₁c i).comp ((hθs.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)))
      ((hH₂c i).comp ((hθs.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const)).prodMk contDiff_snd)) fun p hp1 hp2 => ?_
    rw [hθ1 _ (by linarith), hθ0 _ (by linarith), h₂0]
    exact congrArg (fun T : Tangle X => T.circ i (Circle.exp p.2)) hmid
  · have e : (fun p : ℝ × ℝ => (Hfam p.1).arc j p.2) = fun p : ℝ × ℝ =>
        if p.1 ≤ 1 / 2 then rescaleVec m.φ m.γ ((H₁ (θ (2 * p.1))).arc j p.2) + D j p.2
        else (H₂ (θ (2 * p.1 - 1))).arc j p.2 := by
      funext p
      simp only [hHfam]
      split_ifs <;> rfl
    rw [e]
    refine contDiff_ite_of_eqOn ((contDiff_rescaleVec m.contDiff_φ m.contDiff_γ
      ((hH₁a j).comp ((hθs.comp (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd))).add
        ((hDs j).comp contDiff_snd))
      ((hH₂a j).comp ((hθs.comp ((contDiff_const.mul contDiff_fst).sub
        contDiff_const)).prodMk contDiff_snd)) fun p hp1 hp2 => ?_
    rw [hθ1 _ (by linarith), hθ0 _ (by linarith), h₂0]
    exact congrArg (fun T : Tangle X => T.arc j p.2) hmid

end Tangle
