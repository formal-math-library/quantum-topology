/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Tangle.MorseOneLevels
import Canon.Lemmas.Tangle.StrandArc
import Canon.Lemmas.Tangle.CollaredCurves
import Canon.Lemmas.Analysis.LevelOrder

/-!
# The arcs through a crossing of a tangle with one node

In a tangle without closed components whose diagram has no node, or whose only node is a
crossing, no velocity is horizontal, so that every arc is a strand.  At a crossing the two
branches lie on two different strands, which cross exactly once: the branch with the larger slope
is on the left of the other below the crossing and on its right above it.

* `TangleB.IsOneNode.hasNodeArcs_none`: without a node every arc is a strand.
* `TangleB.IsOneNode.hasNodeArcs_box`: the arcs through a crossing.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The height along an arc is a smooth function of the parameter. -/
private theorem contDiff_arc_height (T : TangleB a c) (i : Fin a) :
    ContDiff ℝ ∞ fun s => (T.arc i s).2.2 :=
  contDiff_snd.comp (contDiff_snd.comp (T.arc_contDiff i))

/-- The abscissa along an arc is a smooth function of the parameter. -/
private theorem contDiff_arc_fst (T : TangleB a c) (i : Fin a) :
    ContDiff ℝ ∞ fun s => (T.arc i s).1 :=
  contDiff_fst.comp (T.arc_contDiff i)

/-- The derivative of the height along an arc. -/
private theorem deriv_arc_height (T : TangleB a c) (i : Fin a) (t : ℝ) :
    deriv (fun s => (T.arc i s).2.2) t = (deriv (T.arc i) t).2.2 :=
  (T.hasDerivAt_arc_snd_snd i t).deriv

/-- The derivative of the abscissa along an arc. -/
private theorem deriv_arc_fst (T : TangleB a c) (i : Fin a) (t : ℝ) :
    deriv (fun s => (T.arc i s).1) t = (deriv (T.arc i) t).1 :=
  (Curve.deriv_fst ((T.arc_contDiff i).differentiable (by simp) t)).symm

/-- The height along a strand has a derivative of constant sign. -/
private theorem IsStrandArc.deriv_pos_or_neg {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) :
    (∀ t ∈ Icc (0 : ℝ) 1, 0 < deriv (fun s => (T.arc i s).2.2) t) ∨
      ∀ t ∈ Icc (0 : ℝ) 1, deriv (fun s => (T.arc i s).2.2) t < 0 := by
  cases d
  · exact Or.inl fun t ht => by
      rw [deriv_arc_height]
      simpa using h t ht
  · exact Or.inr fun t ht => by
      rw [deriv_arc_height]
      simpa using h t ht

/-- The direction of a strand is read off the sign of the vertical velocity at any of its
points. -/
private theorem IsStrandArc.eq_of_iff {T : TangleB a c} {i : Fin a} {d s : Bool}
    (h : T.IsStrandArc i d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s = true ↔ (deriv (T.arc i) t).2.2 < 0) : d = s := by
  have h0 := h t ht
  cases d <;> cases s <;> simp_all
  exact lt_asymm h0 hs

/-- A point of a strand strictly between the two faces of the box has its parameter strictly
between `0` and `1`. -/
private theorem IsStrandArc.mem_Ioo {T : TangleB a c} {i : Fin a} {d : Bool}
    (h : T.IsStrandArc i d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hz : (T.arc i t).2.2 ∈ Ioo 0 T.height) : t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := h.height_zero
  have h1 := h.height_one
  refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
  · rintro rfl
    cases d <;> simp_all
  · rintro rfl
    cases d <;> simp_all

/-- In a tangle without closed components whose diagram has no turning point, every arc is a
strand. -/
private theorem IsOneNode.exists_isStrandArc {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {g : Option (Gen RibbonCat.sig)} (h : T.IsOneNode z₀ x₀ L R g)
    (hg : ∀ s, g ≠ some (.cup s) ∧ g ≠ some (.cap s)) (i : Fin a) : ∃ d, T.IsStrandArc i d := by
  refine T.exists_isStrandArc i fun t ht h0 => ?_
  obtain ⟨-, s, hs | hs⟩ := h.proj_arc_eq_of_deriv_eq_zero ht h0
  · exact (hg s).1 hs
  · exact (hg s).2 hs

/-- Without a node, every arc of a tangle without closed components is a strand. -/
theorem IsOneNode.hasNodeArcs_none {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    (h : T.IsOneNode z₀ x₀ L R none) : T.HasNodeArcs z₀ x₀ none :=
  fun i => h.exists_isStrandArc (fun s => ⟨by simp, by simp⟩) i

/-- **The arcs through a crossing.**  In a tangle without closed components whose only node is a
crossing, every arc is a strand, and the two branches of the crossing lie on two different arcs,
which cross exactly once. -/
theorem IsOneNode.hasNodeArcs_box {T : TangleB a 0} {z₀ x₀ : ℝ} {L R : List Bool}
    {b : Bool × Bool × Bool} (h : T.IsOneNode z₀ x₀ L R (some (.box b))) :
    T.HasNodeArcs z₀ x₀ (some (.box b)) := by
  have hstrand : ∀ i, ∃ d, T.IsStrandArc i d :=
    fun i => h.exists_isStrandArc (fun s => ⟨by simp, by simp⟩) i
  refine ⟨hstrand, ?_⟩
  have hz₀ : z₀ ∈ Ioo 0 T.height := h.mem_Ioo (by simp)
  obtain ⟨j, hj, j', hj', hq, hq', hdepth, -, -, -, hslope, hp, hs, ht⟩ :
      T.IsCross (x₀, z₀) b.1 b.2.1 b.2.2 := h.node
  -- the two branches are points of arcs
  obtain ⟨A, τ₁, hτ₁, rfl⟩ | ⟨k, -, -⟩ := hj
  swap
  · exact k.elim0
  obtain ⟨B, τ₂, hτ₂, rfl⟩ | ⟨k, -, -⟩ := hj'
  swap
  · exact k.elim0
  have hAx : (T.arc A τ₁).1 = x₀ := congrArg Prod.fst hq
  have hAz : (T.arc A τ₁).2.2 = z₀ := congrArg Prod.snd hq
  have hBx : (T.arc B τ₂).1 = x₀ := congrArg Prod.fst hq'
  have hBz : (T.arc B τ₂).2.2 = z₀ := congrArg Prod.snd hq'
  obtain ⟨dA, hA⟩ := hstrand A
  obtain ⟨dB, hB⟩ := hstrand B
  have hdA : dA = b.2.1 := hA.eq_of_iff hτ₁ hs
  have hdB : dB = b.2.2 := hB.eq_of_iff hτ₂ ht
  have hAB : A ≠ B := by
    rintro rfl
    have e : τ₁ = τ₂ := hA.eq_of_height_eq hτ₁ hτ₂ (hAz.trans hBz.symm)
    rw [e] at hdepth
    exact hdepth rfl
  have hτ₁' : τ₁ ∈ Ioo (0 : ℝ) 1 := hA.mem_Ioo hτ₁ (by rwa [hAz])
  have hτ₂' : τ₂ ∈ Ioo (0 : ℝ) 1 := hB.mem_Ioo hτ₂ (by rwa [hBz])
  refine ⟨A, B, hAB, ⟨τ₁, hτ₁, hq⟩, hdA ▸ hA, hdB ▸ hB, ?_⟩
  -- the order of the two strands on their common levels
  have hcross := MorseReparam.cross_of_level_eq (T.contDiff_arc_height A) (T.contDiff_arc_fst A)
    (T.contDiff_arc_height B) (T.contDiff_arc_fst B) hA.deriv_pos_or_neg hB.deriv_pos_or_neg
    hτ₁' hτ₂' (hAz.trans hBz.symm) (hAx.trans hBx.symm)
    (by
      rw [deriv_arc_fst, deriv_arc_fst, deriv_arc_height, deriv_arc_height]
      exact hslope)
    (by
      intro t ht u hu hzu hne hxu
      have hpr : proj (T.arc A t) = proj (T.arc B u) := Prod.ext hxu hzu
      rcases h.arc_eq_or_proj_eq ht hu hpr with ⟨e, -⟩ | ⟨e, -⟩
      · exact hAB e
      · exact hne ((congrArg Prod.snd e).trans hAz.symm))
  intro t ht t' ht' he
  obtain ⟨h1, h2⟩ := hcross t ht t' ht' he
  refine ⟨fun hlt => h1 (by rwa [hAz]), fun hlt => h2 (by rwa [hAz]), fun hz => ?_⟩
  have e1 : t = τ₁ := hA.eq_of_height_eq ht hτ₁ (hz.trans hAz.symm)
  have e2 : t' = τ₂ := hB.eq_of_height_eq ht' hτ₂ ((he.symm.trans hz).trans hBz.symm)
  subst e1 e2
  refine ⟨hAx.trans hBx.symm, ?_⟩
  by_cases hb : b.1 = true
  · rw [if_pos hb]
    exact hp.1 hb
  · rw [if_neg hb]
    exact lt_of_le_of_ne (not_lt.1 fun hlt => hb (hp.2 hlt)) (Ne.symm hdepth)

end TangleB
