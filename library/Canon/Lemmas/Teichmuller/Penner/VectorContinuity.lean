/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.LambdaVectors
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# The horocycle vectors depend continuously on the lambda lengths

The vector of each cusp built from lambda lengths is an algebraic function of them, and in
particular continuous on the positive lambda lengths.

## Main statements

* `Teichmuller.continuous_vec_shear`: the developing vectors are continuous in the shears.
* `Teichmuller.continuous_pennerVec`: the horocycle vectors are continuous in the lambda lengths.
-/

open FareySet FareySet.IdealTriangulation FareySet.Developing

namespace Teichmuller

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} (T : IdealTriangulation G p cusp ι)

/-- The developing vectors are continuous in the shear parameters. -/
theorem continuous_vec_shear {X : Type*} [TopologicalSpace X] {s : X → ι → ℝ}
    (hs : ∀ i, Continuous fun x => s x i) (B : BaseFace T) (c : C) :
    Continuous fun x => vec B (s x) c := by
  induction h : rank B c using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hc : IsBase B c
    · have e : ∀ x y, vec B (s x) c = vec B (s y) c := fun x y => by
        rw [vec, vec, dif_pos hc, dif_pos hc]
      rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
      · exact continuous_of_discreteTopology
      · exact (continuous_const (y := vec B (s x₀) c)).congr fun x => e x₀ x
    · have hs' := parent_spec B hc
      obtain ⟨hp, hq, hr⟩ := rank_lt B hs'.1 hs'.2.1 hs'.2.2.1 hs'.2.2.2.1 hs'.2.2.2.2.1
        hs'.2.2.2.2.2
      have e1 := ih _ (h ▸ hp) (parentFst B hc) rfl
      have e2 := ih _ (h ▸ hq) (parentSnd B hc) rfl
      have e3 := ih _ (h ▸ hr) (parentApex B hc) rfl
      have e : ∀ x, vec B (s x) c = (s x (parentLabel B hc) *
          hdet (vec B (s x) (parentApex B hc)) (vec B (s x) (parentFst B hc))) •
            vec B (s x) (parentSnd B hc) +
          hdet (vec B (s x) (parentApex B hc)) (vec B (s x) (parentSnd B hc)) •
            vec B (s x) (parentFst B hc) := fun x => by
        conv_lhs => rw [vec]
        rw [dif_neg hc]
      simp only [e, hdet]
      have := hs (parentLabel B hc)
      fun_prop

/-- The shear parameters are continuous in positive lambda lengths. -/
theorem continuous_pennerShear (i : ι) :
    Continuous fun lam : ι → {r : ℝ // 0 < r} => pennerShear T (fun e => (lam e : ℝ)) i := by
  have hel : ∀ a b, Continuous fun lam : ι → {r : ℝ // 0 < r} =>
      edgeLength T (fun e => (lam e : ℝ)) a b := fun a b => by
    unfold edgeLength
    cases T.label s(a, b) with
    | none => exact continuous_const
    | some e => exact continuous_subtype_val.comp (continuous_apply e)
  unfold pennerShear
  split_ifs with h
  · exact ((hel _ _).mul (hel _ _)).div ((hel _ _).mul (hel _ _)) fun lam =>
      (mul_pos (edgeLength_pos T (fun e => (lam e).2) _ _)
        (edgeLength_pos T (fun e => (lam e).2) _ _)).ne'
  · exact continuous_const

/-- **The horocycle vectors are continuous in the lambda lengths.** -/
theorem continuous_pennerVec (B : BaseFace T) (c : C) :
    Continuous fun lam : ι → {r : ℝ // 0 < r} => pennerVec T (fun e => (lam e : ℝ)) B c := by
  have hv := fun d => continuous_vec_shear T (fun i => continuous_pennerShear T i) B d
  have hh : ∀ a b, Continuous fun lam : ι → {r : ℝ // 0 < r} =>
      |hdet (vec B (pennerShear T fun e => (lam e : ℝ)) a)
        (vec B (pennerShear T fun e => (lam e : ℝ)) b)| := fun a b => by
    have := hv a
    have := hv b
    simp only [hdet]
    fun_prop
  have hel : ∀ a b, Continuous fun lam : ι → {r : ℝ // 0 < r} =>
      edgeLength T (fun e => (lam e : ℝ)) a b := fun a b => by
    unfold edgeLength
    cases T.label s(a, b) with
    | none => exact continuous_const
    | some e => exact continuous_subtype_val.comp (continuous_apply e)
  obtain ⟨-, e1, e2, e3⟩ := (exists_isCorner T B c).choose_spec.choose_spec
  have hscale : Continuous fun lam : ι → {r : ℝ // 0 < r} =>
      pennerScale T (fun e => (lam e : ℝ)) B c := by
    unfold pennerScale cornerScale
    refine Real.continuous_sqrt.comp ((((hel _ _).mul (hel _ _)).div (hel _ _) fun lam =>
      (edgeLength_pos T (fun e => (lam e).2) _ _).ne').mul ((hh _ _).div ((hh _ _).mul (hh _ _))
        fun lam => (mul_pos (abs_hdet_pos T (fun e => (lam e).2) B e1)
          (abs_hdet_pos T (fun e => (lam e).2) B (T.isEdge_comm.mp e3))).ne'))
  exact hscale.smul (hv c)

end Teichmuller
