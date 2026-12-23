import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Flow
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Sets vertical in a region, and shifts along columns

A set is vertical on a region when it cannot tell apart two points of the region on one vertical
line. A shift of the points of some columns along their verticals inside a slab carries what lies
in a column to another height, and leaves unchanged every set that is vertical in that part of the
columns. Events of disjoint horizontal supports are exchanged in height by such shifts.

## Main definitions

* `Canon.VerticalOn X A`: in `A`, membership of `X` depends on the foot only.

## Main results

* `Canon.exists_columnShift`: the shift, as an ambient isotopy.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- In the region `A`, whether a point belongs to `X` depends on its first two coordinates only. -/
def VerticalOn (X A : Set E) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p 0 = q 0 → p 1 = q 1 → (p ∈ X ↔ q ∈ X)

namespace VerticalOn

variable {X Y A B : Set E}

/-- Verticality passes to smaller regions. -/
lemma mono (h : VerticalOn X A) (hBA : B ⊆ A) : VerticalOn X B :=
  fun p hp q hq => h p (hBA hp) q (hBA hq)

/-- Verticality passes to intersections. -/
lemma inter (hX : VerticalOn X A) (hY : VerticalOn Y A) : VerticalOn (X ∩ Y) A :=
  fun p hp q hq h0 h1 => and_congr (hX p hp q hq h0 h1) (hY p hp q hq h0 h1)

end VerticalOn

/-- For an amount `s` of compact support that depends on the foot only and an interval `[a, b]`
inside `(l, u)`, an ambient isotopy moves points along their verticals, adds `t * s` to the
heights whose way stays in `[a, b]`, and fixes the points outside `(l, u)` and over the zeros
of `s`. -/
theorem exists_columnShift {s : ℝ × ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hs' : HasCompactSupport s)
    {l a b u : ℝ} (hla : l < a) (hbu : b < u) :
    ∃ ψ : AmbientIsotopy, (∀ t p, ψ.toFun t p 0 = p 0 ∧ ψ.toFun t p 1 = p 1) ∧
      (∀ t (p : E), s (p 0, p 1) = 0 ∨ p 2 ∉ Ioo l u → ψ.toFun t p = p) ∧
      ∀ (t : ℝ) (p : E), (∀ v ∈ uIcc 0 t, p 2 + v * s (p 0, p 1) ∈ Icc a b) →
        ψ.toFun t p = p + (t * s (p 0, p 1)) • EuclideanSpace.single 2 1 := by
  set β : ℝ → ℝ := fun z => Real.smoothTransition ((z - l) / (a - l)) *
    Real.smoothTransition ((u - z) / (u - b)) with hβdef
  have hβ : ContDiff ℝ ∞ β :=
    (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
      (Real.smoothTransition.contDiff.comp (by fun_prop))
  have hβ1 : ∀ z ∈ Icc a b, β z = 1 := fun z hz => by
    simp only [β]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.1])),
      Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith [hz.2])),
      one_mul]
  have hβ0 : ∀ z, z ∉ Ioo l u → β z = 0 := fun z hz => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
    rcases hz with h | h
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  let V : E → E := fun p => (s (p 0, p 1) * β (p 2)) • EuclideanSpace.single 2 1
  have hk : ∀ k, ContDiff ℝ ∞ fun p : E => p k := contDiff_euclidean.1 contDiff_id
  have hV : ContDiff ℝ ∞ V :=
    ((hs.comp ((hk 0).prodMk (hk 1))).mul (hβ.comp (hk 2))).smul contDiff_const
  have hV' : HasCompactSupport V := by
    obtain ⟨r, hr⟩ := hs'.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (|r| + |r| + (|l| + |u|)))
      fun p hp => ?_
    by_contra hne
    have h1 : s (p 0, p 1) ≠ 0 := fun h => hne (by simp [V, h])
    have h2 : p 2 ∈ Ioo l u := by_contra fun h => hne (by simp [V, hβ0 _ h])
    have h3 := hr (subset_tsupport s (mem_support.2 h1))
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs] at h3
    refine hp ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have e : ‖p‖ ≤ |p 0| + |p 1| + |p 2| := by
      refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
      rw [← sq, ← sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg (p 2)]
    have : |p 2| ≤ |l| + |u| := abs_le.2
      ⟨by linarith [h2.1, neg_abs_le l, abs_nonneg u],
        by linarith [h2.2, le_abs_self u, abs_nonneg l]⟩
    dsimp only at h3
    linarith [h3.1, h3.2, le_abs_self r]
  obtain ⟨ψ, hψ, -⟩ := AmbientIsotopy.exists_flowsAlong hV hV'
  have hfix : ∀ j, j ≠ (2 : Fin 3) → ∀ t p, ψ.toFun t p j = p j := fun j hj t p => by
    have hd : ∀ v, HasDerivAt (fun v => ψ.toFun v p j) 0 v := fun v => by
      simpa [V, hj, Function.comp_def] using
        (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt v (hψ p v)
    have := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt) (fun v => (hd v).deriv) t 0
    simpa [ψ.map_zero] using this
  refine ⟨ψ, fun t p => ⟨hfix 0 (by decide) t p, hfix 1 (by decide) t p⟩, fun t p h => ?_,
    fun t p h => ?_⟩
  · refine hψ.toFun_eq_self hV hV' ?_ t
    rcases h with h | h
    · simp [V, h]
    · simp [V, hβ0 _ h]
  · obtain ⟨K, hK⟩ := (hV.of_le (by simp) : ContDiff ℝ 1 V).lipschitzWith_of_hasCompactSupport
      hV' one_ne_zero
    set c := s (p 0, p 1)
    let γ : ℝ → E := fun v => p + (v * c) • EuclideanSpace.single 2 1
    have hγ : ∀ v ∈ uIcc 0 t, HasDerivAt γ (V (γ v)) v := fun v hv => by
      have e : V (γ v) = c • EuclideanSpace.single 2 1 := by
        have hb : β (p 2 + v * c) = 1 := hβ1 _ (h v hv)
        simp [V, γ, hb, c]
      rw [e]
      exact ((((hasDerivAt_id v).mul_const c).smul_const
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add p).congr_deriv (by simp)
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hγ
      exact ODE_solution_unique (v := fun _ => V) (K := K) (fun _ => hK)
        (fun v _ => (hψ p v).continuousAt.continuousWithinAt)
        (fun v _ => (hψ p v).hasDerivWithinAt)
        (fun v hv => (hγ v hv).continuousAt.continuousWithinAt)
        (fun v hv => (hγ v (Ico_subset_Icc_self hv)).hasDerivWithinAt)
        (by simp [ψ.map_zero, γ]) (right_mem_Icc.2 ht)
    · rw [uIcc_of_ge ht] at hγ
      have hK' : LipschitzWith K fun x => -V x := hK.neg
      have hm : ∀ v ∈ Icc 0 (-t), -v ∈ Icc t 0 := fun v hv =>
        ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have := ODE_solution_unique (v := fun _ x => -V x) (K := K) (fun _ => hK')
        (f := fun v => ψ.toFun (-v) p) (g := fun v => γ (-v)) (a := 0) (b := -t)
        (fun v _ => ((hψ p (-v)).scomp v (hasDerivAt_neg v)).continuousAt.continuousWithinAt)
        (fun v _ => by
          simpa [Function.comp_def] using
            ((hψ p (-v)).scomp v (hasDerivAt_neg v)).hasDerivWithinAt)
        (fun v hv =>
          ((hγ _ (hm v hv)).scomp v (hasDerivAt_neg v)).continuousAt.continuousWithinAt)
        (fun v hv => by
          simpa [Function.comp_def] using
            ((hγ _ (hm v (Ico_subset_Icc_self hv))).scomp v (hasDerivAt_neg v)).hasDerivWithinAt)
        (by simp [ψ.map_zero, γ]) (right_mem_Icc.2 (by linarith : (0 : ℝ) ≤ -t))
      simpa using this

end Canon
