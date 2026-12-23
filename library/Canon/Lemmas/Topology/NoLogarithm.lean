/-
Functions without a logarithm on sets that a two-sided point does not cut.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Tietze

/-!
# Functions without a logarithm

A circle carries a function without zeros that has no continuous logarithm.  So does each connected
set that a point with two sides does not cut: the function turns once round zero on one side of the
point.

## Main results

* `Topology.exists_forall_not_eqOn_exp`
-/

open Set Complex

namespace Topology

variable {X : Type*} [TopologicalSpace X]

/-- **A function without a logarithm.**  Let `x` be a point of a connected set `S` whose rest is
connected, such that near `x` the points of `S` are on two sides of `x`.  Then a function that turns
once round zero on one of the sides has no logarithm on `S`. -/
theorem exists_forall_not_eqOn_exp [NormalSpace X] [T1Space X] {K S W : Set X} {h : X → ℝ} {x : X}
    (hK : IsClosed K) (hS : S ⊆ K) (hx : x ∈ S) (hc : IsPreconnected (S \ {x})) (hW : IsOpen W)
    (hxW : x ∈ W) (hh : ContinuousOn h W) (hz : ∀ y ∈ K ∩ W, h y = 0 ↔ y = x)
    (h₁ : x ∈ closure {y ∈ S ∩ W | 0 < h y}) (h₂ : x ∈ closure {y ∈ S ∩ W | h y < 0}) :
    ∃ g : C(X, ℂ), (∀ y ∈ K, g y ≠ 0) ∧
      ∀ θ : X → ℂ, ContinuousOn θ S → ¬ EqOn (fun y => exp (θ y)) g S := by
  classical
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed hW.isClosed_compl
    (isClosed_singleton (x := x)) (disjoint_compl_left_iff_subset.2 (singleton_subset_iff.2 hxW))
  replace hf1 : f x = 1 := hf1 rfl
  let A : Set X := {y ∈ W | 0 < h y}
  let t : X → ℂ := fun y => 2 * Real.pi * I * f y
  have ht : Continuous t := by fun_prop
  have hfr {y} (hy : y ∈ K) (hyA : y ∈ frontier A) (hyx : y ≠ x) : f y = 0 := by
    by_contra hfy
    have hyW : y ∈ W := by_contra fun h => hfy (hf0 h)
    have hA : IsOpen A := hh.isOpen_inter_preimage hW isOpen_Ioi
    have h1 : ¬ 0 < h y := fun h => hyA.2 (hA.interior_eq.symm ▸ ⟨hyW, h⟩)
    have h2 : h y < 0 := (not_lt.1 h1).lt_of_ne fun h => hyx ((hz y ⟨hy, hyW⟩).1 h)
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hyA.1 _ (hh.isOpen_inter_preimage hW isOpen_Iio)
      ⟨hyW, h2⟩
    exact lt_asymm hz1.2 hz2.2
  have hu : ContinuousOn (A.piecewise (fun y => exp (t y)) 1) K :=
    ContinuousOn.piecewise (fun y hy => by
      rcases eq_or_ne y x with rfl | hyx
      · simp [t, hf1]
      · simp [t, hfr hy.1 hy.2 hyx]) (by fun_prop) continuousOn_const
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK ⟨_, hu.domRestrict⟩
  have hgu {y} (hy : y ∈ K) : g y = A.piecewise (fun y => exp (t y)) 1 y :=
    DFunLike.congr_fun hg ⟨y, hy⟩
  refine ⟨g, fun y hy => ?_, fun θ hθ he => ?_⟩
  · rw [hgu hy, piecewise]
    split_ifs
    exacts [exp_ne_zero _, one_ne_zero]
  have hψ : ContinuousOn (fun y => θ y - A.piecewise t 0 y) (S \ {x}) :=
    (hθ.mono sdiff_subset).sub (ContinuousOn.piecewise (fun y hy => by
      simp [t, hfr (hS hy.1.1) hy.2 hy.1.2]) ht.continuousOn continuousOn_const)
  have h3 {y} (hy : y ∈ S \ {x}) : exp (θ y - A.piecewise t 0 y) = 1 := by
    rw [Complex.exp_sub, show exp (θ y) = g y from he hy.1, hgu (hS hy.1), piecewise, piecewise]
    split_ifs <;> simp
  have h4 {y z} (hy : y ∈ S \ {x}) (hz : z ∈ S \ {x}) := isCoveringMap_exp.constOn_of_comp hc hψ
    (fun a ha b hb => Subtype.ext ((h3 ha).trans (h3 hb).symm)) hy hz
  have h5 {T : Set X} {k : X → ℂ} (hk : Continuous k) (hT : T ⊆ S) (hxT : x ∈ closure T)
      (h : EqOn θ k T) : θ x = k x :=
    h.of_subset_closure (hθ.mono (insert_subset hx hT)) hk.continuousOn (subset_insert _ _)
      (insert_subset hxT subset_closure) (mem_insert _ _)
  obtain ⟨a, ha⟩ := closure_nonempty_iff.1 ⟨x, h₂⟩
  have hne {y} (hy : h y ≠ 0) : y ≠ x := fun h => hy (h ▸ (hz x ⟨hS hx, hxW⟩).2 rfl)
  have h6 : θ x = θ a := h5 continuous_const (fun y hy => hy.1.1) h₂ fun y hy => by
    simpa [A, hy.2.not_gt, ha.2.not_gt] using h4 ⟨hy.1.1, hne hy.2.ne⟩ ⟨ha.1.1, hne ha.2.ne⟩
  have h7 : θ x = t x + θ a := h5 (k := fun y => t y + θ a) (by fun_prop) (fun y hy => hy.1.1) h₁
    fun y hy => sub_eq_iff_eq_add'.1 (by
      simpa [A, hy.2, ha.2.not_gt, hy.1.2] using h4 ⟨hy.1.1, hne hy.2.ne'⟩ ⟨ha.1.1, hne ha.2.ne⟩)
  simpa [t, hf1] using h6.symm.trans h7

end Topology
