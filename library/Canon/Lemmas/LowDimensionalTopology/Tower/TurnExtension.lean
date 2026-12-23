/-
Turns of a part of a solid torus continued over it.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.TietzeExtension

/-!
# Turns of a part of a solid torus

A closed preconnected part of a solid torus is moved in the solid torus by a family of maps that
begins and ends with the inclusion.  The angle of a point winds the same number of times along all
its tracks, so the family continues to one of the whole solid torus that begins and ends with the
identity.

## Main results

* `LowDimensionalTopology.Tower.exists_turnExtension`

This file contains auxiliary lemmas only.
-/

open Set Metric Topology unitInterval

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **A turn continues over a solid torus.** -/
theorem exists_turnExtension {V : Type*} [TopologicalSpace V]
    (e : V ≃ₜ Circle × closedBall (0 : ℂ) 1) {T : Set V} (hT : IsClosed T)
    (hTp : IsPreconnected T) {R : V × I → V} (hR : ContinuousOn R (T ×ˢ univ))
    (h₀ : ∀ v ∈ T, R (v, 0) = v) (h₁ : ∀ v ∈ T, R (v, 1) = v) :
    ∃ F : C(V × I, V), (∀ v, F (v, 0) = v) ∧ (∀ v, F (v, 1) = v) ∧
      EqOn F R (T ×ˢ univ) := by
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace V := e.symm.compactSpace
  have : T2Space V := e.symm.t2Space
  have : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.1 hTp
  have hRT : Continuous fun q : I × T => R ((q.2 : V), q.1) :=
    hR.comp_continuous (by fun_prop) fun q => ⟨q.2.2, trivial⟩
  -- the angle along the tracks
  let P : C(I × T, Circle) :=
    ⟨fun q => (e (R ((q.2 : V), q.1))).1 * ((e (q.2 : V)).1)⁻¹,
      ((continuous_fst.comp (e.continuous.comp hRT))).mul
        ((continuous_fst.comp (e.continuous.comp
          (continuous_subtype_val.comp continuous_snd))).inv)⟩
  have hP₀ : ∀ b : T, P (0, b) = Circle.exp ((ContinuousMap.const T (0 : ℝ)) b) := fun b => by
    simp [P, h₀ b b.2]
  let L := Circle.isCoveringMap_exp.liftHomotopy P _ hP₀
  have hL : ∀ q, Circle.exp (L q) = P q := fun q =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts P _ hP₀) q
  have hL₀ : ∀ b, L (0, b) = 0 := fun b =>
    Circle.isCoveringMap_exp.liftHomotopy_zero P _ hP₀ b
  -- at the end it is one whole number of turns
  obtain ⟨a, ha, hend⟩ : ∃ a : ℝ, Circle.exp a = 1 ∧ ∀ b, L (1, b) = a := by
    by_cases hne : Nonempty T
    · obtain ⟨b₀⟩ := hne
      have hP₁ : ∀ b : T, P (1, b) = 1 := fun b => by simp [P, h₁ b b.2]
      refine ⟨L (1, b₀), (hL _).trans (hP₁ _), fun b => ?_⟩
      exact congrFun (Circle.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun b => L (1, b))
        (g₂ := fun _ => L (1, b₀)) (by fun_prop) (by fun_prop)
        (funext fun b => ((hL _).trans (hP₁ b)).trans ((hL _).trans (hP₁ b₀)).symm) b₀ rfl) b
    · exact ⟨0, Circle.exp_zero, fun b => (hne ⟨b⟩).elim⟩
  classical
  let S : Set (V × I) := T ×ˢ univ ∪ univ ×ˢ {0} ∪ univ ×ˢ {1}
  have hSc : IsClosed S := ((hT.prod isClosed_univ).union
    (isClosed_univ.prod isClosed_singleton)).union (isClosed_univ.prod isClosed_singleton)
  have h10 : (1 : I) ≠ 0 := one_ne_zero
  -- the number of turns on the closed part and the two ends
  let φ : V × I → ℝ := fun q => if q.2 = 0 then 0 else if q.2 = 1 then a else
    if h : q.1 ∈ T then L (q.2, ⟨q.1, h⟩) else 0
  have hφ : ContinuousOn φ S := by
    refine ((ContinuousOn.union_of_isClosed ?_ ?_ (hT.prod isClosed_univ)
      (isClosed_univ.prod isClosed_singleton)).union_of_isClosed ?_
      ((hT.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton))
      (isClosed_univ.prod isClosed_singleton))
    · rw [continuousOn_iff_continuous_domRestrict]
      refine (L.continuous.comp (f := fun q : ↥(T ×ˢ (univ : Set I)) =>
        ((q.1.2, ⟨q.1.1, q.2.1⟩) : I × T)) (by fun_prop)).congr fun q => ?_
      obtain ⟨⟨v, s⟩, hv, -⟩ := q
      show L (s, ⟨v, hv⟩) = φ (v, s)
      simp only [φ]
      split_ifs with h0 h1
      · rw [h0, hL₀]
      · rw [h1, hend]
      · rfl
    · refine (continuousOn_const (c := (0 : ℝ))).congr fun q hq => ?_
      simp [φ, mem_singleton_iff.1 hq.2]
    · refine (continuousOn_const (c := a)).congr fun q hq => ?_
      simp [φ, mem_singleton_iff.1 hq.2, h10]
  -- the place in the disc
  let ω : V × I → ℂ := fun q => ((e (if q.1 ∈ T then R q else q.1)).2 : ℂ)
  have hval : Continuous fun x : V => ((e x).2 : ℂ) := by fun_prop
  have hω : ContinuousOn ω S := by
    have hside : ∀ s : I, (∀ v ∈ T, R (v, s) = v) →
        ContinuousOn ω ((univ : Set V) ×ˢ {s}) := fun s hs => by
      refine (hval.comp continuous_fst).continuousOn.congr fun q hq => ?_
      simp only [ω, Function.comp_apply]
      obtain ⟨v, r⟩ := q
      obtain rfl : r = s := hq.2
      split_ifs with h
      · rw [hs v h]
      · rfl
    refine ((ContinuousOn.union_of_isClosed ?_ (hside 0 h₀) (hT.prod isClosed_univ)
      (isClosed_univ.prod isClosed_singleton)).union_of_isClosed (hside 1 h₁)
      ((hT.prod isClosed_univ).union (isClosed_univ.prod isClosed_singleton))
      (isClosed_univ.prod isClosed_singleton))
    exact (hval.comp_continuousOn hR).congr fun q hq => by simp [ω, hq.1]
  obtain ⟨Φ, hΦ⟩ := ContinuousMap.exists_restrict_eq hSc ⟨S.domRestrict φ, hφ.domRestrict⟩
  obtain ⟨Ω, hΩ⟩ := ContinuousMap.exists_restrict_eq hSc ⟨S.domRestrict ω, hω.domRestrict⟩
  have hΦS : ∀ q ∈ S, Φ q = φ q := fun q hq => DFunLike.congr_fun hΦ ⟨q, hq⟩
  have hΩS : ∀ q ∈ S, Ω q = ω q := fun q hq => DFunLike.congr_fun hΩ ⟨q, hq⟩
  have hmax : ∀ q, (0 : ℝ) < max 1 ‖Ω q‖ := fun q => zero_lt_one.trans_le (le_max_left _ _)
  have hball : ∀ q, Ω q / (max 1 ‖Ω q‖ : ℝ) ∈ closedBall (0 : ℂ) 1 := fun q => by
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (hmax q).le,
      div_le_one (hmax q)]
    exact le_max_right _ _
  let F : C(V × I, V) := ⟨fun q => e.symm ((e q.1).1 * Circle.exp (Φ q), ⟨_, hball q⟩), by
    refine e.symm.continuous.comp (Continuous.prodMk (by fun_prop)
      (Continuous.subtype_mk (Continuous.div (map_continuous Ω) ?_ fun q => ?_) _))
    · exact Complex.continuous_ofReal.comp (continuous_const.max (map_continuous Ω).norm)
    · exact_mod_cast (hmax q).ne'⟩
  -- on the closed part and the ends
  have hF : ∀ q ∈ S, F q = e.symm ((e q.1).1 * Circle.exp (φ q),
      (e (if q.1 ∈ T then R q else q.1)).2) := fun q hq => by
    show e.symm (_, _) = _
    refine congrArg e.symm (Prod.ext (by rw [hΦS q hq]) (Subtype.ext ?_))
    show Ω q / _ = ω q
    rw [hΩS q hq, max_eq_left (mem_closedBall_zero_iff.1 (Subtype.prop _))]
    simp
  have hfix : ∀ v, ∀ s : I, (v, s) ∈ S → φ (v, s) ∈ Circle.exp ⁻¹' {1} →
      (v ∈ T → R (v, s) = v) → F (v, s) = v := fun v s hS hs hv => by
    rw [hF _ hS, show Circle.exp (φ (v, s)) = 1 from hs, mul_one]
    refine (congrArg e.symm ?_).trans (e.symm_apply_apply v)
    refine Prod.ext rfl ?_
    show (e (if v ∈ T then R (v, s) else v)).2 = (e v).2
    split_ifs with h
    · rw [hv h]
    · rfl
  refine ⟨F, fun v => hfix v 0 (Or.inl (Or.inr ⟨trivial, rfl⟩)) (by simp [φ]) (h₀ v),
    fun v => hfix v 1 (Or.inr ⟨trivial, rfl⟩) (by simp [φ, h10, ha]) (h₁ v), fun q hq => ?_⟩
  rw [hF q (Or.inl (Or.inl hq))]
  refine (congrArg e.symm ?_).trans (e.symm_apply_apply (R q))
  refine Prod.ext ?_ (by simp [hq.1])
  obtain ⟨v, s⟩ := q
  have hφv : φ (v, s) = L (s, ⟨v, hq.1⟩) := by
    simp only [φ]
    split_ifs with h0 h1
    · rw [h0, hL₀]
    · rw [h1, hend]
    · rfl
    · exact absurd (show v ∈ T from hq.1) ‹_›
  show (e v).1 * Circle.exp (φ (v, s)) = (e (R (v, s))).1
  rw [hφv, hL]
  simp only [P, ContinuousMap.coe_mk]
  rw [mul_comm ((e (R (v, s))).1), mul_inv_cancel_left]

end LowDimensionalTopology.Tower

end
