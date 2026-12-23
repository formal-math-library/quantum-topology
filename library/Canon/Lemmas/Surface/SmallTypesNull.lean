/-
Maps to the circle from the sphere, the projective plane and the Klein bottle.
-/
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.StandardGroup
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Maps to the circle from the small closed surfaces

On the sphere and on the projective plane every map to the circle has a logarithm; on the Klein
bottle a non-trivial combination of any two maps has one.

* `Surface.IsOfType.isNull_of_genus_zero`, `Surface.IsNonorientableOfGenus.isNull_of_one`.
* `Surface.exists_combination_isNull_of_small`: the common consequence.
-/

open Real Set Metric Topology Bruschlinsky

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- Every map from the sphere to the circle has a logarithm. -/
theorem IsOfType.isNull_of_genus_zero (h : IsOfType S 0 0 0) (u : C(S, Circle)) : IsNull u := by
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := h
  rw [Finset.card_eq_zero] at hP
  subst hP
  let e' : S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    (e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))).trans
      (Homeomorph.setCongr standard_zero_eq_sphere)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2))
    (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  obtain ⟨x₀⟩ : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := inferInstance
  let v := u.comp ⟨e'.symm, e'.symm.continuous⟩
  obtain ⟨t, ht⟩ := Circle.exp_surjective (v x₀)
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts v x₀ t ht
  have hv : IsNull v := ⟨F, fun x => (congrFun hF x).symm⟩
  have := hv.comp ⟨e', e'.continuous⟩
  convert this using 1
  ext x
  simp [v]

open CrosscapPolygon in
/-- Every map from the projective plane to the circle has a logarithm. -/
theorem IsNonorientableOfGenus.isNull_of_one (h : IsNonorientableOfGenus S 1) (u : C(S, Circle)) :
    IsNull u := by
  obtain ⟨-, f, hq, hfib⟩ := h
  have hdisc : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨F, hF⟩ := isNull_of_contractibleSpace (u.comp ⟨f, hq.continuous⟩)
  have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 isPreconnected_Icc
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.2 zero_le_one⟩⟩
  obtain ⟨m, hm⟩ := Circle.exists_int_of_exp_eq (A := Icc (0 : ℝ) 1)
    (F := fun r => F (edgePoint 1 (1 + r))) (G := fun r => F (edgePoint 1 r))
    (F.continuous.comp ((continuous_edgePoint 1).comp (by fun_prop)))
    (F.continuous.comp ((continuous_edgePoint 1).comp (by fun_prop)))
    fun r => by
      have hr := rim_side hfib (0 : Fin 1) r.2
      simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add] at hr
      have h1 := hF (edgePoint 1 (1 + r))
      have h2 := hF (edgePoint 1 r)
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h1 h2
      rw [← h1, ← h2, hr]
  have h0 := hm ⟨0, left_mem_Icc.2 zero_le_one⟩
  have h1 := hm ⟨1, right_mem_Icc.2 zero_le_one⟩
  have h2 : edgePoint 1 (1 + 1) = edgePoint 1 0 := by
    have := edgePoint_two_mul (g := 1) one_pos
    rwa [Nat.cast_one, mul_one, ← one_add_one_eq_two] at this
  simp only [add_zero, h2] at h0 h1
  have hm0 : (m : ℝ) * (2 * π) = 0 := by linarith
  obtain ⟨F', hF'⟩ := exists_lift hfib hq F fun j s hs => by
    have := hm ⟨s, hs⟩
    rw [Subsingleton.elim j 0]
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_add]
    linarith
  refine ⟨F', fun y => ?_⟩
  obtain ⟨z, rfl⟩ := hq.surjective y
  rw [hF']
  exact hF z

/-- On the sphere, the projective plane and the Klein bottle a non-trivial combination of any two
maps to the circle has a logarithm. -/
theorem exists_combination_isNull_of_small {ε : Bool} {g : ℕ}
    (hS : if ε then IsOfType S g 0 0 else IsNonorientableOfGenus S g)
    (hg : g ≤ if ε then 0 else 2) (u v : C(S, Circle)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ IsNull (u ^ a * v ^ b) := by
  cases ε
  · simp only [Bool.false_eq_true, if_false] at hS hg
    have hg0 := hS.1
    obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
    · exact ⟨1, 0, Or.inl one_ne_zero, hS.isNull_of_one _⟩
    · have hr : Module.finrank ℤ (H1 S) = 1 := by
        have := hS.finrank_H1
        omega
      have hdep : ¬LinearIndependent ℤ ![cls u, cls v] := fun hli => by
        have h1 := Module.rank_eq_one_iff_finrank_eq_one.2 hr
        have h2 := hli.cardinal_lift_le_rank
        rw [h1] at h2
        simp at h2
      rw [LinearIndependent.pair_iff] at hdep
      push Not at hdep
      obtain ⟨a, b, hab, hne⟩ := hdep
      refine ⟨a, b, ?_, cls_eq_zero_iff.1 (by rwa [cls_mul, cls_zsmul, cls_zsmul])⟩
      by_cases ha : a = 0
      · exact Or.inr (hne ha)
      · exact Or.inl ha
  · simp only [if_true, Nat.le_zero] at hS hg
    subst hg
    exact ⟨1, 0, Or.inl one_ne_zero, hS.isNull_of_genus_zero _⟩

end Surface
