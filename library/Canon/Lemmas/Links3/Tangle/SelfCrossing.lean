/-
The signs of the crossings of the components of a tangle with themselves.
-/
import Canon.Lemmas.Tangle.CarrierInvariance
import Canon.Lemmas.Tangle.ElementaryDiagram

/-!
# Self-crossings of a tangle

The sign of a crossing does not change when both strands are reversed.  So the sign of a crossing
of a component of a tangle with itself depends only on the image of the tangle.

## Main results

* `TangleB.isPositiveCrossing_reverse`: the sign in a tangle of which some components are reversed.
* `TangleB.isPositiveCrossing_of_carrier_eq`: the sign in a tangle with the same image.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-- In a tangle of which some components are reversed, the velocities on one component all have the
same sign. -/
private theorem exists_jet_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    {m : Fin a ⊕ Fin c} {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ (T.reverse s r).jets)
    (hm : j.1 ∈ T.component m) :
    ∃ v, (j.1, v) ∈ T.jets ∧ j.2 = (if Sum.elim s r m then (-1 : ℝ) else 1) • v := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · obtain rfl : m = Sum.inl i := T.eq_of_component_inter_nonempty
      ⟨_, hm, revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩
    exact ⟨_, Or.inl ⟨i, revParam (s i) t, revParam_mem_Icc (s i) ht, rfl⟩,
      deriv_comp_revParam (s i) ((T.arc_contDiff i).differentiable (by simp)) t⟩
  · obtain rfl : m = Sum.inr k := T.eq_of_component_inter_nonempty
      ⟨_, hm, negParam (r k) t, rfl⟩
    refine ⟨_, Or.inr ⟨k, negParam (r k) t, rfl⟩, ?_⟩
    show deriv (fun t => T.circle k (negParam (r k) t)) t = (if r k then (-1 : ℝ) else 1) • _
    cases r k
    · simp [negParam]
    · simp [negParam, deriv_comp_neg]

/-- **The sign of a crossing of a component with itself** does not change when some components of
the tangle are reversed. -/
theorem isPositiveCrossing_reverse (T : TangleB a c) (s : Fin a → Bool) (r : Fin c → Bool)
    {x : ℝ × ℝ} {m : Fin a ⊕ Fin c} (hm : ∀ p ∈ T.carrier, proj p = x → p ∈ T.component m) :
    (T.reverse s r).IsPositiveCrossing x ↔ T.IsPositiveCrossing x := by
  have key : ∀ S : TangleB a c, (∀ p ∈ S.carrier, proj p = x → p ∈ S.component m) →
      (S.reverse s r).IsPositiveCrossing x → S.IsPositiveCrossing x := by
    rintro S hS ⟨j, hj, j', hj', hx, hf, hd⟩
    have hmem : ∀ i ∈ (S.reverse s r).jets, proj i.1 = x → i.1 ∈ S.component m := fun i hi hix =>
      hS _ (by rw [← carrier_reverse S s r, carrier_eq_image_jets]; exact mem_image_of_mem _ hi) hix
    obtain ⟨v, hv, e⟩ := exists_jet_reverse S s r hj (hmem j hj hx)
    obtain ⟨v', hv', e'⟩ := exists_jet_reverse S s r hj' (hmem j' hj' (hf.1.symm.trans hx))
    refine ⟨_, hv, _, hv', hx, hf, ?_⟩
    rw [e, e', proj_smul, proj_smul, det2_smul_smul] at hd
    split_ifs at hd <;> simpa using hd
  refine ⟨key T hm, fun h => key (T.reverse s r) ?_ (by rwa [reverse_reverse])⟩
  have hc : (T.reverse s r).component m = T.component m := by
    rcases m with i | k
    exacts [reverse_arc_image T s r i, reverse_circle_range T s r k]
  rwa [hc, carrier_reverse]

/-- **The sign of a crossing of a strand with itself is determined by the image of the tangle**: it
is the same in every tangle with this image, if the points of the tangle over the crossing lie in a
connected piece `A` of the tangle. -/
theorem isPositiveCrossing_of_carrier_eq {T T' : TangleB a c} (hw : T.width = T'.width)
    (hh : T.height = T'.height) (hc : T.carrier = T'.carrier) {A : Set (ℝ × ℝ × ℝ)}
    (hA : IsPreconnected A) (hAT : A ⊆ T.carrier) {x : ℝ × ℝ}
    (hx : ∀ p ∈ T.carrier, proj p = x → p ∈ A) :
    T.IsPositiveCrossing x ↔ T'.IsPositiveCrossing x := by
  by_cases h : ∃ p ∈ T.carrier, proj p = x
  · obtain ⟨p, hp, hpx⟩ := h
    obtain ⟨m, hm⟩ := mem_iUnion.1 (T.carrier_eq_iUnion_component.subset hp)
    have hsub : A ⊆ T.component m := subset_of_isPreconnected_of_subset_iUnion T.isClosed_component
      (fun _ _ => T.eq_of_component_inter_nonempty) hA
      (hAT.trans T.carrier_eq_iUnion_component.subset) ⟨p, hx p hp hpx, hm⟩
    obtain ⟨s, r, hr⟩ := exists_isReparam_reverse_of_carrier_eq hw hh hc
    exact (isPositiveCrossing_reverse T s r fun q hq hqx => hsub (hx q hq hqx)).symm.trans
      (isPositiveCrossing_congr_orientedCarrier hr.orientedCarrier_eq.symm x)
  · have key : ∀ S : TangleB a c, S.carrier = T.carrier → ¬ S.IsPositiveCrossing x := by
      rintro S hS ⟨j, hj, -, -, hjx, -⟩
      exact h ⟨j.1, by rw [← hS, carrier_eq_image_jets]; exact mem_image_of_mem _ hj, hjx⟩
    exact iff_of_false (key T rfl) (key T' hc.symm)

end TangleB
