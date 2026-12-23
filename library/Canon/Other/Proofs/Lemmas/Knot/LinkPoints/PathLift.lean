import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A path on a link is a path of parameters

## Main result

* `Canon.Link.exists_continuousOn_lift`
-/

noncomputable section

open Set

namespace Canon.Link

/-- A path on the points of a link runs on one component and has a continuous parameter there. -/
theorem exists_continuousOn_lift (L : Link) {a b : ℝ} (hab : a < b)
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContinuousOn γ (Icc a b))
    (hm : ∀ y ∈ Icc a b, γ y ∈ L.image) :
    ∃ (i : Fin L.numComponents) (τ : ℝ → ℝ), ContinuousOn τ (Icc a b) ∧
      ∀ y ∈ Icc a b, L.curve i (τ y) = γ y := by
  obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 (hm a (left_mem_Icc.2 hab.le))
  have hclosed : ∀ j, IsClosed (range (L.curve j)) := fun j =>
    (Function.Periodic.compact_of_continuous (L.periodic j) one_ne_zero
        (L.smooth j).continuous).isClosed
  have hcomp : ∀ y ∈ Icc a b, γ y ∈ range (L.curve i) := by
    intro y hy
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_Icc.image γ hc)
        (range (L.curve i)) (⋃ j : {j // j ≠ i}, range (L.curve j)) (hclosed i)
        (isClosed_iUnion_of_finite fun j => hclosed _) (fun z hz => by
          obtain ⟨x, hx, rfl⟩ := hz
          obtain ⟨j, hj⟩ := mem_iUnion.1 (hm x hx)
          by_cases hji : j = i
          exacts [.inl (hji ▸ hj), .inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)])
        (eq_empty_iff_forall_notMem.2 fun z hz => by
          obtain ⟨-, ⟨s, rfl⟩, hz⟩ := hz
          obtain ⟨⟨j, hj⟩, t, ht⟩ := mem_iUnion.1 hz
          exact hj (L.eq_imp _ _ _ _ ht).1) with h | h
    · exact h ⟨y, hy, rfl⟩
    · obtain ⟨⟨j, hj⟩, t, ht⟩ := mem_iUnion.1 (h ⟨a, left_mem_Icc.2 hab.le, rfl⟩)
      exact absurd (L.eq_imp _ _ _ _ (ht.trans ht₀.symm)).1 hj
  let q : AddCircle (1 : ℝ) → EuclideanSpace ℝ (Fin 3) := (L.periodic i).lift
  have hq : Continuous q := continuous_coinduced_dom.2 (L.smooth i).continuous
  have hinj : Function.Injective q := by
    intro x y
    induction x using QuotientAddGroup.induction_on with | _ s => ?_
    induction y using QuotientAddGroup.induction_on with | _ t => ?_
    intro h
    obtain ⟨-, k, hk⟩ := L.eq_imp i i s t h
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨k, by simp [hk]⟩)
  have hemb := (hq.isClosedEmbedding hinj).isEmbedding
  let u : unitInterval → ℝ := fun x => a + (b - a) * x
  have hu : ∀ x, u x ∈ Icc a b := fun x =>
    ⟨by have := mul_nonneg (sub_nonneg.2 hab.le) x.2.1; simp only [u]; linarith,
      by have := mul_le_mul_of_nonneg_left x.2.2 (sub_nonneg.2 hab.le); simp only [u]; linarith⟩
  have hmem : ∀ x, γ (u x) ∈ range q := fun x => by
    obtain ⟨s, hs⟩ := hcomp _ (hu x)
    exact ⟨(s : AddCircle (1 : ℝ)), hs⟩
  let β : C(unitInterval, AddCircle (1 : ℝ)) :=
    ⟨fun x => hemb.toHomeomorph.symm ⟨γ (u x), hmem x⟩,
      hemb.toHomeomorph.symm.continuous.comp
        ((hc.comp_continuous (by fun_prop) hu).subtype_mk hmem)⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (β 0)
  let Γ := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath β e he.symm
  have hΓ : ∀ x, ((Γ x : ℝ) : AddCircle (1 : ℝ)) = β x :=
    congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath_lifts β e he.symm)
  refine ⟨i, fun y => IccExtend zero_le_one Γ ((y - a) / (b - a)),
    (Γ.continuous.Icc_extend' (h := zero_le_one)).comp_continuousOn (by fun_prop), fun y hy => ?_⟩
  have hx : (y - a) / (b - a) ∈ Icc (0 : ℝ) 1 := by
    rw [mem_Icc, le_div_iff₀ (sub_pos.2 hab), div_le_iff₀ (sub_pos.2 hab)]
    constructor <;> linarith [hy.1, hy.2]
  simp only [IccExtend_of_mem _ _ hx]
  change q ((Γ ⟨_, hx⟩ : ℝ) : AddCircle (1 : ℝ)) = _
  rw [hΓ]
  have h := hemb.toHomeomorph.apply_symm_apply ⟨γ (u ⟨_, hx⟩), hmem _⟩
  refine (congrArg Subtype.val h).trans (congrArg γ ?_)
  simp only [u]
  field_simp [(sub_pos.2 hab).ne']
  ring

end Canon.Link
