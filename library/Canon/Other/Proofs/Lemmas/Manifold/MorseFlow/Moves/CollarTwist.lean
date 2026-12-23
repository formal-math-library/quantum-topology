import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.FlowTwist
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Family

/-!
# Twisting a flow in a collar

A flow with linear zeros is given, with an injective local diffeomorphism of the product of a
surface and the line on which it is the translation. An isotopy `Φ` of the surface from the
identity, moving only points of a compact set `K`, twists the product between the heights zero
and one, and the translation read in the twisted product extends by the old flow to a flow with
the same linear zeros: the orbit which comes in over a point `q` below goes out over `(Φ 1)⁻¹ q`
above.

## Main definitions

* `collarTwistMap Φ hΦ hΦ'`: the twist of the product between the heights zero and one.

## Main results

* `LinearZeroFlow.exists_twist`: the new flow with linear zeros.
-/

noncomputable section

open Set Filter Function Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  {Φ : ℝ → (S ≃ₘ⟮𝓡 2, 𝓡 2⟯ S)}

section TwistMap

variable (Φ)
  (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ p.1 p.2)
  (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => (Φ p.1).symm p.2)

/-- The product of a surface and the line twisted between the heights zero and one: at height `t`
the inverse of the isotopy at time `smoothTransition t`. -/
def collarTwistMap : (S × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ (S × ℝ) :=
  productTwist Φ hΦ hΦ' 0 1

variable {Φ} {hΦ hΦ'}

/-- The twist at a point. -/
theorem collarTwistMap_apply (z : S × ℝ) :
    collarTwistMap Φ hΦ hΦ' z = ((Φ (smoothTransition z.2)).symm z.1, z.2) := by
  rw [collarTwistMap, productTwist_apply, sub_zero, sub_zero, div_one]

/-- Below height zero nothing is twisted. -/
theorem collarTwistMap_of_nonpos (h0 : ∀ q, Φ 0 q = q) {z : S × ℝ} (hz : z.2 ≤ 0) :
    collarTwistMap Φ hΦ hΦ' z = z :=
  productTwist_of_le zero_lt_one h0 hz

/-- Above height one the twist is the inverse of the end of the isotopy. -/
theorem collarTwistMap_of_one_le {z : S × ℝ} (hz : 1 ≤ z.2) :
    collarTwistMap Φ hΦ hΦ' z = ((Φ 1).symm z.1, z.2) :=
  productTwist_of_ge zero_lt_one hz

end TwistMap

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} (L : LinearZeroFlow M)
  {C : S × ℝ → M.carrier} {hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => Φ p.1 p.2}
  {hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × S => (Φ p.1).symm p.2}

/-- Every point of the range is a point of the twisted collar. -/
theorem exists_collarTwistMap_eq {x : M.carrier} (hx : x ∈ range C) :
    ∃ p s, C (collarTwistMap Φ hΦ hΦ' (p, s)) = x := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨_, _, congrArg C ((collarTwistMap Φ hΦ hΦ').apply_symm_apply z)⟩

variable [Nonempty S] (hinj : Injective C)
  (hflow : ∀ p s t, L.flow t (C (p, s)) = C (p, t + s))
  {K : Set S} (hfix : ∀ t, ∀ p ∉ K, Φ t p = p)
  (hK : IsCompact K) (hC : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ C)

variable {L}

include hC hK hfix hinj hflow in
/-- A flow translating a collar is twisted by an isotopy of the surface: the new flow has the same
linear zeros, translates the twisted collar and is the old one outside it, with the same field
off the twisting. -/
theorem exists_twist (h0 : ∀ q, Φ 0 q = q) :
    ∃ L' : LinearZeroFlow M, L'.zeros = L.zeros ∧
      (∀ p s t, L'.flow t (C (collarTwistMap Φ hΦ hΦ' (p, s))) =
        C (collarTwistMap Φ hΦ hΦ' (p, t + s))) ∧
      (∀ x ∉ range C, ∀ t, L'.flow t x = L.flow t x) ∧
      (∀ x ∉ C '' (K ×ˢ Icc (0 : ℝ) 1), L'.field x = L.field x) ∧
      ∀ x t, (∀ u ∈ uIcc 0 t, L.flow u x ∉ C '' (K ×ˢ Icc (0 : ℝ) 1)) →
        L'.flow t x = L.flow t x := by
  obtain ⟨X', φ, hF, hX', hcol, hoff, heq⟩ := IsFlowOf.exists_twist (hΦ := hΦ) (hΦ' := hΦ')
    hinj hflow hfix L.isFlow hK hC (zero_lt_one (α := ℝ))
  replace hcol : ∀ p s t, φ t (C (collarTwistMap Φ hΦ hΦ' (p, s))) =
      C (collarTwistMap Φ hΦ hΦ' (p, t + s)) := hcol
  have hout : ∀ x ∉ range C, ∀ t, φ t x = L.flow t x := fun x hx t => heq x t fun u _ hm =>
    hx ((L.isFlow.flow_mem_range_product_iff hflow u).1 (image_subset_range _ _ hm))
  have hrange : ∀ x ∈ range C, X' x ≠ 0 ∧ L.field x ≠ 0 := fun x hx => by
    obtain ⟨p, s, rfl⟩ := exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
    refine ⟨fun e => ?_, fun e => ?_⟩
    · have h := hF.eq_self_of_field_eq_zero hX' e 1
      rw [show φ 1 (C _) = _ from hcol p s 1] at h
      simpa using (collarTwistMap Φ hΦ hΦ').injective (hinj h)
    · have h := L.isFlow.eq_self_of_field_eq_zero L.contMDiff_field e 1
      rw [collarTwistMap_apply, hflow] at h
      simpa using hinj h
  have hzero : ∀ x, X' x = 0 ↔ L.field x = 0 := fun x => by
    by_cases hx : x ∈ range C
    · exact iff_of_false (hrange x hx).1 (hrange x hx).2
    · rw [hoff x fun hm => hx (image_subset_range _ _ hm)]
  have hlow : ∀ p s t, t + s ≤ 0 →
      φ t (C (collarTwistMap Φ hΦ hΦ' (p, s))) = L.flow t (C (p, s)) := fun p s t ht => by
    rw [show φ t _ = _ from hcol p s t, hflow]
    exact congrArg C (collarTwistMap_of_nonpos h0 ht)
  have hhigh : ∀ p s t, 1 ≤ t + s →
      φ t (C (collarTwistMap Φ hΦ hΦ' (p, s))) = L.flow t (C ((Φ 1).symm p, s)) :=
    fun p s t ht => by
    rw [show φ t _ = _ from hcol p s t, hflow]
    exact congrArg C (collarTwistMap_of_one_le (z := (p, t + s)) ht)
  have hclosed : IsClosed (C '' (K ×ˢ Icc (0 : ℝ) 1)) :=
    ((hK.prod isCompact_Icc).image hC.contMDiff.continuous).isClosed
  refine ⟨{
    field := X'
    flow := φ
    zeros := L.zeros
    isFlow := hF
    contMDiff_field := hX'
    isLinearZero := fun i p hp => (L.isLinearZero i p hp).congr <| by
      filter_upwards [hclosed.isOpen_compl.mem_nhds fun hm =>
        (hrange p (image_subset_range _ _ hm)).2 (L.field_eq_zero hp)] with x hx using hoff x hx
    exists_mem_zeros := fun x hx => L.exists_mem_zeros x ((hzero x).1 hx)
    exists_tendsto_atBot := fun x => ?_
    exists_tendsto_atTop := fun x => ?_ }, rfl, hcol, hout, hoff, heq⟩
  · by_cases hx : x ∈ range C
    · obtain ⟨p, s, rfl⟩ := exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
      obtain ⟨a, ha, hlim⟩ := L.exists_tendsto_atBot (C (p, s))
      refine ⟨a, (hzero a).2 ha, hlim.congr' ?_⟩
      filter_upwards [eventually_le_atBot (-s)] with t ht
      exact (hlow p s t (by linarith)).symm
    · obtain ⟨a, ha, hlim⟩ := L.exists_tendsto_atBot x
      exact ⟨a, (hzero a).2 ha, hlim.congr fun t => (hout x hx t).symm⟩
  · by_cases hx : x ∈ range C
    · obtain ⟨p, s, rfl⟩ := exists_collarTwistMap_eq (hΦ := hΦ) (hΦ' := hΦ') hx
      obtain ⟨a, ha, hlim⟩ := L.exists_tendsto_atTop (C ((Φ 1).symm p, s))
      refine ⟨a, (hzero a).2 ha, hlim.congr' ?_⟩
      filter_upwards [eventually_ge_atTop (1 - s)] with t ht
      exact (hhigh p s t (by linarith)).symm
    · obtain ⟨a, ha, hlim⟩ := L.exists_tendsto_atTop x
      exact ⟨a, (hzero a).2 ha, hlim.congr fun t => (hout x hx t).symm⟩

end LinearZeroFlow

end Canon

end
