import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Canon.Lemmas.SatakeTheory.Parabolic.Layer

/-!
# Closed subgroups with the Lie algebra of an attractor

Let a one-parameter group `l` of automorphisms act on a connected affine algebraic group in
characteristic zero.  A stable closed subgroup that contains the attractor of `l` and has the same
Lie algebra is the attractor, connected or not: a point of it is the product of points of the
attractor and a point of the opposite subgroup, whose leading term would be a tangent vector of
negative degree.

## Main results

* `SatakeTheory.Parabolic.attractorIdeal_le_of_idealLie_le`: the statement.
-/

noncomputable section

universe u

open HopfAlgebra PositiveGradedBialgebra WithConv

namespace SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : CharacterAction k H X} {J : Ideal H}

/-- The ideal of a stable closed subgroup contains the homogeneous components of its elements. -/
theorem IsStable.coeff_coaction_mem (hJ : IsStable T J) {a : H} (ha : a ∈ J) (x : X) :
    (T.coaction a).coeff x ∈ J := by
  classical
  let g : Points k H (AddMonoidAlgebra (H ⧸ J) X) := Points.ofAlgHom k H
    (AddMonoidAlgebra.singleZeroAlgHom.comp (Ideal.Quotient.mkₐ k J))
  have hg : ∀ b, pointHom g b = AddMonoidAlgebra.single 0 (Ideal.Quotient.mk J b) := fun b => rfl
  have h := hJ _ (AddMonoidAlgebra.of (H ⧸ J) X) g (fun b hb => by
    rw [hg, Ideal.Quotient.eq_zero_iff_mem.2 hb, AddMonoidAlgebra.single_zero]) a ha
  rw [T.pointHom_act_apply] at h
  have h' := congr(AddMonoidAlgebra.coeff $h x)
  simp only [Finsupp.sum, hg, AddMonoidAlgebra.of_apply, toAdd_ofAdd,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    Finset.sum_ite_eq', Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at h'
  by_cases h0 : (T.coaction a).coeff x = 0
  · rw [h0]; exact J.zero_mem
  · exact Ideal.Quotient.eq_zero_iff_mem.1 (by simpa [h0] using h')

/-- The ideal of a stable closed subgroup contains the parts of its elements. -/
theorem IsStable.part_mem (hJ : IsStable T J) (p : X → Prop) [DecidablePred p] {a : H}
    (ha : a ∈ J) : part T p a ∈ J := by
  have h : part T p a = (T.coaction a).coeff.sum fun x b => if p x then b else 0 := by
    change Finsupp.lsum k (fun x => if p x then LinearMap.id else 0) (T.coaction a).coeff = _
    rw [Finsupp.lsum_apply]
    exact Finsupp.sum_congr fun x _ => by split_ifs <;> rfl
  rw [h]
  refine sum_mem fun x _ => ?_
  change (if p x then (T.coaction a).coeff x else 0) ∈ J
  split_ifs
  · exact hJ.coeff_coaction_mem ha x
  · exact J.zero_mem

variable [J.IsHopfIdeal k] (l : X →+ ℤ)

/-- A rational point with limit `1` for the opposite of `l` that lies in a stable closed subgroup
whose Lie algebra has natural degrees is the unit. -/
theorem eq_one_of_unipotent_of_idealLie_le [Algebra.FiniteType k H] (hJ : IsStable T J)
    (hLie : idealLie k J ≤ idealLie k (attractorIdeal T l)) {w : Points k H k}
    (hw : ∀ a ∈ J, pointHom w a = 0) (hw' : ∀ a ∈ unipotentIdeal T (-l), pointHom w a = 0) :
    w = 1 := by
  classical
  have key : ∀ n : ℕ, ∀ a ∈ levelIdeal T (-l) (n + 1), pointHom w a = 0 := by
    intro n
    induction n with
    | zero => rwa [zero_add, levelIdeal_one]
    | succ n ih =>
      refine (layer_eq_zero_iff T (-l) n.succ_pos ih).1 (Subtype.ext
        (linearMap_ext_grading T fun x a ha => ?_))
      let ξ : PointDerivation k H := PointDerivation.mk (layer T (-l) n.succ_pos w ih).1
        (layer T (-l) n.succ_pos w ih).2
      have hξ : ξ ∈ idealLie k J := fun b hb => hw _ (hJ.part_mem _ hb)
      by_cases hx : l x < 0
      · exact (mem_idealLie_attractorIdeal T l).1 (hLie hξ) x hx a ha
      · rw [layer_of_mem T (-l) n.succ_pos w ih ha, if_neg (by
          rw [AddMonoidHom.neg_apply]; push_cast; omega)]
        rfl
  obtain ⟨N, hN⟩ := exists_levelIdeal_eq T (-l)
  refine Units.ext (WithConv.ext (AlgHom.ext fun a => ?_))
  have h := key N (a - algebraMap k H (Coalgebra.counit (R := k) a)) (by
    rw [hN _ N.le_succ, RingHom.mem_ker]
    change Coalgebra.counit (R := k) _ = 0
    simp)
  rw [map_sub, AlgHom.commutes, sub_eq_zero, ← pointHom_one] at h
  exact h

/-- **A stable closed subgroup that contains an attractor and has the same Lie algebra is the
attractor.** -/
theorem attractorIdeal_le_of_idealLie_le [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hJ : IsStable T J) (hle : J ≤ attractorIdeal T l)
    (hLie : idealLie k J ≤ idealLie k (attractorIdeal T l)) : attractorIdeal T l ≤ J := by
  refine fun a ha => mem_of_forall_point (k := k) J fun g hg => ?_
  obtain ⟨p, p', u, u', h⟩ := exists_mul_mul_eq (attractorIdeal T l) (unipotentIdeal T (-l))
    (exists_add_eq_of_attractor T l) (Points.ofAlgHom k H g)
  obtain ⟨g', hg'⟩ := exists_subgroupPoints_eq J (g := Points.ofAlgHom k H g) hg
  have hJ' : ∀ q : Points k (H ⧸ attractorIdeal T l) k, ∃ q', subgroupPoints J q' =
      subgroupPoints (attractorIdeal T l) q := fun q =>
    exists_subgroupPoints_eq _ fun b hb => subgroupPoints_vanish _ q (hle hb)
  obtain ⟨q, hq⟩ := hJ' p
  obtain ⟨q', hq'⟩ := hJ' p'
  have h1 : subgroupPoints J (q'⁻¹ * g' * q) =
      subgroupPoints (unipotentIdeal T (-l)) (u' * u⁻¹) := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, hq, hq', hg', eq_mul_inv_iff_mul_eq, mul_assoc,
      mul_assoc, inv_mul_eq_iff_eq_mul, h]
  have h2 : subgroupPoints J (q'⁻¹ * g' * q) = 1 :=
    eq_one_of_unipotent_of_idealLie_le l hJ hLie (fun b hb => subgroupPoints_vanish _ _ hb)
      (h1 ▸ fun b hb => subgroupPoints_vanish _ _ hb)
  rw [map_mul, map_mul, map_inv, hq, hq', hg', mul_eq_one_iff_eq_inv, inv_mul_eq_iff_eq_mul,
    ← map_inv, ← map_mul] at h2
  exact (congrArg (pointHom · a) h2).trans (subgroupPoints_vanish (attractorIdeal T l) _ ha)

end SatakeTheory.Parabolic
