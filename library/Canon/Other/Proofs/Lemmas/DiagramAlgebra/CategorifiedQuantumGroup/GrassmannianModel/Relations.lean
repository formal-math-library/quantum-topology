import Canon.Other.Proofs.Lemmas.DiagramAlgebra.CategorifiedQuantumGroup.GrassmannianModel.Bubbles

/-!
# The Grassmannian model kills the relations

Interchange and every relation of the categorified quantum group of `sl₂` act by zero in the
model, at the weights `2 |S| - N` of its subsets.

## Main statements

* `Canon.CategorifiedQuantumGroup.GrassmannianModel.act_relations`
-/

noncomputable section

namespace Canon

namespace CategorifiedQuantumGroup

namespace GrassmannianModel

open Generator SignedIndex ResidueSums
open GradedTwoQuiver hiding degree source target

variable {N : ℕ} {K : Type*} [Field K] {x : Fin N → K} {k : Type*} [CommRing k] [Algebra k K]
  {S : Finset (Fin N)} {P : KLRParameters (CartanDatum.typeA 1) k} (hx : Function.Injective x)

include hx

/-- The two sides of every local relation act alike. -/
lemma act_localRelation {s t : SignedSequence (Fin 1)}
    {a b : (quiver sl2RootDatum).DiagramAlgebra k}
    (h : LocalRelation sl2RootDatum P (weight S) s t a b)
    {c : List (Fin N)} (hc : IsState S s c) :
    act x S a (Finsupp.single c 1) = act x S b (Finsupp.single c 1) := by
  cases h with
  | zigzagLeft s => rw [zigzagLeft_rel hx s hc]; simp
  | zigzagRight s => rw [zigzagRight_rel hx s hc]; simp
  | dotCyclicLeft i => exact dotCyclicLeft_rel i hc
  | dotCyclicRight i => exact dotCyclicRight_rel hx i hc
  | crossCyclicRight i j =>
    rw [parameters_t, Units.val_one, one_smul]
    exact crossCyclicRight_rel hx i j hc
  | crossCyclicLeft i j =>
    rw [parameters_t, Units.val_one, one_smul]
    exact crossCyclicLeft_rel i j hc
  | nilHeckeLeft i => rw [(nilHecke_rel i hx hc).1]; simp
  | nilHeckeRight i => rw [(nilHecke_rel i hx hc).2]; simp
  | dotSlideLeft h => exact absurd (Subsingleton.elim _ _) h
  | dotSlideRight h => exact absurd (Subsingleton.elim _ _) h
  | crossSquare i j =>
    obtain rfl : i = j := Subsingleton.elim _ _
    rw [crossSquare_rel i i hc]
    simp [KLR.evalPair, P.Q_self]
  | braid i j l _ => exact braid_rel hx i j l hc
  | braidDifference h => exact absurd (Subsingleton.elim _ _) h
  | mixedEF h => exact absurd (Subsingleton.elim _ _) h
  | mixedFE h => exact absurd (Subsingleton.elim _ _) h
  | clockwiseNegative i m hm =>
    obtain rfl := List.length_eq_zero_iff.1 hc.length_eq
    rw [coroot_apply] at hm
    rw [act_clockwiseCircle_eq hx, coeffInt, if_neg (by omega)]
    simp
  | counterclockwiseNegative i m hm =>
    obtain rfl := List.length_eq_zero_iff.1 hc.length_eq
    rw [coroot_apply] at hm
    rw [act_counterclockwiseCircle_eq hx, coeffInt, if_neg (by omega)]
    simp
  | clockwiseDegreeZero i hw =>
    obtain rfl := List.length_eq_zero_iff.1 hc.length_eq
    rw [coroot_apply] at hw
    rw [act_clockwiseCircle_eq hx, coroot_apply, coeffInt, if_pos (by omega),
      show (((weight S - 1).toNat : ℤ) + 1 - weight S).toNat = 0 by omega, coeff_zero_ratioSeries]
    simp
  | counterclockwiseDegreeZero i hw =>
    obtain rfl := List.length_eq_zero_iff.1 hc.length_eq
    rw [coroot_apply] at hw
    rw [act_counterclockwiseCircle_eq hx, coroot_apply, coeffInt, if_pos (by omega),
      show (((-weight S - 1).toNat : ℤ) + 1 + weight S).toNat = 0 by omega, coeff_zero_ratioSeries]
    simp
  | curlRight i => exact curlRight_rel hx i hc
  | curlLeft i => exact curlLeft_rel hx i hc
  | decomposeEF i => rw [act_one]; exact decomposeEF_rel hx i hc
  | decomposeFE i => rw [act_one]; exact decomposeFE_rel hx i hc

/-- Interchange and the relations act by zero. -/
lemma act_presentation {s t : SignedSequence (Fin 1)}
    {r : (quiver sl2RootDatum).DiagramAlgebra k}
    (h : TwoPresentation.LocalRelation (presentation sl2RootDatum P) (weight S) s t r)
    {c : List (Fin N)} (hc : IsState S s c) : act x S r (Finsupp.single c 1) = 0 := by
  rcases h with @⟨g, g', m⟩ | @⟨_, _, _, h⟩
  · rw [act_sub, LinearMap.sub_apply, act_mul, act_mul, act_slice, act_slice, act_slice,
      act_slice, sub_eq_zero]
    exact sliceMap_interchange x g g' m hc
  · obtain ⟨a, b, hab, rfl⟩ : ∃ a b,
        LocalRelation sl2RootDatum P (weight S) s t a b ∧ r = a - b := h
    rw [act_sub, LinearMap.sub_apply, act_localRelation hx hab hc, sub_self]

/-- The model kills the relations. -/
theorem act_relations {u w : SignedSequence (Fin 1)}
    {e : (quiver sl2RootDatum).DiagramAlgebra k}
    (he : e ∈ (presentation sl2RootDatum P).relations (weight S) u w)
    {f : List (Fin N) →₀ K} (hf : f ∈ space S u) : act x S e f = 0 := by
  induction he using Submodule.span_induction with
  | zero => simp
  | add e e' _ _ h h' => simp [act_add, h, h']
  | smul n e _ h => rw [act_smul, LinearMap.smul_apply, h, smul_zero]
  | mem e he =>
    obtain ⟨l, v, s, t, r, a, b, hr, ha, -, rfl⟩ := he
    suffices H : ∀ g ∈ space S (l ++ s ++ v),
        act x S ((quiver sl2RootDatum).whisker k l v r) g = 0 by
      rw [act_mul, act_mul, H _ (act_mem x ha hf), map_zero]
    intro g hg
    refine eq_on_space (ψ := 0) (fun c hc => ?_) hg
    obtain ⟨p, m, q, rfl, hp, hm, -, hq, hm', -⟩ := exists_split hc
    have hr' : r ∈ (quiver sl2RootDatum).diagrams k s t := by
      rcases hr with @⟨g, g', m⟩ | @⟨_, _, _, h⟩
      · refine sub_mem (mul_mem_diagrams (y := g.target ++ m ++ g'.source) ?_ ?_)
          (mul_mem_diagrams (y := g.source ++ m ++ g'.target) ?_ ?_) <;>
          exact slice_mem_diagrams_of_eq _ _ _ (by simp) (by simp)
      · exact (presentation sl2RootDatum P).relation_mem _ _ _ _ h
    have hw : weight (region S v q) = weight S + sl2RootDatum.seqWeight v := by
      have := hq.weight_region
      simp only [weight]
      omega
    rw [quiver_pathWeight, ← hw] at hr
    have h := act_whisker x (u := l) (v := v) hr' hp (q := q) (single_mem_space hm' (1 : K))
    rw [act_presentation hx hr hm', map_zero, place_single] at h
    simpa using h

end GrassmannianModel

end CategorifiedQuantumGroup

end Canon
