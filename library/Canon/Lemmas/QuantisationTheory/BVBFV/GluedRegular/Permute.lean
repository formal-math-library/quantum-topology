/-
Regular functionals of fields taken in another order.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.Weights
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.TermProduct

/-!
# Fields in another order

A regular functional stays regular when its fields are taken in another order and the Koszul sign
of the parameters is added.  The pairs turned over cost the product of the parameters' degrees,
the rearrangement of the forms that of the form degrees and the rearrangement of the parameters
in front of the integral the mixed products, so that together they cost the product of the word
degrees, which does not depend on the forms.

## Main definitions

* `QuantisationTheory.BVBFV.GluedRegular.inversionExponent`: the pairs a permutation turns over.

## Main results

* `QuantisationTheory.BVBFV.GluedRegular.isLogSum_permute`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
open _root_.BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedRegular

attribute [local instance] emptyChartedSpace emptyIsManifold

/-- The parity of the pairs a permutation turns over. -/
def inversionExponent {k k' : ℕ} (π : Fin k ≃ Fin k') (d : Fin k → ℤ) : ℤ :=
  ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y ∧ π y < π x), d x * d y

/-- The exponent of sorting a list given entry by entry: a sum over the pairs against the
order. -/
theorem sortingParity_ofFn {α : Type*} [LinearOrder α] : ∀ {k : ℕ} (f : Fin k → ℤ × α),
    sortingParity (List.ofFn f) =
      ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y ∧ (f y).2 < (f x).2), (f x).1 * (f y).1
  | 0, f => by simp [sortingParity]
  | k + 1, f => by
    have hhead : ((List.ofFn fun i : Fin k => f i.succ).filter
        (fun z => z.2 < (f 0).2) |>.map Prod.fst).sum =
        ∑ y : Fin k, if (f y.succ).2 < (f 0).2 then (f y.succ).1 else 0 := by
      rw [← List.sum_ofFn, List.ofFn_eq_map, List.ofFn_eq_map]
      induction List.finRange k with
      | nil => rfl
      | cons a l ih => by_cases h : (f a.succ).2 < (f 0).2 <;> simp [h, ih]
    rw [List.ofFn_succ, sortingParity, hhead, sortingParity_ofFn, Fin.sum_univ_succ,
      Finset.sum_filter, Fin.sum_univ_succ, Finset.mul_sum]
    simp [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_pos]

/-- **A product of factors in another order**, behind a first one. -/
theorem wedgeValue_cons_ofFn_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : HomForm V) {k k' : ℕ} (π : Fin k ≃ Fin k') (F : Fin k' → HomForm V) {M : ℕ}
    (w : Fin M → V) :
    wedgeValue (a :: List.ofFn fun x => F (π x)) w =
      signValue (inversionExponent π fun x => ((F (π x)).1 : ℤ)).negOnePow *
        wedgeValue (a :: List.ofFn F) w := by
  have hperm : ((List.finRange k).map π).Perm (List.finRange k') :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange k).map π.injective)
      (List.nodup_finRange k')).2 fun b =>
        ⟨fun _ => List.mem_finRange b,
          fun _ => List.mem_map.2 ⟨π.symm b, List.mem_finRange _, π.apply_symm_apply b⟩⟩
  have hleft : (List.ofFn fun x => F (π x)) = ((List.finRange k).map π).map F := by
    rw [List.map_map, List.ofFn_eq_map]
    rfl
  have hright : List.ofFn F = (List.finRange k').map F := List.ofFn_eq_map
  have hsign : sortingSign (keyed (fun b => ((F b).1 : ℤ)) id ((List.finRange k).map π)) =
      (inversionExponent π fun x => ((F (π x)).1 : ℤ)).negOnePow := by
    rw [sortingSign, keyed, List.map_map, ← List.ofFn_eq_map, sortingParity_ofFn]
    rfl
  rw [hleft, hright]
  refine wedgeValue_cons_congr a (degreeSum_perm (hperm.map F)) (fun M v => ?_) w
  have h := wedgeValue_perm F (g := id) hperm
    ((List.map_id _).symm ▸ (List.nodup_finRange k).map π.injective) v
  rw [hsign, sortingSign_eq_one (l := keyed (fun b => ((F b).1 : ℤ)) id (List.finRange k'))
    (List.pairwise_map.2 ((List.pairwise_lt_finRange _).imp fun hlt => le_of_lt hlt)),
    show signValue 1 = 1 by simp [signValue], one_mul] at h
  rw [← h, ← mul_assoc, signValue_mul_self, one_mul]

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {aPart : Set N} {k k' : ℕ} {c : Fin k' → WordKind ι}

/-- The term with the fields in another order. -/
@[reducible] def permutedTerm (π : Fin k ≃ Fin k') (z : ℂ) (t : CornerTerm n N k) :
    CornerTerm n N k' where
  weight := z * t.weight
  points := t.points
  place := t.place ∘ π.symm
  surjective_place := t.surjective_place.comp π.symm.surjective
  degree := t.degree
  kernel := t.kernel

/-- The integrand with the fields in another order. -/
theorem integrand_permutedTerm (π : Fin k ≃ Fin k') (z : ℂ) (t : CornerTerm n N k)
    (q : Fin k' → ℕ) (β : ∀ a, KindForms n N aPart ((c a).inDegree (q a))) :
    t.integrand (fun x => (c (π x)).inDegree (q (π x))) (fun x => β (π x)) = fun x y w =>
      ((signValue (inversionExponent π fun x => (q (π x) : ℤ)).negOnePow : ℝ) : ℂ) *
        (permutedTerm π z t).integrand (fun a => (c a).inDegree (q a)) β x y w := by
  funext x y w
  simp only [CornerTerm.integrand]
  rw [← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  have h := wedgeValue_cons_ofFn_comp (⟨t.degree, t.kernel y⟩ : HomForm (PowerVector n t.points)) π
    (fun b => ⟨q b, (show EuclideanSpace ℝ (Fin n) [⋀^Fin (q b)]→L[ℝ] ℝ from
      (β b).1 (y (t.place (π.symm b)))).compContinuousLinearMap
        (ContinuousLinearMap.proj (t.place (π.symm b)))⟩) (fun r => (w r).2)
  refine Eq.trans (congrArg (fun L => wedgeValue (_ :: L) _)
    (congrArg List.ofFn (funext fun b => ?_))) h
  rw [π.symm_apply_apply]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] in
/-- The parameters in front of the integral, in both orders. -/
theorem parameterExponent_permutedTerm (π : Fin k ≃ Fin k') (z : ℂ) (t : CornerTerm n N k)
    (q : Fin k' → ℕ) :
    (inversionExponent π fun x =>
          compositeDegree n (c (π x)).1 (c (π x)).2.1.length - q (π x)) +
        t.parameterExponent (c ∘ π) (fun x => q (π x)) +
        (inversionExponent π fun x => (q (π x) : ℤ)) =
      (permutedTerm π z t).parameterExponent c q +
        (inversionExponent π fun x => compositeDegree n (c (π x)).1 (c (π x)).2.1.length) -
        2 * ∑ x, ∑ y ∈ Finset.univ.filter (fun y => x < y ∧ π y < π x),
          (compositeDegree n (c (π x)).1 (c (π x)).2.1.length - q (π x)) * q (π y) := by
  set e : Fin k → ℤ := fun x => compositeDegree n (c (π x)).1 (c (π x)).2.1.length - q (π x)
  set u : Fin k → ℤ := fun x => q (π x)
  set P : ℤ := ((t.points * n + t.degree : ℕ) : ℤ)
  have hl : t.parameterExponent (c ∘ π) (fun x => q (π x)) =
      ∑ x, (e x * P + ∑ y, if y < x then e x * u y else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [comp_apply, e, u, P, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum,
      Finset.sum_filter, mul_ite, mul_zero, Nat.cast_ite, Nat.cast_zero]
  have hr : (permutedTerm π z t).parameterExponent c q =
      ∑ x, (e x * P + ∑ y, if π y < π x then e x * u y else 0) := by
    rw [CornerTerm.parameterExponent, ← π.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [e, u, P, Finset.sum_filter, Nat.cast_add, Nat.cast_sum, mul_add,
      Finset.mul_sum, mul_ite, mul_zero, Nat.cast_ite, Nat.cast_zero]
    rw [← π.sum_comp]
  have hswap : ∑ x, ∑ y, (if x < y ∧ π y < π x then e y * u x else 0) =
      ∑ x, ∑ y, (if y < x ∧ π x < π y then e x * u y else 0) := Finset.sum_comm
  have hd : (fun x => compositeDegree n (c (π x)).1 (c (π x)).2.1.length) = fun x => e x + u x :=
    funext fun x => by simp [e, u]
  rw [hl, hr, hd]
  simp only [inversionExponent, Finset.sum_filter, Finset.sum_add_distrib, Finset.mul_sum]
  have key : ∀ x y : Fin k,
      (if y < x then e x * u y else 0) - (if π y < π x then e x * u y else 0) =
        (if y < x ∧ π x < π y then e x * u y else 0) -
          (if x < y ∧ π y < π x then e x * u y else 0) := by
    intro x y
    rcases lt_trichotomy x y with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · have hne : π y ≠ π x := fun he => h.ne (π.injective he)
      rcases lt_or_gt_of_ne hne with g | g <;> simp [h, h.not_gt, g, g.not_gt]
  have hkey := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl fun x _ =>
    Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin k))) rfl fun y _ => key x y
  simp only [Finset.sum_sub_distrib] at hkey
  simp only [add_mul, mul_add, ite_add_zero, Finset.sum_add_distrib, mul_ite, mul_zero]
  simp only [two_mul, ite_add_zero, Finset.sum_add_distrib]
  simp only [mul_comm (u _) (e _)]
  linear_combination hkey - hswap

variable [T2Space N] [CompactSpace N]

/-- **Regular functionals of fields in another order are regular**, with the Koszul sign of the
parameters. -/
theorem isLogSum_permute {oN : Manifold.Orientation (𝓡 n) N} (π : Fin k ≃ Fin k')
    {Φ : FieldFunction n N aPart (c ∘ π)} (hΦ : IsLogSum oN (c ∘ π) Φ) :
    IsLogSum oN c fun q β =>
      (((inversionExponent π fun x =>
        compositeDegree n (c (π x)).1 (c (π x)).2.1.length - q (π x)).negOnePow : ℤˣ) : ℤ) *
        Φ (fun x => q (π x)) fun x => β (π x) := by
  obtain ⟨ts, hts, hv⟩ := hΦ
  let z : ℂ := (((inversionExponent π fun x =>
    compositeDegree n (c (π x)).1 (c (π x)).2.1.length).negOnePow : ℤˣ) : ℤ)
  refine ⟨ts.map (permutedTerm π z), fun u hu => ?_, fun q β => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    have hlog : IsLogForm (permutedTerm π z t).kernel :=
      isLogForm_kernel (t := t) (hts t ht).1 (hts t ht).2.1
    refine ⟨(hts t ht).1, (hts t ht).2.1, fun q β => ?_⟩
    exact isConfigurationIntegrable_integrand (t := permutedTerm π z t) hlog
      (fun a => (c a).inDegree (q a)) β
  · simp only [hv]
    rw [List.map_map, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
    simp only [comp_apply, CornerTerm.value]
    rw [integrand_permutedTerm π z t q β, _root_.BVBFV.configurationIntegral_mul_left]
    have hsign : (inversionExponent π fun x =>
          compositeDegree n (c (π x)).1 (c (π x)).2.1.length - q (π x)).negOnePow *
        (t.parameterExponent (c ∘ π) fun x => q (π x)).negOnePow *
        (inversionExponent π fun x => (q (π x) : ℤ)).negOnePow =
        (inversionExponent π fun x =>
          compositeDegree n (c (π x)).1 (c (π x)).2.1.length).negOnePow *
        ((permutedTerm π z t).parameterExponent c q).negOnePow := by
      rw [← Int.negOnePow_add, ← Int.negOnePow_add, ← Int.negOnePow_add,
        parameterExponent_permutedTerm π z t q, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one,
        add_comm]
    replace hsign := congrArg (fun s : ℤˣ => ((s : ℤ) : ℂ)) hsign
    push_cast at hsign
    simp only [signValue, permutedTerm, z, Complex.ofReal_intCast] at hsign ⊢
    linear_combination (t.weight * configurationIntegral (emptyOrientation n) oN
      ((permutedTerm π z t).integrand (fun a => (c a).inDegree (q a)) β)) * hsign

end QuantisationTheory.BVBFV.GluedRegular

end
