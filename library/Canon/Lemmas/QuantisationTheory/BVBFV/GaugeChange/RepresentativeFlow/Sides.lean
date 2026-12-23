/-
A change of the representatives of one side by primitives is exact.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.Leg
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Existence

/-!
# Changes of one side by primitives

For primitives of the representatives of one side, moving these by `d a + a D` and the propagator
by the products of the primitives with the representatives of the other side changes the state by a
value of the master operator with the derivation by the differential.

## Main definitions

* `QuantisationTheory.BVBFV.firstTests`, `QuantisationTheory.BVBFV.secondTests`: the test forms.

## Main results

* `QuantisationTheory.BVBFV.flowFormA_firstTests`, `QuantisationTheory.BVBFV.flowFormB_secondTests`:
  the test forms move the representatives by the changes of the primitives.
* `QuantisationTheory.BVBFV.pairs_firstTests`, `QuantisationTheory.BVBFV.pairs_secondTests`: the pairs
  of the test forms give the sums of products.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology FieldTheoryResults.BV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV AcyclicPair

variable {n : ℕ} {P : PolarisedManifold n}

/-- A value on pairs sees the left form only as a form of some degree. -/
theorem crossValue_congr_left {p p' q N : ℕ} {a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ}
    {a' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p']→L[ℝ] ℝ}
    (h : (⟨p, a⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨p', a'⟩)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b w = crossValue a' b w := by
  cases h
  rfl

/-- The same on the right. -/
theorem crossValue_congr_right {p q q' N : ℕ} (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    {b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ}
    {b' : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q']→L[ℝ] ℝ}
    (h : (⟨q, b⟩ : HomForm (EuclideanSpace ℝ (Fin (n + 1)))) = ⟨q', b'⟩)
    (w : Fin N → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b w = crossValue a b' w := by
  cases h
  rfl

/-- A sum over the indices with a property aimed at one index. -/
theorem sum_filter_target {R : Type} [Fintype R] {Q : R → Prop} [DecidablePred Q] (r : R)
    {A : {r // Q r} → Prop} [DecidablePred A] (hA : ∀ t, A t ↔ t.1 = r) (f : {r // Q r} → ℝ) :
    ∑ t ∈ Finset.univ.filter A, f t = if h : Q r then f ⟨r, h⟩ else 0 := by
  split
  next h =>
    refine Finset.sum_eq_single (⟨r, h⟩ : {r // Q r}) (fun t ht hne => ?_) fun hm => ?_
    · exact absurd (Subtype.ext ((hA t).1 (Finset.mem_filter.1 ht).2)) hne
    · exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, (hA _).2 rfl⟩) hm
  next h =>
    refine Finset.sum_eq_zero fun t ht => ?_
    exact absurd ((hA t).1 (Finset.mem_filter.1 ht).2 ▸ t.2) h

variable (W : ResidualSpace P)

/-- The coordinates whose representatives of the `A`-fields can be moved. -/
abbrev firstTests : Type := {r : W.Res // 1 ≤ W.deg r}

/-- The coordinates whose representatives of the `B`-fields can be moved. -/
abbrev secondTests : Type := {r : W.Res // W.deg r ≤ n}

theorem firstTests_le (t : firstTests W) : W.deg t.1 - 1 ≤ n := by
  have := W.deg_le t.1
  omega

theorem secondTests_le (t : secondTests W) : n - W.deg t.1 ≤ n :=
  Nat.sub_le _ _

theorem firstTests_target (t : firstTests W) :
    cond false (n + 1 - W.deg t.1) (W.deg t.1) = W.deg t.1 - 1 + 1 := by
  have := t.2
  simp only [cond_false]
  omega

theorem secondTests_target (t : secondTests W) :
    cond true (n + 1 - W.deg t.1) (W.deg t.1) = n - W.deg t.1 + 1 := by
  have := t.2
  simp only [cond_true]
  omega

variable (a : PrimitivesA W) (b : PrimitivesB W)

open Classical in
/-- The changes of the test forms on the side of the `A`-fields. -/
theorem flowFormA_firstTests (r : W.Res) (x : P.M)
    (w : Fin (W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    flowFormA W (inA := fun _ => false) (hp := firstTests_le W) (β := fun t => (a t.1).1)
        (Subtype.val : firstTests W → W.Res) r x w = (changeFormA a r).1 x w := by
  have e : (changeFormA a r).1 x w =
      degreeCast (W.deg r) (Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1) x w +
        ∑ s, W.differential r s * degreeCast (W.deg r) (a s).1 x w :=
    congrArg₂ (· + ·) rfl (map_sum (formEval x w) _ _)
  have hv : ∀ (t : firstTests W) (b : Bool), wedgeValue
      [⟨_, (withTests W (fun _ : firstTests W => false) (firstTests_le W) fun t => (a t.1).1).chi
        (Sum.inr (t, b)) x⟩] w =
      wedgeValue [⟨W.deg t.1 - 1 + b.toNat, probeForm (fun t : firstTests W => (a t.1).1) (t, b) x⟩]
        w := fun t b =>
    congrArg (fun f => wedgeValue [f] w)
      (probeChi_apply (inA := fun _ : firstTests W => false) (β := fun t => (a t.1).1) rfl x)
  rw [e, flowFormA]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun s _ => ?_)
  · refine (sum_filter_target r (fun t => by simp) _).trans ?_
    rw [degreeCast_apply]
    split
    next h => exact hv ⟨r, h⟩ true
    next h => exact (wedgeValue_singleton_of_ne (by omega) _ w).symm
  · by_cases hD : W.differential r s = 0
    · rw [hD, zero_mul, zero_mul]
    refine congrArg (_ * ·) ((sum_filter_target s (fun t => by simp) _).trans ?_)
    have hs := not_imp_comm.1 (W.differential_eq_zero r s) hD
    rw [degreeCast_apply, dif_pos (by omega)]
    exact hv ⟨s, by omega⟩ false

open Classical in
/-- The changes of the test forms on the side of the `B`-fields. -/
theorem flowFormB_secondTests (r : W.Res) (x : P.M)
    (w : Fin (n + 1 - W.deg r) → EuclideanSpace ℝ (Fin (n + 1))) :
    flowFormB W (inA := fun _ => true) (hp := secondTests_le W) (β := fun t => (b t.1).1)
        (Subtype.val : secondTests W → W.Res) r x w = (changeFormB b r).1 x w := by
  have e : (changeFormB b r).1 x w =
      degreeCast (n + 1 - W.deg r) (Manifold.extDeriv (𝓡∂ (n + 1)) (b r).1) x w +
        ∑ q, dualSign W q * W.differential q r * degreeCast (n + 1 - W.deg r) (b q).1 x w :=
    congrArg₂ (· + ·) rfl (map_sum (formEval x w) _ _)
  have hv : ∀ (t : secondTests W) (c : Bool), wedgeValue
      [⟨_, (withTests W (fun _ : secondTests W => true) (secondTests_le W)
        fun t => (b t.1).1).chiDual (Sum.inr (t, c)) x⟩] w =
      wedgeValue
        [⟨n - W.deg t.1 + c.toNat, probeForm (fun t : secondTests W => (b t.1).1) (t, c) x⟩]
        w := fun t c =>
    congrArg (fun f => wedgeValue [f] w)
      (probeChiDual_apply (inA := fun _ : secondTests W => true) (hp := secondTests_le W)
        (β := fun t => (b t.1).1) rfl x)
  rw [e, flowFormB]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun q _ => ?_)
  · refine (sum_filter_target r (fun t => by simp) _).trans ?_
    rw [degreeCast_apply]
    split
    next h => exact hv ⟨r, h⟩ true
    next h => exact (wedgeValue_singleton_of_ne (by omega) _ w).symm
  · by_cases hD : W.differential q r = 0
    · rw [hD, mul_zero, zero_mul, zero_mul]
    refine congrArg (_ * ·) ((sum_filter_target q (fun t => by simp) _).trans ?_)
    have hq := not_imp_comm.1 (W.differential_eq_zero q r) hD
    have := W.deg_le r
    rw [degreeCast_apply, dif_pos (by omega)]
    exact hv ⟨q, by omega⟩ false

open Classical in
/-- The products of the test forms of the `A`-side with the dual representatives. -/
theorem pairs_firstTests
    {χ : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W.deg r)]→L[ℝ] ℝ}
    (B : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - W.deg r))
    (q : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    (-firstSum W a B) q u =
      ∑ t : firstTests W, (leafPairSign n (fun t => W.deg t.1 - 1) (fun _ => false) t : ℝ) *
        (-1) ^ ((withTests W (fun _ => false) (firstTests_le W) fun t => (a t.1).1).deg
          (leafPairLeft W (hp := firstTests_le W) (Subtype.val : firstTests W → W.Res) t) + 1) *
        crossValue (complexChi W (fun _ => false) (firstTests_le W) (fun t => (a t.1).1) χ
            (leafPairLeft W (hp := firstTests_le W) (Subtype.val : firstTests W → W.Res) t) q.1)
          (complexChiDual W (fun _ => false) (firstTests_le W) (fun t => (a t.1).1)
            (fun r => (B r).1)
            (leafPairRight W (hp := firstTests_le W) (Subtype.val : firstTests W → W.Res) t) q.2)
          u := by
  refine (congrArg Neg.neg (productSum_apply (kernelSign W) a B n q u)).trans ?_
  rw [← Finset.sum_neg_distrib]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => 1 ≤ W.deg r)]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_)
    (Finset.sum_eq_zero fun r _ => neg_eq_zero.2 (mul_eq_zero_of_right _ (crossValue_eq_zero_of_ne
      (by have := r.2; have := W.deg_le r.1; omega) _ _ _)))).trans (add_zero _)
  obtain ⟨r, hr⟩ := t
  show -(kernelSign W r * crossValue ((a r).1 q.1) ((B r).1 q.2) u) =
    (leafPairSign n (fun t : firstTests W => W.deg t.1 - 1) (fun _ => false) ⟨r, hr⟩ : ℝ) *
      (-1) ^ (probeDegree n (fun t : firstTests W => W.deg t.1 - 1) (fun _ => false)
        ((⟨r, hr⟩ : firstTests W), false) + 1) *
    crossValue (probeChi (fun _ : firstTests W => false) (fun t => (a t.1).1)
      ((⟨r, hr⟩ : firstTests W), false) q.1) ((B r).1 q.2) u
  refine Eq.trans ?_ (congrArg (_ * ·) (crossValue_congr_left (probeChi_apply
    (inA := fun _ : firstTests W => false) (β := fun t : firstTests W => (a t.1).1)
    (te := (⟨r, hr⟩, false)) rfl q.1) _ u).symm)
  refine (neg_mul_eq_neg_mul _ _).trans (congrArg (· * crossValue ((a r).1 q.1) _ u) ?_)
  simp only [kernelSign, leafPairSign, cond_false, probeDegree, Bool.toNat_false, add_zero]
  rw [show W.deg r = W.deg r - 1 + 1 by omega,
    show (1 : ℤ) + (n : ℤ) * ((W.deg r - 1 + 1 - 1 : ℕ) : ℤ) =
      ((1 + n * (W.deg r - 1) : ℕ) : ℤ) by push_cast [Nat.add_sub_cancel]; ring,
    Int.cast_negOnePow_natCast, ← pow_add, Nat.add_sub_cancel,
    show n + (n + 1) * (W.deg r - 1 + 1) = (n + 1) * (W.deg r - 1) + (2 * n + 1) by ring,
    show 1 + n * (W.deg r - 1) + (W.deg r - 1 + 1) = (n + 1) * (W.deg r - 1) + 2 * 1 by ring,
    pow_add, pow_add, pow_succ, pow_mul]
  simp [pow_add, pow_mul]

open Classical in
/-- The products of the representatives with the test forms of the `B`-side. -/
theorem pairs_secondTests
    (A : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (W.deg r))
    {χd : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W.deg r)]→L[ℝ] ℝ}
    (q : P.M × P.M)
    (u : Fin n → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :
    (-secondSum W A b) q u =
      ∑ t : secondTests W, (leafPairSign n (fun t => n - W.deg t.1) (fun _ => true) t : ℝ) *
        (-1) ^ ((withTests W (fun _ => true) (secondTests_le W) fun t => (b t.1).1).deg
          (leafPairLeft W (hp := secondTests_le W) (Subtype.val : secondTests W → W.Res) t) + 1) *
        crossValue (complexChi W (fun _ => true) (secondTests_le W) (fun t => (b t.1).1)
            (fun r => (A r).1)
            (leafPairLeft W (hp := secondTests_le W) (Subtype.val : secondTests W → W.Res) t) q.1)
          (complexChiDual W (fun _ => true) (secondTests_le W) (fun t => (b t.1).1) χd
            (leafPairRight W (hp := secondTests_le W) (Subtype.val : secondTests W → W.Res) t) q.2)
          u := by
  refine (congrArg Neg.neg
    (productSum_apply (fun r => kernelSign W r * (-1) ^ W.deg r) A b n q u)).trans ?_
  rw [← Finset.sum_neg_distrib]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r => W.deg r ≤ n)]
  refine (congrArg₂ (· + ·) (Finset.sum_congr rfl fun t _ => ?_)
    (Finset.sum_eq_zero fun r _ => neg_eq_zero.2 (mul_eq_zero_of_right _ (crossValue_eq_zero_of_ne
      (by have := r.2; have := W.deg_le r.1; omega) _ _ _)))).trans (add_zero _)
  obtain ⟨r, hr⟩ := t
  show -(kernelSign W r * (-1) ^ W.deg r * crossValue ((A r).1 q.1) ((b r).1 q.2) u) =
    (leafPairSign n (fun t : secondTests W => n - W.deg t.1) (fun _ => true) ⟨r, hr⟩ : ℝ) *
      (-1) ^ (W.deg r + 1) *
    crossValue ((A r).1 q.1) (probeChiDual (fun _ : secondTests W => true) (secondTests_le W)
      (fun t => (b t.1).1) ((⟨r, hr⟩ : secondTests W), false) q.2) u
  refine Eq.trans ?_ (congrArg (_ * ·) (crossValue_congr_right _ (probeChiDual_apply
    (inA := fun _ : secondTests W => true) (hp := secondTests_le W)
    (β := fun t : secondTests W => (b t.1).1) (te := (⟨r, hr⟩, false)) rfl q.2) u).symm)
  refine (neg_mul_eq_neg_mul _ _).trans (congrArg (· * crossValue ((A r).1 q.1) _ u) ?_)
  obtain ⟨k, hk⟩ : ∃ k, n = W.deg r + k := ⟨n - W.deg r, by omega⟩
  simp only [kernelSign, leafPairSign, cond_true]
  rw [show n - W.deg r = k by omega, show (n : ℤ) + ((n : ℤ) + 1) * (k : ℤ) =
      ((n + (n + 1) * k : ℕ) : ℤ) by push_cast; ring,
    Int.cast_negOnePow_natCast, ← pow_add, ← pow_add]
  have hpar : (-1 : ℝ) ^ ((n + 1) * k) = (-1) ^ ((n + 1) * W.deg r) := by
    refine neg_one_pow_congr ?_
    simp only [hk, parity_simps]
    tauto
  rw [show n + (n + 1) * k + (W.deg r + 1) = n + W.deg r + 1 + (n + 1) * k by ring,
    show n + (n + 1) * W.deg r + W.deg r = n + W.deg r + (n + 1) * W.deg r by ring,
    pow_add, pow_add, pow_add, hpar, pow_add, pow_one]
  ring

end QuantisationTheory.BVBFV

end
