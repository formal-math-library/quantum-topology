/-
The corner of a primitive idempotent is local.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Primitive
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Algebra.Subalgebra.Lattice

/-!
# Corners of primitive idempotents

In a finite-dimensional algebra every element of the corner of a primitive idempotent `g` is
nilpotent or invertible in the corner, so a decomposition of `g` has an invertible part.

## Main results

* `QuantumGroup.PositivityRoute.IsPrimitiveIdempotent.exists_inverse_of_sum`
-/

open Finset

namespace QuantumGroup.PositivityRoute

variable (K : Type*) {A : Type*} [Field K] [Ring A] [Algebra K A] [FiniteDimensional K A]

include K in
/-- An element of the corner of a primitive idempotent is nilpotent or invertible there. -/
theorem IsPrimitiveIdempotent.isNilpotent_or_exists_inverse {g x : A}
    (hg : IsPrimitiveIdempotent g) (hx : g * x * g = x) :
    IsNilpotent x ∨ ∃ y, g * y * g = y ∧ x * y = g ∧ y * x = g := by
  obtain ⟨hgx, hxg⟩ := corner_mul hg.1 hx
  obtain ⟨p, hp, n, hn⟩ : ∃ p ∈ Algebra.adjoin K ({x} : Set A), ∃ n : ℕ,
      x ^ (n + 1) = x ^ (2 * (n + 1)) * p := by
    let S := Algebra.adjoin K ({x} : Set A)
    let x' : S := ⟨x, Algebra.subset_adjoin rfl⟩
    have : IsArtinianRing S := isArtinian_of_tower K (inferInstance : IsArtinian K S)
    obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes
      ⟨fun m => OrderDual.toDual (Ideal.span ({x' ^ m} : Set S)), fun a b hab => by
        refine OrderDual.toDual_le_toDual.2 (Ideal.span_le.2 (Set.singleton_subset_iff.2 ?_))
        exact Ideal.mem_span_singleton'.2
          ⟨x' ^ (b - a), by rw [← pow_add, Nat.sub_add_cancel hab]⟩⟩
    have h1 : Ideal.span ({x' ^ (n + 1)} : Set S) = Ideal.span {x' ^ (2 * (n + 1))} :=
      OrderDual.toDual_inj.1 ((hn (n + 1) n.le_succ).symm.trans (hn _ (by omega)))
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 (h1 ▸ Ideal.mem_span_singleton_self _)
    refine ⟨q, q.2, n, ?_⟩
    have hcomm : (q : A) * x ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) * q :=
      ((Algebra.commute_of_mem_adjoin_singleton_of_commute q.2 (Commute.refl x)).pow_left _).eq.symm
    rw [← hcomm]
    simpa using (congrArg Subtype.val hq).symm
  have hxp : Commute x p :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute hp (Commute.refl x)
  have hgpow : g * x ^ (n + 1) = x ^ (n + 1) := by rw [pow_succ', ← mul_assoc, hgx]
  have hpowg : x ^ (n + 1) * g = x ^ (n + 1) := by rw [pow_succ, mul_assoc, hxg]
  have hgp : g * p = p * g :=
    (Algebra.commute_of_mem_adjoin_singleton_of_commute hp
      (show Commute g x by rw [Commute, SemiconjBy, hgx, hxg])).eq
  set E := x ^ (n + 1) * p with hE
  have hgE : g * E = E := by rw [hE, ← mul_assoc, hgpow]
  have hEg : E * g = E := by rw [hE, mul_assoc, ← hgp, ← mul_assoc, hpowg]
  have hEE : IsIdempotentElem E := by
    rw [IsIdempotentElem, hE, mul_assoc, ← mul_assoc p, ← ((hxp.pow_left (n + 1)).eq),
      ← mul_assoc, ← mul_assoc, ← pow_add, show n + 1 + (n + 1) = 2 * (n + 1) by omega, ← hn]
  rcases hg.2.2 E hEE (by rw [hgE, hEg]) with h0 | h1
  · left
    refine ⟨n + 1, ?_⟩
    rw [hn, two_mul, pow_add, mul_assoc, ← hE, h0, mul_zero]
  · right
    have hgxn : g * x ^ n = x ^ n * g :=
      ((show Commute g x by rw [Commute, SemiconjBy, hgx, hxg]).pow_right n).eq
    have hxpn : p * x = x * p := hxp.eq.symm
    refine ⟨g * (x ^ n * p) * g, by simp only [← mul_assoc, hg.1.eq]; rw [mul_assoc _ g g, hg.1.eq],
      ?_, ?_⟩
    · rw [← mul_assoc x, ← mul_assoc x g, hxg, ← mul_assoc x, ← pow_succ', ← hE, hEg, h1]
    · calc g * (x ^ n * p) * g * x = g * (x ^ n * (p * x)) := by
            simp only [mul_assoc, hgx]
        _ = g * E := by rw [hxpn, ← mul_assoc (x ^ n), ← pow_succ, hE]
        _ = g := by rw [hgE, h1]

include K in
/-- If elements of the corner of a primitive idempotent add up to it, one of them is invertible
in the corner. -/
theorem IsPrimitiveIdempotent.exists_inverse_of_sum {g : A} (hg : IsPrimitiveIdempotent g)
    {ι : Type*} (s : Finset ι) (x : ι → A) (hx : ∀ a ∈ s, g * x a * g = x a)
    (hsum : ∑ a ∈ s, x a = g) :
    ∃ a ∈ s, ∃ y, g * y * g = y ∧ x a * y = g ∧ y * x a = g := by
  classical
  by_contra hno
  push Not at hno
  let P : A → Prop := fun a => ∃ y, g * y * g = y ∧ a * y = g ∧ y * a = g
  have hright : ∀ a b, g * a * g = a → g * b * g = b → a * b = g → P a := fun a b ha hb hab => by
    refine ⟨b, hb, hab, (hg.2.2 (b * a) ?_ ?_).resolve_left fun h0 => hg.2.1 ?_⟩
    · rw [IsIdempotentElem, mul_assoc, ← mul_assoc a b, hab, (corner_mul hg.1 ha).1]
    · rw [← mul_assoc, (corner_mul hg.1 hb).1, mul_assoc, (corner_mul hg.1 ha).2]
    · rw [← hg.1.eq, ← hab, mul_assoc, ← mul_assoc b, h0, zero_mul, mul_zero]
  have hone : ∀ t : Finset ι, t ⊆ s → ¬ P (∑ a ∈ t, x a) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      rintro - ⟨y, -, hy, -⟩
      exact hg.2.1 (by rw [← hy, sum_empty, zero_mul])
    | insert a t hat ih =>
      intro ht ⟨w, hw, hsw, hws⟩
      have ha := hx a (ht (mem_insert_self a t))
      have hts : t ⊆ s := fun b hb => ht (mem_insert_of_mem hb)
      have ht' : g * (∑ b ∈ t, x b) * g = ∑ b ∈ t, x b := by
        rw [mul_sum, sum_mul]
        exact sum_congr rfl fun b hb => hx b (hts hb)
      have hcorner : ∀ u v, g * u * g = u → g * v * g = v → g * (u * v) * g = u * v :=
        fun u v hu hv => by
          rw [← mul_assoc, (corner_mul hg.1 hu).1, mul_assoc, (corner_mul hg.1 hv).2]
      set u := x a * w with hu
      rw [sum_insert hat, add_mul, ← hu] at hsw
      rcases hg.isNilpotent_or_exists_inverse K (hcorner _ _ ha hw) with ⟨m, hm⟩ | ⟨y, hy, hyu, -⟩
      · have hgu : g * u * g = u := hcorner _ _ ha hw
        refine ih hts (hright _ (w * (g * (∑ j ∈ Finset.range m, u ^ j) * g)) ht' ?_ ?_)
        · exact hcorner _ _ hw (by simp only [← mul_assoc, hg.1.eq]; rw [mul_assoc _ g g, hg.1.eq])
        · have hrest : (∑ b ∈ t, x b) * w = g - u := by rw [← hsw, add_sub_cancel_left]
          have hgeo : (1 - u) * ∑ j ∈ Finset.range m, u ^ j = 1 := by
            rw [mul_neg_geom_sum, hm, sub_zero]
          rw [← mul_assoc, hrest, ← mul_assoc, ← mul_assoc, sub_mul, hg.1.eq,
            (corner_mul hg.1 hgu).2, show g - u = g * (1 - u) by
              rw [mul_sub, mul_one, (corner_mul hg.1 hgu).1],
            mul_assoc g, hgeo, mul_one, hg.1.eq]
      · obtain ⟨b, hb, hab, hba⟩ := hright (x a) (w * y) ha (hcorner _ _ hw hy)
          (by rw [← mul_assoc, hyu])
        exact hno a (ht (mem_insert_self a t)) b hb hab hba
  exact hone s subset_rfl ⟨g, by rw [hg.1.eq, hg.1.eq], by rw [hsum, hg.1.eq],
    by rw [hsum, hg.1.eq]⟩

end QuantumGroup.PositivityRoute
