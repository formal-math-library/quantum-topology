/-
Classes of even degrees.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart

/-!
# Even classes

A class all of whose parts of odd degree vanish is central in the cohomology ring, and so are all
its pull-backs.

## Main definitions

* `StableMappingClass.Recon.IsEvenClass x`: the parts of odd degree vanish.

## Main results

* `IsEvenClass.commute`: such a class is central.
* `IsEvenClass.mul`, `IsEvenClass.pullback`, `IsEvenClass.list_prod`: the closure properties.
-/

open AlgebraicTopology DirectSum StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {x y : ComplexCohomology X}

/-- The parts of odd degree of the class vanish. -/
def IsEvenClass (x : ComplexCohomology X) : Prop :=
  ∀ k, Odd k → degreePart X k x = 0

/-- A homogeneous class of even degree is even. -/
theorem isEvenClass_of_isPureDegree {q : ℕ} (hq : Even q) (hx : IsPureDegree q x) :
    IsEvenClass x := fun k hk => by
  rw [hx.degreePart_eq, if_neg]
  rintro rfl
  exact (Nat.not_odd_iff_even.2 hq) hk

/-- The unit is even. -/
theorem isEvenClass_one : IsEvenClass (1 : ComplexCohomology X) :=
  isEvenClass_of_isPureDegree Even.zero isPureDegree_one

namespace IsEvenClass

/-- Sums of even classes are even. -/
theorem sum {ι : Type*} {s : Finset ι} {a : ι → ComplexCohomology X}
    (h : ∀ i ∈ s, IsEvenClass (a i)) : IsEvenClass (∑ i ∈ s, a i) := fun k hk => by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i hi => h i hi k hk

/-- Multiples of even classes are even. -/
theorem smul (c : ℂ) (h : IsEvenClass x) : IsEvenClass (c • x) := fun k hk => by
  rw [map_smul, h k hk, smul_zero]

/-- Products of even classes are even. -/
theorem mul (hx : IsEvenClass x) (hy : IsEvenClass y) : IsEvenClass (x * y) := fun k hk => by
  rw [degreePart_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  subst hp
  rcases Nat.even_or_odd p.1 with h | h
  · rw [hy p.2 (Nat.odd_add'.1 hk |>.2 h), mul_zero]
  · rw [hx p.1 h, zero_mul]

/-- Powers of even classes are even. -/
theorem pow (hx : IsEvenClass x) : ∀ n : ℕ, IsEvenClass (x ^ n)
  | 0 => by rw [pow_zero]; exact isEvenClass_one
  | n + 1 => by rw [pow_succ]; exact (pow hx n).mul hx

/-- Products of lists of even classes are even. -/
theorem list_prod : ∀ {l : List (ComplexCohomology X)},
    (∀ a ∈ l, IsEvenClass a) → IsEvenClass l.prod
  | [], _ => isEvenClass_one
  | a :: l, h => by
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul (list_prod fun b hb => h b (List.mem_cons_of_mem a hb))

/-- Pull-backs of even classes are even. -/
theorem pullback (f : C(Y, X)) (hx : IsEvenClass x) :
    IsEvenClass (ComplexCohomology.pullback f x) := fun k hk => by
  rw [degreePart_pullback, hx k hk, map_zero]

/-- **An even class is central.** -/
theorem commute (hx : IsEvenClass x) (b : ComplexCohomology X) : Commute x b := by
  obtain ⟨s, hs⟩ := exists_sum_degreePart x
  rw [hs]
  refine Commute.sum_left _ _ _ fun q _ => ?_
  rcases Nat.even_or_odd q with hq | hq
  · obtain ⟨a, ha⟩ := isPureDegree_degreePart q x
    rw [ha, ComplexCohomology.of, DirectSum.lof_eq_of]
    exact commute_of_even ℂ hq a b
  · rw [hx q hq]
    exact Commute.zero_left b

end IsEvenClass

end StableMappingClass.Recon
