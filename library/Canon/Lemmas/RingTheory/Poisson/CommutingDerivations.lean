import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.RingTheory.Derivation.Basic

/-!
# Poisson brackets in coordinates

Let commuting derivations `∂ i` of a commutative algebra `R` over a field of characteristic zero
be dual to elements `x i`.  An antisymmetric family `c i j` defines the biderivation
`{f, g} = ∑ i, ∑ j, c i j * ∂ i f * ∂ j g`, and this is a Poisson bracket as soon as the Jacobi
identity holds on the coordinates `x i`.

## Main results

* `PoissonAlgebra.exists_bracket_eq_sum_derivations`: the Poisson bracket in coordinates.
-/

open Finset

namespace PoissonAlgebra

variable {k R κ : Type*} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Fintype κ]

/-- An antisymmetric family gives a Poisson bracket in coordinates when the Jacobi identity holds
on the coordinates. -/
theorem exists_bracket_eq_sum_derivations (d : κ → Derivation k R R) (x : κ → R)
    (hdx : ∀ i j, i ≠ j → d i (x j) = 0) (hdx₁ : ∀ i, d i (x i) = 1)
    (hdd : ∀ i j f, d i (d j f) = d j (d i f)) (c : κ → κ → R) (hc : ∀ i j, c i j = -c j i)
    (br : R → R → R) (hbr : ∀ f g, br f g = ∑ i, ∑ j, c i j * (d i f * d j g))
    (hjac : ∀ i j l, br (x i) (br (x j) (x l)) =
      br (br (x i) (x j)) (x l) + br (x j) (br (x i) (x l))) :
    ∃ P : PoissonAlgebra k R, ∀ f g, P.bracket f g = br f g := by
  classical
  have hadd₁ : ∀ f f' g, br (f + f') g = br f g + br f' g := fun f f' g ↦ by
    simp only [hbr, map_add, add_mul, mul_add, sum_add_distrib]
  have hadd₂ : ∀ f g g', br f (g + g') = br f g + br f g' := fun f g g' ↦ by
    simp only [hbr, map_add, mul_add, sum_add_distrib]
  have hskew : ∀ f g, br f g = -br g f := fun f g ↦ by
    rw [hbr, hbr, sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ ↦ by rw [hc j i]; ring
  have hneg : ∀ f g, br f (-g) = -br f g := fun f g ↦ by
    simp only [hbr, map_neg, mul_neg, sum_neg_distrib]
  have hfield : ∀ f g, br f g = ∑ j, br f (x j) * d j g := fun f g ↦ by
    have hx : ∀ j, br f (x j) = ∑ i, c i j * d i f := fun j ↦ by
      rw [hbr]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [sum_eq_single j (fun b _ hb ↦ by rw [hdx b j hb, mul_zero, mul_zero]) (by simp),
        hdx₁, mul_one]
    simp only [hx, hbr, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  let S : R → R → R → R := fun f g h ↦
    ∑ i, ∑ j, br f (x i) * br g (x j) * d i (d j h)
  have hS : ∀ f g h, S f g h = S g f h := fun f g h ↦ by
    simp only [S]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [hdd]; ring
  have h₂ : ∀ f g h, br f (br g h) = (∑ j, br f (br g (x j)) * d j h) + S f g h := fun f g h ↦ by
    rw [hfield f (br g h), hfield g h]
    simp only [S, map_sum, Derivation.leibniz, smul_eq_mul, mul_add, mul_sum, sum_add_distrib]
    rw [add_comm]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [hfield f (br g (x j)), sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
    · exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  let J : R → R → R → R := fun f g h ↦ br f (br g h) - br (br f g) h - br g (br f h)
  have hJ : ∀ f g h, J f g h = ∑ j, J f g (x j) * d j h := fun f g h ↦ by
    simp only [J, h₂ f g h, h₂ g f h, hS f g h, hfield (br f g) h, sub_mul, sum_sub_distrib]
    ring
  have hcyc : ∀ f g h, J f g h = J h f g := fun f g h ↦ by
    simp only [J]
    rw [hskew (br f g) h, hskew (br h f) g, hskew f h, hskew h g, hneg, hneg]
    ring
  have hJ₀ : ∀ i j l, J (x i) (x j) (x l) = 0 := fun i j l ↦ by
    simp only [J, hjac i j l]
    ring
  have hJ₁ : ∀ f i j, J (x i) (x j) f = 0 := fun f i j ↦ by
    rw [hJ]
    exact sum_eq_zero fun l _ ↦ by rw [hJ₀, zero_mul]
  have hJ₂ : ∀ f g j, J (x j) f g = 0 := fun f g j ↦ by
    rw [hJ]
    exact sum_eq_zero fun l _ ↦ by rw [hcyc, hJ₁, zero_mul]
  have hJ₃ : ∀ f g h, J f g h = 0 := fun f g h ↦ by
    rw [hJ]
    exact sum_eq_zero fun l _ ↦ by rw [hcyc, hJ₂, zero_mul]
  refine ⟨⟨LinearMap.mk₂ k br hadd₁ (fun a f g ↦ ?_) hadd₂ (fun a f g ↦ ?_), fun f ↦ ?_,
    fun f g h ↦ ?_, fun f g h ↦ ?_⟩, fun f g ↦ rfl⟩
  · simp only [hbr, Derivation.map_smul, smul_mul_assoc, mul_smul_comm, smul_sum]
  · simp only [hbr, Derivation.map_smul, mul_smul_comm, smul_sum]
  · have h₀ : (2 : k) • br f f = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hskew]
      exact add_neg_cancel _
    exact (smul_eq_zero_iff_right (two_ne_zero : (2 : k) ≠ 0)).mp h₀
  · have := hJ₃ f g h
    simp only [J] at this
    simp only [LinearMap.mk₂_apply]
    rwa [sub_sub, sub_eq_zero] at this
  · simp only [LinearMap.mk₂_apply, hbr, Derivation.leibniz, smul_eq_mul, mul_add,
      sum_add_distrib, sum_mul, mul_sum]
    rw [add_comm]
    congr 1 <;> exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

end PoissonAlgebra
