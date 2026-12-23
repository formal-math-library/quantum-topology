import Canon.DerivedGeometry.DifferentialOperator
import Canon.Lemmas.Algebra.Homology.DerivedCategory.TorsionComplexes

/-!
# Maps from complexes with torsion cohomology

Let `a` be a function on an affine scheme. There are no maps in the derived category of modules over
the differential operators from a complex, whose cohomology is killed by powers of `a`, to a module
on which `a` is invertible.

## Main result

* `SatakeTheory.MainEquivalence.hom_eq_zero_of_bijective`
-/

universe u

open DerivedGeometry

namespace SatakeTheory.MainEquivalence

/-- If the commutator with `r` lowers the order, the powers of `r` move to the right. -/
private theorem exists_pow_mul_eq {R : Type*} [Ring R] {r : R} {F : ℕ → R → Prop}
    (h0 : ∀ P, F 0 P → P * r = r * P) (hF : ∀ n P, F (n + 1) P → ∃ C, F n C ∧ P * r = r * P + C)
    (n : ℕ) (P : R) (hP : F n P) :
    (∃ Q, r ^ (n + 1) * P = Q * r) ∧ (P * r = 0 → r ^ (n + 1) * P = 0) := by
  induction n generalizing P with
  | zero =>
    rw [zero_add, pow_one, ← h0 P hP]
    exact ⟨⟨P, rfl⟩, id⟩
  | succ n ih =>
    obtain ⟨C, hC, h⟩ := hF n P hP
    obtain ⟨⟨Q, hQ⟩, hC0⟩ := ih C hC
    rw [pow_succ, mul_assoc, eq_sub_of_add_eq h.symm, mul_sub, hQ]
    refine ⟨⟨r ^ (n + 1) * P - Q, by rw [sub_mul, mul_assoc]⟩, fun h' => ?_⟩
    rw [h', mul_zero, zero_sub, ← hQ, hC0, neg_zero]
    rw [eq_sub_of_add_eq' h.symm, sub_mul, h', zero_mul, mul_assoc, h', mul_zero, sub_zero]

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
  [HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k A))]
  {N : DerivedCategory (ModuleCat.{u} (differentialOperators k A))}

/-- **There are no maps from a complex** whose cohomology is killed by powers of a function to a
module on which the function is invertible. -/
theorem hom_eq_zero_of_bijective (a : A)
    (hN : ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} (differentialOperators k A)) i).obj N),
      ∃ q : ℕ, (mulOperator (a ^ q) : differentialOperators k A) • x = 0)
    {F : ModuleCat.{u} (differentialOperators k A)}
    (hF : Function.Bijective fun x : F => (mulOperator a : differentialOperators k A) • x) (n : ℤ)
    (u : N ⟶ (DerivedCategory.singleFunctor _ n).obj F) : u = 0 := by
  refine DerivedCategory.eq_zero_of_torsionComplexes (r := mulOperator a) (fun P => ?_)
    (fun i x => ?_) (DerivedCategory.bijective_smul_single hF n) u
  · obtain ⟨n, hn⟩ := P.2
    exact ⟨n + 1, exists_pow_mul_eq
      (F := fun n (P : differentialOperators k A) => IsDifferentialOperatorLE A n P.1)
      (fun P hP => Subtype.ext (LinearMap.ext fun x => hP a x))
      (fun n P hP => ⟨⟨scalarCommutator (P : Module.End k A) a, n, hP a⟩, hP a,
        Subtype.ext (LinearMap.ext fun x => (add_sub_cancel _ _).symm)⟩) n P hn⟩
  · obtain ⟨q, hq⟩ := hN i x
    exact ⟨q, by rwa [← map_pow]⟩

end SatakeTheory.MainEquivalence
