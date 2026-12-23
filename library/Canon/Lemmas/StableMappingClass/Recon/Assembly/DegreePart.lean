/-
The parts of given degree of a cohomology class.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.VertexIntegrals

/-!
# Homogeneous parts

The part of degree `q` of a class in `H^*(X; ℂ)`.

## Main definitions

* `StableMappingClass.Recon.degreePart X q`: the projection onto the part of degree `q`.

## Main results

* `StableMappingClass.Recon.degreePart_mul`: the parts of a product.
* `StableMappingClass.Recon.degreePart_pullback`: the parts of a pullback.
* `StableMappingClass.Recon.ext_degreePart`: a class is given by its parts.
-/

open DirectSum AlgebraicTopology Finset StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- The projection of `H^*(X; ℂ)` onto its part of degree `q`. -/
def degreePart (X : Type u) [TopologicalSpace X] (q : ℕ) :
    ComplexCohomology X →ₗ[ℂ] ComplexCohomology X :=
  (ComplexCohomology.of q).comp (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) q)

/-- The part of degree `q` is homogeneous. -/
theorem isPureDegree_degreePart (q : ℕ) (x : ComplexCohomology X) :
    IsPureDegree q (degreePart X q x) :=
  ⟨_, rfl⟩

/-- The part of degree zero. -/
theorem degreePart_zero : degreePart X 0 = ComplexCohomology.degreeZero X := rfl

/-- The parts of a homogeneous class. -/
theorem _root_.StableMappingClass.Moduli.IsPureDegree.degreePart_eq {k : ℕ}
    {x : ComplexCohomology X} (hx : IsPureDegree k x) (q : ℕ) :
    degreePart X q x = if q = k then x else 0 := by
  obtain ⟨a, rfl⟩ := hx
  by_cases h : q = k
  · subst h
    rw [if_pos rfl, degreePart, LinearMap.comp_apply]
    exact congrArg _ (DirectSum.component.lof_self ℂ q a)
  · rw [if_neg h, degreePart, LinearMap.comp_apply,
      show DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) q (ComplexCohomology.of k a) = 0
        from (DirectSum.component.of ℂ _ _ _).trans (dif_neg (Ne.symm h))]
    exact LinearMap.map_zero _

/-- A class is the sum of its parts. -/
theorem exists_sum_degreePart (x : ComplexCohomology X) :
    ∃ s : Finset ℕ, x = ∑ q ∈ s, degreePart X q x := by
  classical
  exact ⟨DFinsupp.support x, (DirectSum.sum_support_of x).symm⟩

/-- **A class is given by its parts.** -/
theorem ext_degreePart {x y : ComplexCohomology X}
    (h : ∀ q, degreePart X q x = degreePart X q y) : x = y := by
  refine DirectSum.ext_component ℂ fun q => ?_
  have h' := congrArg (DirectSum.component ℂ ℕ (singularCohomologyB ℂ X ℂ) q) (h q)
  simpa [degreePart] using h'

/-- Pullback commutes with the parts. -/
theorem degreePart_pullback (f : C(X, Y)) (q : ℕ) (x : ComplexCohomology Y) :
    degreePart X q (ComplexCohomology.pullback f x) =
      ComplexCohomology.pullback f (degreePart Y q x) := by
  obtain ⟨s, hs⟩ := exists_sum_degreePart x
  rw [hs]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [((isPureDegree_degreePart i x).pullback f).degreePart_eq,
    (isPureDegree_degreePart i x).degreePart_eq]
  split_ifs <;> simp

/-- **The parts of a product.** -/
theorem degreePart_mul (q : ℕ) (x y : ComplexCohomology X) :
    degreePart X q (x * y) =
      ∑ p ∈ antidiagonal q, degreePart X p.1 x * degreePart X p.2 y := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [add_mul, map_add, ha, hb, Finset.sum_add_distrib]
  | of i a =>
    induction y using DirectSum.induction_on with
    | zero => simp
    | add c d hc hd => simp only [mul_add, map_add, hc, hd, Finset.sum_add_distrib]
    | of l b =>
      have ha : IsPureDegree i (DirectSum.of (singularCohomologyB ℂ X ℂ) i a) := ⟨a, rfl⟩
      have hb : IsPureDegree l (DirectSum.of (singularCohomologyB ℂ X ℂ) l b) := ⟨b, rfl⟩
      rw [(ha.mul hb).degreePart_eq]
      simp only [ha.degreePart_eq, hb.degreePart_eq, ite_mul, zero_mul, mul_ite, mul_zero]
      split_ifs with h
      · rw [Finset.sum_eq_single (i, l)]
        · simp
        · rintro ⟨p₁, p₂⟩ hp hne
          split_ifs with h1 h2 <;> simp_all
        · intro hmem
          exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 h.symm) hmem
      · symm
        refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        split_ifs with h1 h2 <;> first | rfl | (exfalso; omega)

/-- The parts of a product with a homogeneous class on the right. -/
theorem degreePart_mul_of_isPureDegree {k : ℕ} {y : ComplexCohomology X} (hy : IsPureDegree k y)
    (q : ℕ) (x : ComplexCohomology X) :
    degreePart X q (x * y) = if k ≤ q then degreePart X (q - k) x * y else 0 := by
  rw [degreePart_mul]
  simp only [hy.degreePart_eq, mul_ite, mul_zero]
  split_ifs with h
  · rw [Finset.sum_eq_single (q - k, k)]
    · simp
    · rintro ⟨p₁, p₂⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      refine if_neg fun (hk : p₂ = k) => hne ?_
      subst hk
      simp only [Prod.mk.injEq, and_true]
      omega
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by omega)) hmem
  · refine Finset.sum_eq_zero fun p hp => if_neg ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    omega

end StableMappingClass.Recon
