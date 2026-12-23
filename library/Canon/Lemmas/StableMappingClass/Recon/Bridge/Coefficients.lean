/-
Rational classes that are independent stay independent over the complex numbers.
-/
import Canon.GroupCohomology.TrivialCup
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.StableMappingClass.FibreIntegral.Basic
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferCohomology
import Canon.Lemmas.StableMappingClass.Kappa.FibreNaturality
import Mathlib.Analysis.Complex.Basic

/-!
# Extension of the coefficients

The kappa classes of groups are rational and the classes of the moduli spaces complex.  A rational
linear functional on the complex numbers takes a primitive of a complex combination of rational
cocycles to a primitive of the rational combination with the values of the functional as
coefficients, so rational independence gives complex independence.

## Main results

* `StableMappingClass.Recon.linearIndependent_complexClasses`.
-/

open CategoryTheory groupCohomology

noncomputable section

namespace StableMappingClass.Recon

variable {G : Type} [Group G]

/-- A functional of a coboundary is a coboundary. -/
theorem d_comp_linear {n : ℕ} (r : ℂ →ₗ[ℚ] ℚ) (h : (Fin n → G) → ℂ) (x : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial ℚ G ℚ) n (fun y => r (h y)) x =
      r (inhomogeneousCochains.d (Rep.trivial ℂ G ℂ) n h x) := by
  rw [inhomogeneousCochains.d_hom_apply, inhomogeneousCochains.d_hom_apply, map_add, map_sum]
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
  rcases Nat.even_or_odd ((j : ℕ) + 1) with hj | hj <;>
    rw [hj.neg_one_pow, hj.neg_one_pow]
  · rw [one_smul, one_smul]
  · rw [neg_one_smul, neg_one_smul, map_neg]

/-- **Extension of the coefficients**: cocycles with rational values whose rational classes are
independent have independent complex classes. -/
theorem linearIndependent_complexClasses {ι : Type} [Fintype ι] {n : ℕ}
    (z : ι → cocycles (Rep.trivial ℚ G ℚ) n) (Z : ι → cocycles (Rep.trivial ℂ G ℂ) n)
    (hZ : ∀ i x, iCocycles (Rep.trivial ℂ G ℂ) n (Z i) x =
      ((iCocycles (Rep.trivial ℚ G ℚ) n (z i) x : ℚ) : ℂ))
    (h : LinearIndependent ℚ fun i => π (Rep.trivial ℚ G ℚ) n (z i)) :
    LinearIndependent ℂ fun i => π (Rep.trivial ℂ G ℂ) n (Z i) := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro a ha i
  refine (Module.forall_dual_apply_eq_zero_iff ℚ (a i)).1 fun r => h (fun i => r (a i)) ?_ i
  have hval : ∀ x, iCocycles (Rep.trivial ℚ G ℚ) n (∑ i, r (a i) • z i) x =
      r (iCocycles (Rep.trivial ℂ G ℂ) n (∑ i, a i • Z i) x) := fun x => by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hZ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show a i * ((iCocycles (Rep.trivial ℚ G ℚ) n (z i) x : ℚ) : ℂ) =
      (iCocycles (Rep.trivial ℚ G ℚ) n (z i) x : ℚ) • a i by rw [Rat.smul_def, mul_comm],
      map_smul, smul_eq_mul, mul_comm]
  have hd : π (Rep.trivial ℂ G ℂ) n (∑ i, a i • Z i) = 0 := by
    simpa only [map_sum, map_smul] using ha
  have hq : π (Rep.trivial ℚ G ℚ) n (∑ i, r (a i) • z i) = 0 := by
    cases n with
    | zero =>
      obtain ⟨u, hu⟩ := (TrivialCup.π_eq_zero_iff _).1 hd
      have e0 : (∑ i, r (a i) • z i) = 0 := by
        apply (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance
        funext x
        have hz : iCocycles (Rep.trivial ℂ G ℂ) 0 (∑ i, a i • Z i) x = 0 := by
          rw [← hu, iCocycles_toCocycles, HomologicalComplex.shape _ _ _ (by simp)]
          rfl
        rw [hval, hz, map_zero, map_zero]
        rfl
      rw [e0, map_zero]
    | succ n =>
      obtain ⟨u, hu⟩ := exists_eq_add_d (f := ∑ i, a i • Z i) (f' := 0) (hd.trans (map_zero _).symm)
      rw [map_zero, zero_add] at hu
      rw [← map_zero (π (Rep.trivial ℚ G ℚ) (n + 1)).hom]
      refine π_eq_of_sub_eq_d (fun y => r (u y)) (funext fun x => ?_)
      rw [map_zero, sub_zero, hval, d_comp_linear, congrFun hu x]
  simpa only [map_sum, map_smul] using hq

end StableMappingClass.Recon
