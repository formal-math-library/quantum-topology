import Mathlib.Algebra.Polynomial.Lifts
import Canon.Lemmas.Soergel.Singular.TwoRoots

/-!
# Polynomials with coefficients symmetric in two adjoined roots

Polynomials obtained from a polynomial over the ground ring by multiplying with, or dividing by,
both `T - z` and `T - z'` for the two adjoined roots have coefficients symmetric in `z` and `z'`.

## Main results

* `Soergel.RootCoefficient.divByMonic_mul`: dividing by a product is dividing twice.
* `Soergel.RootCoefficient.twice_divByMonic_mem_symmetricLifts`: dividing twice gives symmetric
  coefficients.
-/

open Polynomial

noncomputable section

namespace Soergel.RootCoefficient

variable {R : Type*} [CommRing R] {P : R[X]}

/-- Dividing by a product of two monic polynomials is dividing by one and then by the other. -/
theorem divByMonic_mul {p f g : R[X]} (hf : f.Monic) (hg : g.Monic) :
    p /ₘ (f * g) = p /ₘ f /ₘ g := by
  nontriviality R
  refine (div_modByMonic_unique _ (f * ((p /ₘ f) %ₘ g) + p %ₘ f) (hf.mul hg) ⟨?_, ?_⟩).1
  · conv_rhs => rw [← modByMonic_add_div p f, ← modByMonic_add_div (p /ₘ f) g]
    ring
  · have hfg : (f * g).degree = f.degree + g.degree := hg.degree_mul
    rw [hfg]
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [hf.degree_mul_comm, hf.degree_mul, add_comm f.degree]
      exact WithBot.add_lt_add_right (degree_ne_bot.mpr hf.ne_zero)
        (degree_modByMonic_lt _ hg)
    · refine (degree_modByMonic_lt _ hf).trans_le ?_
      calc f.degree = f.degree + 0 := (add_zero _).symm
        _ ≤ f.degree + g.degree := by
          gcongr
          exact zero_le_degree_iff.mpr hg.ne_zero

/-- The coefficients of `F` are symmetric in the two roots. -/
abbrev symmetricLifts (P : R[X]) : Subsemiring (AdjoinRoot (quotientPoly P))[X] :=
  lifts (symmetricPart P).val.toRingHom

/-- Constants from the ground ring are symmetric. -/
theorem map_algebraMap_mem_symmetricLifts (F : R[X]) :
    F.map (algebraMap R (AdjoinRoot (quotientPoly P))) ∈ symmetricLifts P := by
  rw [symmetricLifts, lifts_iff_coeff_lifts]
  intro n
  rw [coeff_map]
  exact ⟨algebraMap R _ (F.coeff n), rfl⟩

/-- The product of `T - z'` and `T - z` has symmetric coefficients. -/
theorem mul_X_sub_C_mem_symmetricLifts :
    (X - C (rootTwo P)) * (X - C (rootOne P)) ∈ symmetricLifts P := by
  refine (lifts_iff_coeff_lifts _).mpr fun n => ?_
  have he : (X - C (rootTwo P)) * (X - C (rootOne P)) =
      X ^ 2 - C (rootOne P + rootTwo P) * X + C (rootOne P * rootTwo P) := by
    rw [C_add, C_mul]
    ring
  have hs : rootOne P + rootTwo P ∈ symmetricPart P := Algebra.subset_adjoin (Or.inl rfl)
  have hp : rootOne P * rootTwo P ∈ symmetricPart P := Algebra.subset_adjoin (Or.inr rfl)
  suffices h : ((X - C (rootTwo P)) * (X - C (rootOne P))).coeff n ∈ symmetricPart P from
    ⟨⟨_, h⟩, rfl⟩
  rw [he, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
  refine add_mem (sub_mem ?_ (mul_mem hs ?_)) ?_
  all_goals split_ifs
  all_goals first | exact one_mem _ | exact zero_mem _ | exact hp

/-- Dividing twice gives symmetric coefficients. -/
theorem twice_divByMonic_mem_symmetricLifts (F : R[X]) :
    (F.map (algebraMap R (AdjoinRoot P)) /ₘ (X - C (AdjoinRoot.root P))).map
      (algebraMap (AdjoinRoot P) (AdjoinRoot (quotientPoly P))) /ₘ (X - C (rootOne P)) ∈
      symmetricLifts P := by
  have hmul : (F.map (algebraMap R (AdjoinRoot (quotientPoly P)))) /ₘ
      ((X - C (rootTwo P)) * (X - C (rootOne P))) ∈ symmetricLifts P := by
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic
      (mul_X_sub_C_mem_symmetricLifts (P := P)) ((monic_X_sub_C _).mul (monic_X_sub_C _))
    obtain ⟨p, hp⟩ := (mem_lifts _).mp (map_algebraMap_mem_symmetricLifts (P := P) F)
    rw [← hq, ← hp, ← map_divByMonic _ hqm]
    exact (mem_lifts _).mpr ⟨_, rfl⟩
  rw [map_divByMonic _ (monic_X_sub_C _), Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq, Polynomial.map_sub, map_X, map_C,
    ← divByMonic_mul (monic_X_sub_C _) (monic_X_sub_C _)]
  exact hmul

/-- Multiplying twice gives symmetric coefficients. -/
theorem twice_mul_mem_symmetricLifts (F : R[X]) :
    (X - C (rootOne P)) * ((X - C (AdjoinRoot.root P)) *
      F.map (algebraMap R (AdjoinRoot P))).map
        (algebraMap (AdjoinRoot P) (AdjoinRoot (quotientPoly P))) ∈ symmetricLifts P := by
  rw [Polynomial.map_mul, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_sub,
    map_X, map_C, ← mul_assoc, mul_comm (X - C (rootOne P))]
  exact mul_mem (mul_X_sub_C_mem_symmetricLifts (P := P)) (map_algebraMap_mem_symmetricLifts F)

/-- The coefficients of a polynomial with symmetric coefficients are symmetric. -/
theorem coeff_mem_symmetricPart {G : (AdjoinRoot (quotientPoly P))[X]}
    (h : G ∈ symmetricLifts P) (n : ℕ) : G.coeff n ∈ symmetricPart P := by
  obtain ⟨x, hx⟩ := (lifts_iff_coeff_lifts _).mp h n
  exact hx ▸ x.2

end Soergel.RootCoefficient
