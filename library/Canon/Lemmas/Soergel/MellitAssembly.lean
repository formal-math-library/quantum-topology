import Canon.Braid.Basic
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.MellitHomology
import Canon.Lemmas.TorusLinkHomology.Expansion
import Canon.Lemmas.TorusLinkHomology.DyckPathCalculus

/-!
# From the ranks of one braid word to Mellit's formula for torus knots

Mellit's theorem on the triply graded homology of the braid `(σ_{n-1} ⋯ σ_1) ^ m` is stated for
every word of the braid, for the homology taken with respect to all the variables but one, and
with a clause on the crossing numbers of the outer vertices of a Dyck path. This file derives
the full statement from its core: the ranks of the triply graded homology of ONE word of the
braid, with respect to all the variables, being the coefficients of `1 + a` times the sum over
the Dyck paths. The further clauses follow from results that are already in the library:

* words of the same braid have homotopy equivalent Rouquier complexes;
* on a Rouquier complex the triply graded homology is the sum of two copies of Mellit's
  homology, the second with the Hochschild degree raised by one and the internal degree lowered
  by two (`Soergel.BimoduleComplex.nonempty_linearEquiv_HHH_prod_mellitHHH`, with
  `Soergel.lact_eq_ract_rouquierHM`), so that the ranks of Mellit's homology are recovered by
  induction on the Hochschild degree;
* the crossing number of an outer vertex is also a number of horizontal steps
  (`RationalDyck.Path.kLine_eq_card_horizontal`).

## Main results

* `HogancampMellit.expansionCoeff_one_add_a_mul`: the coefficients of `(1 + a) x`.
* `Soergel.finite_and_finrank_mellitHHH`: on a complex on which the symmetric polynomials act in
  the same way on both sides, if the triply graded homology has the ranks of `(1 + a) y`, with
  `y` without negative powers of `A`, then Mellit's homology has the ranks of `y`.
* `Soergel.TorusAssembly.rotationPow`: Mellit's Theorem 3.1 from the ranks for one word.
-/

noncomputable section

namespace HogancampMellit

/-- Multiplying by `1 + a` adds to every coefficient the one with the exponents of `Q` and `A`
moved by `2` and `-1`. -/
theorem expansionCoeff_one_add_a_mul (x : FractionRing (MvPolynomial (Fin 3) ℚ)) (i j k : ℤ) :
    expansionCoeff ((1 + a) * x) i j k =
      expansionCoeff x i j k + expansionCoeff x (i + 2) (j - 1) k := by
  rw [add_mul, one_mul, expansionCoeff_add, expansionCoeff_a_mul]

/-- On `ℕ[q, t^{±1}, a, (1 - q)⁻¹]` the expansion has no negative power of `A`. -/
theorem expansionCoeff_eq_zero_of_neg {x : FractionRing (MvPolynomial (Fin 3) ℚ)}
    (hx : x ∈ coeffSemiring) (i : ℤ) {j : ℤ} (hj : j < 0) (k : ℤ) :
    expansionCoeff x i j k = 0 := by
  by_contra h
  exact absurd ((expansion_mem_coeffSubsemiring hx (toLex (i, toLex (j, k)))).2 h).2.1
    (not_le.mpr hj)

/-- Every integral power of `t` lies in `ℕ[q, t^{±1}, a, (1 - q)⁻¹]`. -/
theorem t_zpow_mem_coeffSemiring (z : ℤ) : t ^ z ∈ coeffSemiring := by
  cases z with
  | ofNat r =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem t_mem_coeffSemiring r
  | negSucc r =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem inv_t_mem_coeffSemiring (r + 1)

end HogancampMellit

namespace Soergel

open HogancampMellit

/-- Let `M` be a complex of graded bimodules over a field on which the symmetric polynomials act
in the same way on both sides. If its triply graded homology has finite dimension in every
tridegree, the dimensions being the coefficients of `(1 + a) y` for a rational function `y`
whose expansion has no negative power of `A`, then Mellit's triply graded homology of `M` has
finite dimension in every tridegree, and its dimensions are the coefficients of `y`. -/
theorem finite_and_finrank_mellitHHH {K : Type} [Field K] {n : ℕ}
    (M : BimoduleComplex K (n + 1))
    (h : ∀ f : MvPolynomial (Fin (n + 1)) K, f.IsSymmetric →
      BimoduleComplex.lact M f = BimoduleComplex.ract M f)
    (y : FractionRing (MvPolynomial (Fin 3) ℚ))
    (hy : ∀ i j k : ℤ, j < 0 → expansionCoeff y i j k = 0)
    (hM : ∀ i j k : ℤ, Module.Finite K (HHH M i j k) ∧
      (Module.finrank K (HHH M i j k) : ℚ) = expansionCoeff ((1 + a) * y) i j k)
    (i j k : ℤ) :
    Module.Finite K (mellitHHH M i j k) ∧
      (Module.finrank K (mellitHHH M i j k) : ℚ) = expansionCoeff y i j k := by
  have hfin : ∀ i j k : ℤ, Module.Finite K (mellitHHH M i j k) := by
    intro i j k
    obtain ⟨e⟩ := BimoduleComplex.nonempty_linearEquiv_HHH_prod_mellitHHH M h i j k
    have := (hM i j k).1
    have := Module.Finite.equiv e
    exact Module.Finite.of_surjective
      (LinearMap.fst K (mellitHHH M i j k) (mellitHHH M (i + 2) (j - 1) k))
      LinearMap.fst_surjective
  refine ⟨hfin i j k, ?_⟩
  suffices H : ∀ (N : ℕ) (i j : ℤ), j < N →
      (Module.finrank K (mellitHHH M i j k) : ℚ) = expansionCoeff y i j k by
    exact H (j.toNat + 1) i j (by omega)
  intro N
  induction N with
  | zero =>
    intro i j hj
    have hj' : j < 0 := by simpa using hj
    have := mellitHHH_subsingleton_of_neg M i hj' k
    rw [Module.finrank_zero_of_subsingleton, hy i j k hj', Nat.cast_zero]
  | succ N ih =>
    intro i j hj
    obtain ⟨e⟩ := BimoduleComplex.nonempty_linearEquiv_HHH_prod_mellitHHH M h i j k
    have := hfin i j k
    have := hfin (i + 2) (j - 1) k
    have h1 := (hM i j k).2
    rw [e.finrank_eq, Module.finrank_prod, expansionCoeff_one_add_a_mul, Nat.cast_add,
      ih (i + 2) (j - 1) (by push_cast at hj; omega)] at h1
    exact add_right_cancel h1

namespace TorusAssembly

/-- The sum over the Dyck paths in Mellit's formula, divided by `1 - q`, lies in the semiring
`ℕ[q, t^{±1}, a, (1 - q)⁻¹]`. -/
theorem dyckSum_mem_coeffSemiring (m n : ℕ) :
    (1 - q)⁻¹ * ∑ π ∈ RationalDyck.dyckPaths m n,
      q ^ RationalDyck.area m n π *
        t ^ ((RationalDyck.hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
        ∏ v ∈ RationalDyck.vStar m n π, (1 + a * t ^ (-(RationalDyck.kLine m n π v : ℤ))) ∈
      coeffSemiring :=
  mul_mem inv_one_sub_q_mem_coeffSemiring <| sum_mem fun _ _ =>
    mul_mem (mul_mem (pow_mem q_mem_coeffSemiring _) (t_zpow_mem_coeffSemiring _)) <|
      prod_mem fun _ _ => add_mem (one_mem _)
        (mul_mem a_mem_coeffSemiring (t_zpow_mem_coeffSemiring _))

/-- **Mellit, Theorem 3.1, from one word.** Let `m` and `n` be coprime positive integers.
Suppose that for one braid word `w₀` of the braid `(σ_{n-1} ⋯ σ_1) ^ m` on `n` strands the
triply graded homology of the Rouquier complex over `ℚ`, with respect to all the variables, has
finite dimension in every tridegree, the dimensions being the coefficients of the expansion of a
rational function `x`, and that `x` is `1 + a` times the series of Mellit's formula. Then the
full statement holds for every word `w` of that braid. -/
theorem rotationPow (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : Nat.Coprime m n)
    (x : FractionRing (MvPolynomial (Fin 3) ℚ))
    (hx : x = (1 + a) * ((1 - q)⁻¹ * ∑ π ∈ RationalDyck.dyckPaths m n,
      q ^ RationalDyck.area m n π *
        t ^ ((RationalDyck.hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
        ∏ v ∈ RationalDyck.vStar m n π, (1 + a * t ^ (-(RationalDyck.kLine m n π v : ℤ)))))
    (w₀ : List (Fin (n - 1) × Bool))
    (hw₀ : Braid.BraidGroup.mk n (FreeGroup.mk w₀) =
      ((List.finRange (n - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (h₀ : ∀ i j k : ℤ, Module.Finite ℚ (HHH (rouquierHM ℚ n w₀) i j k) ∧
      (Module.finrank ℚ (HHH (rouquierHM ℚ n w₀) i j k) : ℚ) = expansionCoeff x i j k)
    (w : List (Fin (n - 1) × Bool))
    (hw : Braid.BraidGroup.mk n (FreeGroup.mk w) =
      ((List.finRange (n - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (i j k : ℤ) :
    (Module.Finite ℚ (mellitHHH (rouquierHM ℚ n w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ n w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                (MvPolynomial.X 0))⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths m n,
              algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 0) ^ RationalDyck.area m n π *
                algebraMap (MvPolynomial (Fin 3) ℚ) (FractionRing (MvPolynomial (Fin 3) ℚ))
                  (MvPolynomial.X 1) ^
                    ((RationalDyck.hPlus m n π : ℤ) - (((m - 1) * (n - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar m n π,
                  (1 + algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 2) *
                      algebraMap (MvPolynomial (Fin 3) ℚ)
                        (FractionRing (MvPolynomial (Fin 3) ℚ)) (MvPolynomial.X 1) ^
                          (-(RationalDyck.kLine m n π v : ℤ))))
          i j k) ∧
      ∀ π ∈ RationalDyck.dyckPaths m n, ∀ v ∈ RationalDyck.vStar m n π,
        RationalDyck.kLine m n π v =
          ((Finset.range π.length).filter fun s =>
            π[s]? = some (1, 0) ∧
              (m : ℤ) * ((π.take (s + 1)).sum.2 : ℤ) - (n : ℤ) * ((π.take (s + 1)).sum.1 : ℤ) <
                  (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) ∧
                (m : ℤ) * (v.2 : ℤ) - (n : ℤ) * (v.1 : ℤ) <
                  (m : ℤ) * ((π.take s).sum.2 : ℤ) - (n : ℤ) * ((π.take s).sum.1 : ℤ)).card := by
  refine ⟨?_, fun π hπ v hv =>
    RationalDyck.Path.kLine_eq_card_horizontal hm hmn hπ (Finset.mem_filter.1 hv).1⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine finite_and_finrank_mellitHHH (rouquierHM ℚ (n + 1) w)
    (fun _ => lact_eq_ract_rouquierHM ℚ (n + 1) w) _
    (fun i j k hj => expansionCoeff_eq_zero_of_neg (dyckSum_mem_coeffSemiring m (n + 1)) i hj k)
    (fun i j k => ?_) i j k
  obtain ⟨e⟩ := (homotopyEquivalent_rouquierHM_of_mk_eq ℚ (n + 1) w w₀
    (hw.trans hw₀.symm)).nonempty_linearEquiv_HHH i j k
  have := (h₀ i j k).1
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, (h₀ i j k).2, hx]

end TorusAssembly

end Soergel
