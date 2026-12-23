import Canon.Lemmas.Cluster.SemifieldSeed.RankTwo
import Canon.Skein.Cluster.FockGoncharov.Seed

/-!
# The monomial of the negative entries in an exchange relation

The columns of the exchange matrix `B` of a seed with coefficients in a semifield carry its
exchange relations; in a seed of a cluster ensemble the rows of the matrix `ε` do. The transpose
of `B` is the matrix of a seed of a cluster ensemble, and the two monomials of the negative entries
are the same.

## Main results

* `SharedLemmasB.exists_seed_transpose`: the seed of a cluster ensemble with the matrix `Bᵀ`.
* `SharedLemmasB.negMonomial_eq_aMinus`: the monomials of the negative entries agree.
-/

namespace SharedLemmasB

open Cluster ClusterAlgebra

variable {ι : Type*} [Fintype ι]

/-- The transpose of a skew-symmetrizable matrix is the matrix of a seed of a cluster ensemble
without frozen vertices. -/
theorem exists_seed_transpose {B : Matrix ι ι ℤ} (hB : B.IsSkewSymmetrizable) :
    ∃ s : ClusterEnsemble.Seed ι, s.frozen = ∅ ∧ ∀ i j, s.ε i j = B j i := by
  classical
  obtain ⟨d, hd, hB⟩ := hB
  obtain ⟨g, hg, hg1⟩ : ∃ g : ι → ℤ, (∀ i, d i = Finset.univ.gcd d * g i) ∧
      (Nonempty ι → Finset.univ.gcd g = 1) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨d, fun i => isEmptyElim i, fun h => (not_isEmpty_iff.2 h hι).elim⟩
    · obtain ⟨g, hg, hg1⟩ := Finset.univ.extract_gcd d Finset.univ_nonempty
      exact ⟨g, fun i => hg i (Finset.mem_univ i), fun _ => hg1⟩
  have hg0 (i : ι) : 0 < g i :=
    pos_of_mul_pos_right (hg i ▸ hd i) (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
  let s : ClusterEnsemble.Seed ι :=
    { frozen := ∅
      ε := B.map (↑)
      ε_int := fun i j _ => ⟨B i j, rfl⟩
      d := g
      d_pos := hg0
      gcd_d := hg1
      skew := fun i j => by
        have hi : (g i : ℚ) ≠ 0 := by exact_mod_cast (hg0 i).ne'
        have hj : (g j : ℚ) ≠ 0 := by exact_mod_cast (hg0 j).ne'
        have hD : Finset.univ.gcd d ≠ 0 := left_ne_zero_of_mul (hg i ▸ (hd i).ne')
        have h : (g i * B i j : ℚ) = -(g j * B j i) := by
          exact_mod_cast mul_left_cancel₀ hD (by linarith [hg i ▸ hg j ▸ hB i j])
        rw [Matrix.map_apply, Matrix.map_apply, ← neg_div, div_eq_div_iff hj hi]
        linarith }
  exact ⟨s.transpose, rfl, fun i j => rfl⟩

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F]

/-- The monomial of the negative entries of a column of the exchange matrix is the monomial `A⁻`
of the row of a seed of a cluster ensemble with the same entries. -/
theorem negMonomial_eq_aMinus (S : SemifieldSeed P F ι) (s : ClusterEnsemble.Seed ι) (k : ι)
    (h : ∀ i, s.ε k i = S.B i k) :
    S.negMonomial k = s.aMinus k (fun i => ⟨S.B i k, h i⟩) S.x := by
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : s.exchangeExponent k (fun i => ⟨S.B i k, h i⟩) i = S.B i k := by
    exact_mod_cast (s.exchangeExponent_cast k (fun i => ⟨S.B i k, h i⟩) i).trans (h i)
  rw [e, ← zpow_natCast, Int.toNat_eq_max]

end SharedLemmasB
