import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.FiniteType.Basic
import Canon.Lemmas.Cluster.FrozenRankTwo
import Canon.Skein.Cluster.FockGoncharov.EnsembleProjection

/-!
# Positive real points of the seed tori of a cluster ensemble

A seed without frozen vertices and a real point of its A-torus all of whose coordinates are positive
can be mutated at every vertex. The coordinates of the point follow the exchange relations with all
coefficients `1` of the transposed exchange matrix, and every skew-symmetrizable matrix occurs, with
all coordinates `1`.

## Main declarations

* `SharedLemmas.ClusterType.PositivePoint`: a seed with a positive real point of its A-torus.
* `SharedLemmas.ClusterType.PositivePoint.mutate`: the A-mutation of such a point.
* `SharedLemmas.ClusterType.exists_positivePoint`: every skew-symmetrizable matrix occurs.
-/

open Cluster Cluster.FiniteType ClusterEnsemble ClusterEnsemble.LatticeSeed

namespace SharedLemmas.ClusterType

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A seed of a cluster ensemble without frozen vertices, together with a real point of its A-torus
all of whose coordinates are positive. -/
structure PositivePoint (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The seed. -/
  seed : LatticeSeed ι (ι → ℤ)
  /-- No vertex is frozen. -/
  frozen : seed.frozen = ∅
  /-- The point of the A-torus. -/
  point : seed.quasidualLattice →+ Additive ℝˣ
  /-- The coordinates are positive. -/
  pos : ∀ i, 0 < ((point (seed.quasidualBasis i)).toMul : ℝ)

namespace PositivePoint

variable (p : PositivePoint ι) (k : ι)

/-- The coordinates of the point. -/
noncomputable def coord (i : ι) : ℝ :=
  (p.point (p.seed.quasidualBasis i)).toMul

/-- The coordinates are positive. -/
theorem coord_pos (i : ι) : 0 < p.coord i :=
  p.pos i

/-- The exchange matrix of Fomin and Zelevinsky: the transpose of that of Fock and Goncharov. -/
noncomputable def matrix : Matrix ι ι ℤ :=
  Matrix.of fun i j => ⌊p.seed.toSeed.ε j i⌋

/-- No vertex is frozen. -/
theorem notMem_frozen : k ∉ p.seed.frozen :=
  p.frozen ▸ Set.notMem_empty k

/-- The exchange numbers are integers. -/
theorem integralAll : IntegralAll p.seed := fun i j =>
  p.seed.integral i j fun h => p.notMem_frozen i h.1

/-- The two monomials of an exchange relation at the point. -/
theorem aPlus_add_aMinus :
    ((p.seed.toSeed.aPlus k (Seed.integral_row (p.notMem_frozen k))
        fun j => (p.point (p.seed.quasidualBasis j)).toMul : ℝˣ) : ℝ) +
      ((p.seed.toSeed.aMinus k (Seed.integral_row (p.notMem_frozen k))
        fun j => (p.point (p.seed.quasidualBasis j)).toMul : ℝˣ) : ℝ) =
      ∏ i, p.coord i ^ (p.matrix i k).toNat + ∏ i, p.coord i ^ (-p.matrix i k).toNat := by
  simp only [Seed.aPlus, Seed.aMinus, exchangeExponent_eq_floor _ k (p.notMem_frozen k),
    Units.coe_prod, Units.val_pow_eq_pow_val]
  rfl

/-- The sum of the two monomials is positive. -/
theorem exchange_pos :
    0 < ∏ i, p.coord i ^ (p.matrix i k).toNat + ∏ i, p.coord i ^ (-p.matrix i k).toNat :=
  add_pos (Finset.prod_pos fun i _ => pow_pos (p.coord_pos i) _)
    (Finset.prod_pos fun i _ => pow_pos (p.coord_pos i) _)

/-- The point after the A-mutation at a vertex. -/
noncomputable def mutatedPoint :
    (p.seed.mutate k (p.notMem_frozen k)).quasidualLattice →+ Additive ℝˣ :=
  p.seed.aMutation k (p.notMem_frozen k) p.point
    (isUnit_iff_ne_zero.2 (p.aPlus_add_aMinus k ▸ (p.exchange_pos k).ne'))

/-- The coordinates of the mutated point. -/
theorem mutatedPoint_basis (i : ι) :
    ((p.mutatedPoint k ((p.seed.mutate k (p.notMem_frozen k)).quasidualBasis i)).toMul : ℝ) =
      if i = k then (∏ i, p.coord i ^ (p.matrix i k).toNat +
        ∏ i, p.coord i ^ (-p.matrix i k).toNat) / p.coord k else p.coord i := by
  rw [mutatedPoint, aMutation, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis, toMul_ofMul]
  split_ifs
  · rw [Units.val_mul, IsUnit.unit_spec, p.aPlus_add_aMinus, Units.val_inv_eq_inv_val,
      div_eq_inv_mul]
    rfl
  · rfl

/-- The mutation of a seed together with a positive real point of its A-torus. -/
noncomputable def mutate : PositivePoint ι where
  seed := p.seed.mutate k (p.notMem_frozen k)
  frozen := p.frozen
  point := p.mutatedPoint k
  pos i := by
    rw [p.mutatedPoint_basis]
    split_ifs
    · exact div_pos (p.exchange_pos k) (p.coord_pos k)
    · exact p.coord_pos i

/-- The new coordinate. -/
theorem coord_mutate_self : (p.mutate k).coord k =
    (∏ i, p.coord i ^ (p.matrix i k).toNat + ∏ i, p.coord i ^ (-p.matrix i k).toNat) / p.coord k :=
  (p.mutatedPoint_basis k k).trans (if_pos rfl)

/-- The other coordinates do not change. -/
theorem coord_mutate_of_ne {i : ι} (h : i ≠ k) : (p.mutate k).coord i = p.coord i :=
  (p.mutatedPoint_basis k i).trans (if_neg h)

/-- The exchange matrix after a mutation. -/
theorem matrix_mutate : (p.mutate k).matrix = matrixMutation id p.matrix k := by
  ext i j
  change ⌊(p.seed.mutate k (p.notMem_frozen k)).toSeed.ε j i⌋ = _
  rw [floor_mutate_ε _ p.integralAll]
  by_cases h : i = k ∨ j = k
  · rw [if_pos h.symm, matrixMutation_of_eq id _ k i j h]
    rfl
  · rw [if_neg fun h' => h h'.symm]
    rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2]
    have h1 := max_zero_sub_max_neg_zero (p.matrix i k)
    have h2 := max_zero_sub_max_neg_zero (p.matrix k j)
    simp only [matrix, Matrix.of_apply, id] at h1 h2 ⊢
    linear_combination ⌊p.seed.toSeed.ε k i⌋ * h2 - ⌊p.seed.toSeed.ε j k⌋ * h1

end PositivePoint

/-- Every skew-symmetrizable matrix is the matrix of a seed with the point all of whose coordinates
are `1`. -/
theorem exists_positivePoint {d : ι → ℤ} {B : Matrix ι ι ℤ} (hB : Symmetrizes d B) :
    ∃ p : PositivePoint ι, p.matrix = B ∧ ∀ i, p.coord i = 1 := by
  have hg : ∀ i, Finset.univ.gcd d ∣ d i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have hpos : ∀ i, 0 < d i / Finset.univ.gcd d := fun i => Int.ediv_pos_of_pos_of_dvd (hB.1 i)
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) (hg i)
  let t : Seed ι :=
    { frozen := ∅
      ε := B.map (↑)
      ε_int := fun i j _ => ⟨B i j, rfl⟩
      d := fun i => d i / Finset.univ.gcd d
      d_pos := hpos
      gcd_d := fun ⟨i⟩ => Finset.gcd_div_eq_one (Finset.mem_univ i) (hB.1 i).ne'
      skew := fun i j => by
        have hi : ((d i / Finset.univ.gcd d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (hpos i).ne'
        have hj : ((d j / Finset.univ.gcd d : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (hpos j).ne'
        have h0 : Finset.univ.gcd d ≠ 0 := fun h => (hB.1 i).ne' (by simpa [h] using hg i)
        have h : (d i / Finset.univ.gcd d) * B i j = -((d j / Finset.univ.gcd d) * B j i) := by
          refine mul_left_cancel₀ h0 ?_
          rw [mul_neg, ← mul_assoc, ← mul_assoc, Int.mul_ediv_cancel' (hg i),
            Int.mul_ediv_cancel' (hg j)]
          exact hB.2 i j
        have h' : ((d i / Finset.univ.gcd d : ℤ) : ℚ) * B i j =
            -(((d j / Finset.univ.gcd d : ℤ) : ℚ) * B j i) := by exact_mod_cast h
        simp only [Matrix.map_apply]
        field_simp
        linear_combination h' }
  refine ⟨⟨t.transpose.toLatticeSeed, rfl, 0, fun i => by simp⟩, ?_, fun i => ?_⟩
  · ext i j
    change ⌊t.transpose.toLatticeSeed.toSeed.ε j i⌋ = _
    rw [toSeed_toLatticeSeed_ε]
    exact Int.floor_intCast _
  · simp [PositivePoint.coord]

end SharedLemmas.ClusterType
