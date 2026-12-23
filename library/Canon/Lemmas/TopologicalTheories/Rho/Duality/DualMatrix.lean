/-
The matrix of a family of dual cochains.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.CupMatrix
import Canon.Lemmas.TopologicalTheories.Rho.Duality.DualCochains

/-!
# The matrix of dual cochains

The values of the dual cochains of tuples on the straight simplices of tuples form a local matrix
`χ` with `d χ = χ dᵀ` and `t χ ≃ χ`.  In degree zero the cup product with it has column sums `1`.

## Main definitions

* `FarTopology.Rho.Duality.valueOn`, `FarTopology.Rho.Duality.readBlock`,
  `FarTopology.Rho.Duality.dualMatrix`.

## Main results

* `FarTopology.Rho.Duality.coboundary_mul_dualMatrix`,
  `FarTopology.Rho.Duality.exists_roundTrip_mul_dualMatrix`: chain map, seen through the round
  trip.
* `FarTopology.Rho.Duality.sum_cupBlock_mul_readBlock_left`,
  `FarTopology.Rho.Duality.sum_cupBlock_mul_readBlock_right`: the column sums in degree zero.
-/

open Matrix Finsupp SingularSubdivision CategoryTheory Simplicial Opposite AlgebraicTopology
open TopologicalFour.LTwo TopologicalFour.Twisted

noncomputable section

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X] {ε : ℝ} {N : Nerve X ε}

/-- The value of a rational cochain on a chain of continuous simplices. -/
def valueOn {n : ℕ} (u : singularCochain X ℚ n) : SChain X n →ₗ[ℤ] ℚ :=
  linearCombination ℤ fun τ => u (SingularSimplex.ofMap τ)

/-- The value on a boundary is the value of the coboundary. -/
theorem valueOn_sbdry {n : ℕ} (u : singularCochain X ℚ n) (c : SChain X (n + 1)) :
    valueOn u (sbdry X n c) = valueOn (singularCoboundary ℚ X ℚ n u) c := by
  suffices h : valueOn u ∘ₗ sbdry X n = valueOn (singularCoboundary ℚ X ℚ n u) from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun τ => ?_
  rw [LinearMap.comp_apply, sbdry_single, map_sum, valueOn, valueOn, linearCombination_single,
    one_smul, singularCoboundary_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, linearCombination_single, one_smul]
  rfl

/-- The value of a cochain on the chains of continuous simplices and on singular chains agree. -/
theorem valueOn_chainEquiv {n : ℕ} (u : singularCochain X ℚ n) (z : singularChain X n) :
    valueOn u (chainEquiv (TopCat.of X) n z) = linearCombination ℤ u z := by
  suffices h : valueOn u ∘ₗ (chainEquiv (TopCat.of X) n).toLinearMap = linearCombination ℤ u from
    LinearMap.congr_fun h z
  refine Finsupp.lhom_ext' fun σ => LinearMap.ext_ring ?_
  show valueOn u (chainEquiv (TopCat.of X) n (single σ 1)) = linearCombination ℤ u (single σ 1)
  rw [chainEquiv_single, valueOn, linearCombination_single, linearCombination_single]
  exact congrArg (fun s => (1 : ℤ) • u s) (SingularSimplex.ofMap_toMap σ)

section Block

variable {I J : Type} {n : ℕ}

/-- The values of a family of cochains on the chains of an operator. -/
def readBlock (u : J → singularCochain X ℚ n) (D : (I →₀ ℤ) →ₗ[ℤ] SChain X n) : Matrix I J ℚ :=
  Matrix.of fun v w => valueOn (u w) (D (single v 1))

/-- The block of a zero family. -/
theorem readBlock_zero {u : J → singularCochain X ℚ n} (hu : ∀ w, u w = 0)
    (D : (I →₀ ℤ) →ₗ[ℤ] SChain X n) : readBlock u D = 0 := by
  ext v w
  simp [readBlock, hu, valueOn, linearCombination_apply, Finsupp.sum]

/-- The block is additive in the operator. -/
theorem readBlock_add (u : J → singularCochain X ℚ n) (D E : (I →₀ ℤ) →ₗ[ℤ] SChain X n) :
    readBlock u (D + E) = readBlock u D + readBlock u E := by
  ext v w
  simp [readBlock]

/-- An operator before the reading. -/
theorem opBlock_mul_readBlock {K : Type} [Fintype I] (u : J → singularCochain X ℚ n)
    (D : (I →₀ ℤ) →ₗ[ℤ] SChain X n) (E : (K →₀ ℤ) →ₗ[ℤ] (I →₀ ℤ)) :
    opBlock E * readBlock u D = readBlock u (D ∘ₗ E) := by
  classical
  ext v w
  simp only [readBlock, Matrix.of_apply, Matrix.mul_apply, opBlock, LinearMap.comp_apply]
  conv_rhs => rw [← Finsupp.univ_sum_single (E (single v 1))]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← smul_single_one i (E (single v 1) i), map_smul, map_smul, zsmul_eq_mul]

/-- An operator on the family. -/
theorem readBlock_mul_opBlock_transpose {K : Type} [Fintype J] (u : J → singularCochain X ℚ n)
    (D : (I →₀ ℤ) →ₗ[ℤ] SChain X n) (E : (K →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) :
    readBlock u D * (opBlock E)ᵀ =
      readBlock (fun w => linearCombination ℤ u (E (single w 1))) D := by
  classical
  ext v w
  simp only [readBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, opBlock]
  rw [valueOn, linearCombination_apply, linearCombination_apply ℤ (E (single w 1))]
  simp only [valueOn, linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    zsmul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => ?_
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_).symm.trans
    (Finset.sum_congr rfl fun j _ => by
      simp only [Pi.mul_apply, Pi.intCast_apply]
      ring)
  simp [Finsupp.notMem_support_iff.1 hj]

/-- A boundary in the operator is a coboundary in the family. -/
theorem readBlock_sbdry (u : J → singularCochain X ℚ n)
    (D : (I →₀ ℤ) →ₗ[ℤ] SChain X (n + 1)) :
    readBlock u (sbdry X n ∘ₗ D) = readBlock (fun w => singularCoboundary ℚ X ℚ n (u w)) D := by
  ext v w
  simp [readBlock, valueOn_sbdry]

/-- A nonzero entry needs a point of the chain near the support of the cochain. -/
theorem exists_dist_lt_of_readBlock {u : J → singularCochain X ℚ n}
    {D : (I →₀ ℤ) →ₗ[ℤ] SChain X n} {v : I} {w : J} {y : X} {η : ℝ}
    (hu : IsVanishingOn (u w) (Metric.ball y η)ᶜ) (h : readBlock u D v w ≠ 0) :
    ∃ τ ∈ (D (single v 1)).support, ∃ t, dist (τ t) y < η := by
  by_contra hne
  push Not at hne
  refine h ?_
  rw [readBlock, Matrix.of_apply, valueOn, linearCombination_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun τ hτ => ?_
  rw [hu _ fun t => ?_, smul_zero]
  rw [SingularSimplex.toMap_ofMap, Set.mem_compl_iff, Metric.mem_ball, not_lt]
  exact hne τ hτ t

end Block

variable {d : ℕ}

/-- The blocks of the dual cochains. -/
def dualFam (N : Nerve X ε) (u : ∀ l k, N.Tuple l → singularCochain X ℚ k) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => readBlock (u l k) (N.ofTuples k)

/-- The matrix of the dual cochains. -/
def dualMatrix (N : Nerve X ε) (m : ℕ) (u : ∀ l k, N.Tuple l → singularCochain X ℚ k) :
    Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m (dualFam N u)

variable {z : singularChain X (d + 1)} {η : ℝ} {u : ∀ l k, N.Tuple l → singularCochain X ℚ k}
  (hu : IsDualFamily N z η (d + 1) u)
  (htop : ∀ w : N.Tuple (d + 1 + 1),
    linearCombination ℤ (u (d + 1) 0) (N.tupleBdry (d + 1) (single w 1)) = 0)

include hu in
/-- The dual matrix lives in complementary degrees. -/
theorem isSupported_dualMatrix (i j : Idx N (d + 1)) (h : dualMatrix N (d + 1) u i j ≠ 0) :
    (i.1 : ℕ) + j.1 = d + 1 := by
  by_contra hne
  exact h (congrFun (congrFun (readBlock_zero (I := N.Tuple (i.1 : ℕ))
    (fun w => hu.degree (j.1 : ℕ) (i.1 : ℕ) w (by omega)) (N.ofTuples (i.1 : ℕ))) i.2) j.2)

include hu in
/-- The dual matrix is local. -/
theorem isLocal_dualMatrix :
    IsLocal (idxPos N (d + 1)) (idxPos N (d + 1)) (η + ε) (dualMatrix N (d + 1) u) :=
  isLocal_assemble fun k l v w h => by
    by_cases hkl : l + k = d + 1
    · obtain ⟨τ, hτ, t, ht⟩ := exists_dist_lt_of_readBlock (hu.support l (by omega) k w) h
      obtain ⟨rfl, -⟩ := N.eq_of_mem_ofTuples hτ
      calc dist (N.tuplePos v) (N.tuplePos w)
          ≤ dist (N.realise v.1 t) (N.tuplePos v) + dist (N.realise v.1 t) (N.tuplePos w) :=
            dist_triangle_left _ _ _
        _ ≤ η + ε := by
          have h0 : dist (N.realise v.1 t) (N.tuplePos v) < ε := N.dist_realise v.2 t 0
          linarith
    · exact absurd (congrFun (congrFun (readBlock_zero (fun w => hu.degree l k w hkl)
        (N.ofTuples k)) v) w) h

include hu htop in
/-- **The dual matrix is a chain map.** -/
theorem coboundary_mul_dualMatrix :
    coboundary N (d + 1) * dualMatrix N (d + 1) u =
      dualMatrix N (d + 1) u * (coboundary N (d + 1))ᵀ := by
  rw [coboundary, dualMatrix, upFam_mul, mul_upFam_transpose]
  refine assemble_congr fun k l _ hl => ?_
  rcases k with _ | q
  · rcases l with _ | j
    · rfl
    simp only [dualFam, readBlock_mul_opBlock_transpose]
    refine (readBlock_zero (fun w => ?_) _).symm
    by_cases hj : j = d + 1
    · subst hj
      exact htop w
    · rw [linearCombination_apply, Finsupp.sum]
      exact Finset.sum_eq_zero fun v _ => by rw [hu.degree j 0 v (by omega), smul_zero]
  simp only [dualFam, opBlock_mul_readBlock]
  rw [show N.ofTuples q ∘ₗ N.tupleBdry q = sbdry X q ∘ₗ N.ofTuples (q + 1) from
    LinearMap.ext fun c => (N.sbdry_ofTuples c).symm, readBlock_sbdry]
  rcases l with _ | j
  · refine readBlock_zero (fun w => ?_) _
    by_cases hq : q = d + 1
    · subst hq
      exact hu.cocycle w
    · rw [hu.degree 0 q w (by omega), map_zero]
  simp only [readBlock_mul_opBlock_transpose]
  by_cases hj : j < d + 1
  · exact congrArg (readBlock · _) (funext fun w => hu.coboundary j hj q w)
  · rw [readBlock_zero (fun w => by rw [hu.degree (j + 1) q w (by omega), map_zero]),
      readBlock_zero fun w => ?_]
    rw [linearCombination_apply, Finsupp.sum]
    exact Finset.sum_eq_zero fun v _ => by rw [hu.degree j (q + 1) v (by omega), smul_zero]

/-- The blocks of the homotopy of the dual matrix. -/
def dualHomotopyFam (N : Nerve X ε) (u : ∀ l k, N.Tuple l → singularCochain X ℚ k) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
  fun k l => readBlock (u l (k + 1)) (N.retractionHomotopy k ∘ₗ N.ofTuples k)

include hu in
/-- **The dual matrix is seen through the round trip.** -/
theorem exists_roundTrip_mul_dualMatrix (hε : 0 < ε) :
    ∃ H, IsLocal (idxPos N (d + 1)) (idxPos N (d + 1)) (η + 2 * ε) H ∧
      roundTrip N (d + 1) * dualMatrix N (d + 1) u - dualMatrix N (d + 1) u =
        coboundary N (d + 1) * H + H * (coboundary N (d + 1))ᵀ := by
  refine ⟨assemble N (d + 1) (dualHomotopyFam N u), isLocal_assemble fun k l v w h => ?_, ?_⟩
  · by_cases hkl : l + (k + 1) = d + 1
    · obtain ⟨τ, hτ, t, ht⟩ := exists_dist_lt_of_readBlock (hu.support l (by omega) (k + 1) w) h
      rw [LinearMap.comp_apply, N.ofTuples_single] at hτ
      obtain ⟨y, hy, hyt⟩ := N.dist_lt_of_mem_retractionHomotopy hε
        (V := Metric.ball (N.tuplePos v) ε)
        (smallSupp_single (𝒰 := {Metric.ball (N.tuplePos v) ε}) (σ := N.realise v.1) ⟨_, rfl, by
          rintro _ ⟨s, rfl⟩
          exact Metric.mem_ball.2 (N.dist_realise v.2 s 0)⟩ 1) hτ t
      linarith [dist_triangle4 (N.tuplePos v) y (τ t) (N.tuplePos w), Metric.mem_ball'.1 hy,
        dist_comm y (τ t)]
    · exact absurd (congrFun (congrFun (readBlock_zero (fun w => hu.degree l (k + 1) w hkl) _) v) w)
        h
  rw [roundTrip, dualMatrix, coboundary, diagFam_mul, assemble_sub, upFam_mul, mul_upFam_transpose,
    assemble_add]
  refine assemble_congr fun k l hk hl => ?_
  clear hk hl
  simp only [Pi.add_apply, Pi.sub_apply, dualFam, opBlock_mul_readBlock]
  have hof : ∀ q, (N.ofTuples q ∘ₗ N.tupleBdry q) = sbdry X q ∘ₗ N.ofTuples (q + 1) := fun q =>
    LinearMap.ext fun c => (N.sbdry_ofTuples c).symm
  have hR : readBlock (u l k) (sbdry X k ∘ₗ N.retractionHomotopy k ∘ₗ N.ofTuples k) =
      match l with
      | 0 => 0
      | j + 1 => dualHomotopyFam N u k j * (opBlock (N.tupleBdry j))ᵀ := by
    rw [readBlock_sbdry]
    rcases l with _ | j
    · refine readBlock_zero (fun w => ?_) _
      by_cases hq : k = d + 1
      · subst hq
        exact hu.cocycle w
      · rw [hu.degree 0 k w (by omega), map_zero]
    simp only [dualHomotopyFam, readBlock_mul_opBlock_transpose]
    by_cases hj : j < d + 1
    · exact congrArg (readBlock · _) (funext fun w => hu.coboundary j hj k w)
    · rw [readBlock_zero (fun w => by rw [hu.degree (j + 1) k w (by omega), map_zero]),
        readBlock_zero fun w => ?_]
      rw [linearCombination_apply, Finsupp.sum]
      exact Finset.sum_eq_zero fun v _ => by rw [hu.degree j (k + 1) v (by omega), smul_zero]
  rcases k with _ | q
  · rw [show N.ofTuples 0 ∘ₗ N.toTuples 0 ∘ₗ N.ofTuples 0 =
        N.ofTuples 0 + sbdry X 0 ∘ₗ N.retractionHomotopy 0 ∘ₗ N.ofTuples 0 from
      LinearMap.ext fun c => by simp [N.ofTuples_toTuples_zero],
      readBlock_add, add_sub_cancel_left, hR, zero_add]
    cases l <;> rfl
  · rw [show N.ofTuples (q + 1) ∘ₗ N.toTuples (q + 1) ∘ₗ N.ofTuples (q + 1) =
        N.ofTuples (q + 1) + (sbdry X (q + 1) ∘ₗ N.retractionHomotopy (q + 1) ∘ₗ
          N.ofTuples (q + 1) + N.retractionHomotopy q ∘ₗ N.ofTuples q ∘ₗ N.tupleBdry q) from
      LinearMap.ext fun c => by simp [N.ofTuples_toTuples, N.sbdry_ofTuples],
      readBlock_add, add_sub_cancel_left, readBlock_add, hR]
    refine (add_comm _ _).trans (congrArg (· + _) ?_)
    simp only [dualHomotopyFam]
    rw [opBlock_mul_readBlock]
    rfl

omit hu in
/-- The sum over the vertices of the coefficients of the nearest vertices of a small vertex. -/
theorem sum_toTuples_vertex {σ : C(Splx 0, X)} (hσ : IsSmall N.cover σ) :
    ∑ v : N.Tuple 0, (N.toTuples 0 (single σ 1) v : ℚ) = 1 := by
  classical
  set v₀ : N.Tuple 0 := ⟨N.near ∘ σ ∘ vertices 0, N.isSimplex_near hσ⟩
  have h : N.toTuples 0 (single σ 1) = Finsupp.single v₀ 1 := by
    refine N.inclusion_injective 0 ?_
    rw [N.inclusion_toTuples, N.inclusion_single, Nerve.toNerve, LinearMap.comp_apply,
      toSmall_of_isSmall hσ, N.nearChain_single]
  rw [h, Finset.sum_eq_single v₀ (fun v _ hv => by simp [hv]) (by simp)]
  simp

include hu

/-- The value of the dual cochain of a vertex on the round trip of the small cycle. -/
theorem sum_smallCycle_readBlock (hz : singularChainBoundary X (d + 1) z = 0) (w : N.Tuple 0) :
    ((smallCycle N z).sum fun σ a => (a : ℚ) * ∑ v : N.Tuple (d + 1),
      (N.toTuples (d + 1) (single (SingularSimplex.toMap σ) 1) v : ℚ) *
        readBlock (u 0 (d + 1)) (N.ofTuples (d + 1)) v w) = -1 := by
  classical
  set c := chainEquiv (TopCat.of X) (d + 1) z with hc
  have hcyc : sbdry X d c = 0 := by
    refine (chainEquiv_intBoundary (TopCat.of X) d z).symm.trans ?_
    rw [← singularChainBoundary_succ_eq_intBoundary, hz, map_zero]
  have hθ : ∀ e, valueOn (u 0 (d + 1) w) (sbdry X (d + 1) e) = 0 := fun e => by
    rw [valueOn_sbdry, hu.cocycle w]
    simp [valueOn, linearCombination_apply, Finsupp.sum]
  have hinner : ∀ e, (∑ v : N.Tuple (d + 1), (N.toTuples (d + 1) e v : ℚ) *
      readBlock (u 0 (d + 1)) (N.ofTuples (d + 1)) v w) =
      valueOn (u 0 (d + 1) w) (N.ofTuples (d + 1) (N.toTuples (d + 1) e)) := fun e => by
    conv_rhs => rw [← Finsupp.univ_sum_single (N.toTuples (d + 1) e)]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← smul_single_one v (N.toTuples (d + 1) e v), map_smul, map_smul, zsmul_eq_mul]
    rfl
  have hsum : ∀ b : singularChain X (d + 1), (b.sum fun σ a => (a : ℚ) *
      valueOn (u 0 (d + 1) w) (N.ofTuples (d + 1) (N.toTuples (d + 1)
        (single (SingularSimplex.toMap σ) 1)))) =
      valueOn (u 0 (d + 1) w) (N.ofTuples (d + 1) (N.toTuples (d + 1)
        (chainEquiv (TopCat.of X) (d + 1) b))) := fun b => by
    conv_rhs => rw [← b.sum_single]
    simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← smul_single_one σ (b σ), map_smul, map_smul, map_smul, map_smul, zsmul_eq_mul,
      chainEquiv_single]
    rfl
  simp only [hinner]
  rw [hsum, smallCycle, LinearEquiv.apply_symm_apply, N.ofTuples_toTuples, sbdry_toSmall,
    hcyc, map_zero, map_zero, add_zero, map_add, hθ, add_zero, ← hc]
  simp only [toSmall, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hcyc,
    map_zero, sub_zero, map_sub, hθ]
  rw [hc, valueOn_chainEquiv, hu.value w]

/-- **The column sums in degree zero, cup product from the left.** -/
theorem sum_cupBlock_mul_readBlock_left (hz : singularChainBoundary X (d + 1) z = 0)
    (w : N.Tuple 0) :
    ∑ v, (cupBlock N (smallCycle N z) (N.toTuples 0) (N.toTuples (d + 1)) *
      readBlock (u 0 (d + 1)) (N.ofTuples (d + 1))) v w = -1 := by
  classical
  rw [← sum_smallCycle_readBlock hu hz w]
  simp only [Matrix.mul_apply, cupBlock_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun (v : N.Tuple (d + 1)) _ => Finset.sum_comm,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨U, hU, hσU⟩ := isSmall_of_mem_smallCycle N hσ
  have h1 := sum_toTuples_vertex (N := N) (σ := SingularSimplex.toMap
    ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace 0 (d + 1)).op σ)) ⟨U, hU, by
      rintro _ ⟨t, rfl⟩
      exact hσU ⟨_, (SingularSimplex.toMap_map_op_apply _ σ t).symm⟩⟩
  rw [map_backFace_self _ (d + 1) (d + 1) rfl σ, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.sum_mul, h1, one_mul, mul_assoc]
  rfl

/-- **The column sums in degree zero, cup product from the right.** -/
theorem sum_cupBlock_mul_readBlock_right (hz : singularChainBoundary X (d + 1) z = 0)
    (w : N.Tuple 0) :
    ∑ v, ((cupBlock N (smallCycle N z) (N.toTuples (d + 1)) (N.toTuples 0))ᵀ *
      readBlock (u 0 (d + 1)) (N.ofTuples (d + 1))) v w = -1 := by
  classical
  rw [← sum_smallCycle_readBlock hu hz w]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cupBlock_apply, Finsupp.sum,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun (v : N.Tuple (d + 1)) _ => Finset.sum_comm,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨U, hU, hσU⟩ := isSmall_of_mem_smallCycle N hσ
  have h1 := sum_toTuples_vertex (N := N) (σ := SingularSimplex.toMap
    ((TopCat.toSSet.obj (TopCat.of X)).map (backFace 0 (d + 1)).op σ)) ⟨U, hU, by
      rintro _ ⟨t, rfl⟩
      exact hσU ⟨_, (SingularSimplex.toMap_map_op_apply _ σ t).symm⟩⟩
  have hfront : frontFace (d + 1) (d + 1) = 𝟙 _ := simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val]
    exact min_eq_left (Nat.lt_succ_iff.1 i.2)
  rw [hfront, op_id, CategoryTheory.Functor.map_id, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, h1, mul_one, mul_assoc]
  rfl

end FarTopology.Rho.Duality

end
