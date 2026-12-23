/-
The cup product of a cycle and translations of a nerve.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.NerveTransport

/-!
# Translations and the cup product

Let a group act by isometries and let a cycle differ from its translate by the boundary of a
chain of small simplices.  Then the cup product on the cycle of two cochains of a nerve is kept by
the translations of the nerve, up to a homotopy local for the translation.  The cup product is
read along arbitrary chain maps to the tuples: it sees only their homotopy class, it changes by a
homotopy with the chain, and it is natural in the space.

## Main definitions

* `FarTopology.CG.cupPair`: the cup product on a chain read along two families of maps.

## Main results

* `FarTopology.CG.exists_cupPair_invariant`: the invariance.
-/

open Matrix Finsupp SingularSubdivision CategoryTheory Simplicial Opposite AlgebraicTopology
open TopologicalFour.LTwo TopologicalFour.Twisted FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε)

/-- The cup product on the chain `c`, with signs, read along two families of maps. -/
def cupPair {m : ℕ} (c : singularChain X m) (D E : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ)) :
    Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m fun k l => if k + l = m then cupSign k • cupBlock N c (D k) (E l) else 0

/-- The maps commute with the boundaries. -/
def IsChainFamily (D : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ)) : Prop :=
  ∀ k, N.tupleBdry k ∘ₗ D (k + 1) = D k ∘ₗ sbdry X k

variable {N} {m : ℕ} {c : singularChain X (m + 1)}
  {D D' E E' : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ)}

/-- The blocks of a homotopy of the second factor. -/
def rightFam (c : singularChain X (m + 1)) (D : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (K : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ)) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := fun k l => match l with
  | 0 => 0
  | j + 1 => if k + j = m + 1 then cupSign k • cupBlock N c (D k) (K j) else 0

/-- **The cup product sees the second family up to homotopy.** -/
theorem cupPair_sub_right (hc : singularChainBoundary X (m + 1) c = 0) (hD : IsChainFamily N D)
    (K : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ)) (h0 : E' 0 = E 0 + N.tupleBdry 0 ∘ₗ K 0)
    (hsucc : ∀ j, E' (j + 1) = E (j + 1) + (N.tupleBdry (j + 1) ∘ₗ K (j + 1) + K j ∘ₗ sbdry X j)) :
    cupPair N c D E' - cupPair N c D E =
      (coboundary N (m + 1))ᵀ * assemble N (m + 1) (rightFam c D K) +
        assemble N (m + 1) (rightFam c D K) * coboundary N (m + 1) := by
  rw [cupPair, cupPair, coboundary, assemble_sub, upFam_transpose_mul, mul_upFam, assemble_add]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hkl : k + l = m + 1
  swap
  · have e2 : rightFam c D K (k + 1) l = 0 := by
      cases l with
      | zero => rfl
      | succ j => simp only [rightFam]; rw [if_neg]; omega
    have e3 : rightFam c D K k (l + 1) = 0 := by
      simp only [rightFam]; rw [if_neg]; omega
    simp [hkl, e2, e3]
  rw [if_pos hkl, if_pos hkl, if_pos (by omega), if_pos (by omega), ← smul_sub]
  simp only [rightFam, if_pos hkl, Matrix.smul_mul]
  rw [cupBlock_mul_opBlock]
  cases l with
  | zero =>
    rw [h0, cupBlock_add_right, add_sub_cancel_left]
    simp
  | succ j =>
    rw [hsucc, cupBlock_add_right, add_sub_cancel_left, cupBlock_add_right, smul_add]
    simp only
    rw [if_pos (by omega), Matrix.mul_smul, opBlock_transpose_mul_cupBlock, hD,
      cupBlock_sbdry_left hc (by omega), smul_smul]
    refine (add_comm _ _).trans (congrArg (· + _) (congrArg (· • _) ?_))
    rw [cupSign]
    rcases neg_one_pow_eq_or ℚ k with e | e <;> simp [e]

/-- The blocks of a homotopy of the first factor. -/
def leftFam (c : singularChain X (m + 1)) (K : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ))
    (E : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ)) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := fun k l => match k with
  | 0 => 0
  | j + 1 => if j + l = m + 1 then cupSign j • cupBlock N c (K j) (E l) else 0

/-- **The cup product sees the first family up to homotopy.** -/
theorem cupPair_sub_left (hc : singularChainBoundary X (m + 1) c = 0) (hE : IsChainFamily N E)
    (K : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ)) (h0 : D' 0 = D 0 + N.tupleBdry 0 ∘ₗ K 0)
    (hsucc : ∀ j, D' (j + 1) = D (j + 1) + (N.tupleBdry (j + 1) ∘ₗ K (j + 1) + K j ∘ₗ sbdry X j)) :
    cupPair N c D' E - cupPair N c D E =
      (coboundary N (m + 1))ᵀ * assemble N (m + 1) (leftFam c K E) +
        assemble N (m + 1) (leftFam c K E) * coboundary N (m + 1) := by
  rw [cupPair, cupPair, coboundary, assemble_sub, upFam_transpose_mul, mul_upFam, assemble_add]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hkl : k + l = m + 1
  swap
  · have e2 : leftFam c K E (k + 1) l = 0 := by
      simp only [leftFam]; rw [if_neg]; omega
    have e3 : leftFam c K E k (l + 1) = 0 := by
      cases k with
      | zero => rfl
      | succ j => simp only [leftFam]; rw [if_neg]; omega
    simp [hkl, e2, e3]
  rw [if_pos hkl, if_pos hkl, if_pos (by omega), if_pos (by omega), ← smul_sub]
  simp only [leftFam, if_pos hkl, Matrix.mul_smul]
  rw [opBlock_transpose_mul_cupBlock]
  cases k with
  | zero =>
    rw [h0, cupBlock_add_left, add_sub_cancel_left]
    simp
  | succ j =>
    rw [hsucc, cupBlock_add_left, add_sub_cancel_left, cupBlock_add_left, smul_add]
    simp only
    rw [if_pos (by omega), Matrix.smul_mul, cupBlock_mul_opBlock, hE,
      cupBlock_sbdry_left hc (by omega), smul_smul]
    congr 2
    rw [cupSign]
    rcases neg_one_pow_eq_or ℚ j with e | e <;> simp [e]

/-- Stokes' formula for any chain. -/
theorem cupBlock_singularChainBoundary {n k l k' l' : ℕ} (b : singularChain X (n + 1))
    (hn : n = k' + l') (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ))
    (E : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) :
    cupBlock N (n := n) (singularChainBoundary X (n + 1) b) D E =
      cupBlock N b (D ∘ₗ sbdry X k') E + (-1 : ℚ) ^ k' • cupBlock N b D (E ∘ₗ sbdry X l') := by
  subst hn
  ext v w
  have h := congrArg (fun φ => linearCombination ℤ φ b)
    (singularCoboundary_cochainCupAux (R := ℚ) (X := X) (LinearMap.mul ℚ ℚ) k' l'
      (entryAlong N D v) (entryAlong N E w))
  simp only [linearCombination_singularCoboundary_eq, singularCoboundary_entryAlong] at h
  simp only [cupBlock, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [h]
  simp only [linearCombination_apply, Finsupp.sum, Pi.add_apply, Pi.smul_apply, smul_add,
    Finset.sum_add_distrib, smul_comm _ ((-1 : ℤ) ^ k'), ← Finset.smul_sum]
  simp only [zsmul_eq_mul]
  push_cast
  ring

/-- The blocks of a homotopy of the chain. -/
def chainFam (b : singularChain X (m + 2)) (D E : ∀ k, SChain X k →ₗ[ℤ] (N.Tuple k →₀ ℤ)) :
    ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := fun k l =>
  if k + l = m + 2 then ((-1 : ℚ) ^ k * cupSign k) • cupBlock N b (D k) (E l) else 0

/-- **The cup product sees the chain up to homology.** -/
theorem cupPair_boundary (b : singularChain X (m + 2)) (hD : IsChainFamily N D)
    (hE : IsChainFamily N E) :
    cupPair N (m := m + 1) (singularChainBoundary X (m + 2) b) D E =
      (coboundary N (m + 1))ᵀ * assemble N (m + 1) (chainFam b D E) +
        assemble N (m + 1) (chainFam b D E) * coboundary N (m + 1) := by
  rw [cupPair, coboundary, upFam_transpose_mul, mul_upFam, assemble_add]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.add_apply]
  by_cases hkl : k + l = m + 1
  · rw [if_pos hkl, if_pos (by omega), if_pos (by omega), chainFam, chainFam, if_pos (by omega),
      if_pos (by omega), Matrix.mul_smul, Matrix.smul_mul, opBlock_transpose_mul_cupBlock,
      cupBlock_mul_opBlock, hD, hE, cupBlock_singularChainBoundary b hkl.symm, smul_add, smul_smul]
    congr 2
    · rw [pow_succ, show cupSign (k + 1) = -((-1) ^ k * cupSign k) from rfl]
      rcases neg_one_pow_eq_or ℚ k with e | e <;> simp [e]
    · ring
  · rw [if_neg hkl]
    have e1 : chainFam b D E (k + 1) l = 0 := if_neg (by omega)
    have e2 : chainFam b D E k (l + 1) = 0 := if_neg (by omega)
    simp [e1, e2]

/-- The block is additive in the chain. -/
theorem cupBlock_sub {n k l k' l' : ℕ} (c c' : singularChain X n)
    (D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ)) (E : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)) :
    cupBlock N (c - c') D E = cupBlock N c D E - cupBlock N c' D E := by
  ext v w
  simp [cupBlock]

/-- The cup product is additive in the chain. -/
theorem cupPair_sub (c c' : singularChain X (m + 1)) :
    cupPair N (c - c') D E = cupPair N c D E - cupPair N c' D E := by
  rw [cupPair, cupPair, cupPair, assemble_sub]
  refine assemble_congr fun k l _ _ => ?_
  simp only [Pi.sub_apply]
  split_ifs
  · rw [cupBlock_sub, smul_sub]
  · rw [sub_zero]

/-- The cup product is natural in the space. -/
theorem cupPair_singularChainPush (f : C(X, X)) (c : singularChain X (m + 1)) :
    cupPair N (singularChainPush (m + 1) f c) D E =
      cupPair N c (fun k => D k ∘ₗ push f k) fun l => E l ∘ₗ push f l := by
  refine assemble_congr fun k l _ _ => ?_
  split_ifs with h
  · refine congrArg (cupSign k • ·) (Matrix.ext fun v w => ?_)
    rw [cupBlock_apply, cupBlock_apply, singularChainPush, lmapDomain_apply,
      Finsupp.sum_mapDomain_index (fun _ => by simp) fun _ _ _ => by push_cast; rw [add_mul]]
    refine Finsupp.sum_congr fun σ _ => ?_
    simp only [LinearMap.comp_apply, push_single]
    congr 3
  · rfl

section Locality

variable {G : Type} [CommGroup G] [MulAction G X] [IsIsometricSMul G X]

/-- A block of two translated readings of small simplices. -/
theorem dist_le_of_cupBlock_translated {n k l k' l' : ℕ} {c : singularChain X n} {δ r s : ℝ}
    (hc : ∀ σ ∈ c.support, ∀ t u,
      dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ δ)
    {D : SChain X k' →ₗ[ℤ] (N.Tuple k →₀ ℤ)} {E : SChain X l' →ₗ[ℤ] (N.Tuple l →₀ ℤ)} {a b : G}
    (hD : ∀ σ : C(Splx k', X), (∀ t u, dist (σ t) (σ u) ≤ δ) → ∀ v ∈ (D (single σ 1)).support,
      dist (a • simplexPos σ) (N.tuplePos v) ≤ r)
    (hE : ∀ σ : C(Splx l', X), (∀ t u, dist (σ t) (σ u) ≤ δ) → ∀ v ∈ (E (single σ 1)).support,
      dist (b • simplexPos σ) (N.tuplePos v) ≤ s)
    {v : N.Tuple k} {w : N.Tuple l} (h : cupBlock N c D E v w ≠ 0) :
    dist (N.tuplePos v) ((a * b⁻¹) • N.tuplePos w) ≤ r + δ + s := by
  rw [cupBlock_apply, Finsupp.sum] at h
  obtain ⟨σ, hσ, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hrange : ∀ {q : ℕ} (f : ⦋q⦌ ⟶ ⦋n⦌) (t), ∃ t', SingularSimplex.toMap
      ((TopCat.toSSet.obj (TopCat.of X)).map f.op σ) t = SingularSimplex.toMap σ t' :=
    fun f t => ⟨_, SingularSimplex.toMap_map_op_apply f σ t⟩
  set x := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (frontFace k' n).op σ)
  set y := SingularSimplex.toMap ((TopCat.toSSet.obj (TopCat.of X)).map (backFace l' n).op σ)
  have hx : ∀ t u, dist (x t) (x u) ≤ δ := fun t u => by
    obtain ⟨t', ht⟩ := hrange (frontFace k' n) t
    obtain ⟨u', hu⟩ := hrange (frontFace k' n) u
    exact ht ▸ hu ▸ hc σ hσ t' u'
  have hy : ∀ t u, dist (y t) (y u) ≤ δ := fun t u => by
    obtain ⟨t', ht⟩ := hrange (backFace l' n) t
    obtain ⟨u', hu⟩ := hrange (backFace l' n) u
    exact ht ▸ hu ▸ hc σ hσ t' u'
  have h1 := hD x hx v (Finsupp.mem_support_iff.2 fun h0 => hne (by rw [h0]; simp))
  have h2 := hE y hy w (Finsupp.mem_support_iff.2 fun h0 => hne (by rw [h0]; simp))
  have h3 : dist (simplexPos x) (simplexPos y) ≤ δ := by
    obtain ⟨t', ht⟩ := hrange (frontFace k' n) (vertices k' 0)
    obtain ⟨u', hu⟩ := hrange (backFace l' n) (vertices l' 0)
    show dist (x (vertices k' 0)) (y (vertices l' 0)) ≤ δ
    rw [ht, hu]
    exact hc σ hσ t' u'
  rw [← dist_smul a] at h3
  have h2' : dist (a • simplexPos y) ((a * b⁻¹) • N.tuplePos w) ≤ s := by
    rw [mul_smul, dist_smul, ← dist_smul b, smul_inv_smul]
    exact h2
  linarith [dist_triangle4 (N.tuplePos v) (a • simplexPos x) (a • simplexPos y)
    ((a * b⁻¹) • N.tuplePos w), dist_comm (N.tuplePos v) (a • simplexPos x)]

/-- Taking nearest tuples after a translation. -/
theorem isChainFamily_translation (g : G) :
    IsChainFamily N fun k => N.toTuples k ∘ₗ push (translation g) k := fun k =>
  LinearMap.ext fun x => by simp [N.tupleBdry_toTuples, ← push_sbdry]

/-- The homotopy of a translated reading moves a simplex near its translate. -/
theorem dist_le_of_mem_translatedHomotopy (hε : 0 < ε) (g : G) {j : ℕ} {σ : C(Splx j, X)} {δ : ℝ}
    (hσ : ∀ t u, dist (σ t) (σ u) ≤ δ) {w : N.Tuple (j + 1)}
    (hw : w ∈ ((N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1) ∘ₗ N.retractionHomotopy j)
      (single σ 1)).support) :
    dist (g • simplexPos σ) (N.tuplePos w) ≤ 2 * δ + 4 * ε := by
  classical
  rw [← LinearMap.comp_assoc, LinearMap.comp_apply] at hw
  obtain ⟨τ, hτ, hwτ⟩ := Finset.mem_biUnion.1
    (support_apply_subset (N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1)) _ hw)
  rw [LinearMap.comp_apply] at hwτ
  obtain ⟨h1, h2⟩ := N.dist_le_of_mem_retractionHomotopy hε hσ hτ
  rw [← dist_smul g] at h2
  linarith [dist_le_of_mem_toTuples_translation N g h1 hwτ,
    dist_triangle (g • simplexPos σ) (g • simplexPos τ) (N.tuplePos w)]

/-- The translation of a straightened nearest tuple. -/
theorem translated_roundTrip_zero (g : G) :
    (N.toTuples 0 ∘ₗ push (translation g) 0 ∘ₗ N.ofTuples 0) ∘ₗ N.toTuples 0 =
      N.toTuples 0 ∘ₗ push (translation g) 0 + N.tupleBdry 0 ∘ₗ
        (N.toTuples 1 ∘ₗ push (translation g) 1 ∘ₗ N.retractionHomotopy 0) :=
  LinearMap.ext fun x => by
    simp [N.ofTuples_toTuples_zero, N.tupleBdry_toTuples, ← push_sbdry]

/-- The translation of a straightened nearest tuple, in positive degrees. -/
theorem translated_roundTrip_succ (g : G) (j : ℕ) :
    (N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1) ∘ₗ N.ofTuples (j + 1)) ∘ₗ
        N.toTuples (j + 1) =
      N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1) + (N.tupleBdry (j + 1) ∘ₗ
        (N.toTuples (j + 2) ∘ₗ push (translation g) (j + 2) ∘ₗ N.retractionHomotopy (j + 1)) +
        (N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1) ∘ₗ N.retractionHomotopy j) ∘ₗ
          sbdry X j) :=
  LinearMap.ext fun x => by
    simp [N.ofTuples_toTuples, N.tupleBdry_toTuples, ← push_sbdry]

/-- A product of the cup product with a translation on the right. -/
theorem cupPair_mul_transport {n : ℕ} (c : singularChain X n) (g : G) :
    cupPair N c N.toTuples N.toTuples * transport N n (translation g) =
      cupPair N c N.toTuples
        fun l => (N.toTuples l ∘ₗ push (translation g) l ∘ₗ N.ofTuples l) ∘ₗ N.toTuples l := by
  rw [cupPair, transport, mul_diagFam]
  refine assemble_congr fun k l _ _ => ?_
  split_ifs
  · rw [Matrix.smul_mul, cupBlock_mul_opBlock]
  · rw [Matrix.zero_mul]

/-- A product of the cup product with a transposed translation on the left. -/
theorem transport_transpose_mul_cupPair {n : ℕ} (c : singularChain X n) (g : G) :
    (transport N n (translation g))ᵀ * cupPair N c N.toTuples N.toTuples =
      cupPair N c (fun l => (N.toTuples l ∘ₗ push (translation g) l ∘ₗ N.ofTuples l) ∘ₗ
        N.toTuples l) N.toTuples := by
  rw [cupPair, transport, diagFam_transpose_mul]
  refine assemble_congr fun k l _ _ => ?_
  split_ifs
  · rw [Matrix.mul_smul, opBlock_transpose_mul_cupBlock]
  · rw [Matrix.mul_zero]

/-- **Translations keep the cup product up to local homotopy.** -/
theorem exists_cupPair_invariant (hε : 0 < ε) {δ : ℝ} (hδ : 0 ≤ δ) (g : G)
    (hc : singularChainBoundary X (m + 1) c = 0)
    (hcs : ∀ σ ∈ c.support, ∀ t u,
      dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ δ)
    {b : singularChain X (m + 2)}
    (hb : singularChainBoundary X (m + 2) b = singularChainPush (m + 1) (translation g) c - c)
    (hbs : ∀ σ ∈ b.support, ∀ t u,
      dist (SingularSimplex.toMap σ t) (SingularSimplex.toMap σ u) ≤ δ) :
    IsShiftHomotopic (coboundary N (m + 1)) (idxPos N (m + 1)) g (4 * δ + 6 * ε)
      (cupPair N c N.toTuples N.toTuples * transport N (m + 1) (translation g⁻¹))
      ((transport N (m + 1) (translation g))ᵀ * cupPair N c N.toTuples N.toTuples) := by
  have hto : IsChainFamily N N.toTuples := fun k => LinearMap.ext fun x => N.tupleBdry_toTuples x
  set Kr : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ) := fun j =>
    N.toTuples (j + 1) ∘ₗ push (translation g⁻¹) (j + 1) ∘ₗ N.retractionHomotopy j
  set Kl : ∀ j, SChain X j →ₗ[ℤ] (N.Tuple (j + 1) →₀ ℤ) := fun j =>
    N.toTuples (j + 1) ∘ₗ push (translation g) (j + 1) ∘ₗ N.retractionHomotopy j
  have e1 := cupPair_sub_right (E := fun k => N.toTuples k ∘ₗ push (translation g⁻¹) k)
    (E' := fun l => (N.toTuples l ∘ₗ push (translation g⁻¹) l ∘ₗ N.ofTuples l) ∘ₗ N.toTuples l)
    hc hto Kr (translated_roundTrip_zero g⁻¹) fun j => translated_roundTrip_succ g⁻¹ j
  have e2 := cupPair_sub_left (D := fun k => N.toTuples k ∘ₗ push (translation g) k)
    (D' := fun l => (N.toTuples l ∘ₗ push (translation g) l ∘ₗ N.ofTuples l) ∘ₗ N.toTuples l)
    hc hto Kl (translated_roundTrip_zero g) fun j => translated_roundTrip_succ g j
  have e3 := cupPair_boundary b hto (isChainFamily_translation (N := N) g⁻¹)
  have hid : ∀ l, (N.toTuples l ∘ₗ push (translation g⁻¹) l) ∘ₗ push (translation g) l =
      N.toTuples l := fun l => LinearMap.ext fun x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add u v hu hv => rw [map_add, hu, hv, map_add]
    | single σ a =>
      simp only [LinearMap.comp_apply, push_single]
      rw [← ContinuousMap.comp_assoc, translation_comp, inv_mul_cancel,
        show (translation (1 : G) : C(X, X)).comp σ = σ from
          ContinuousMap.ext fun t => one_smul G (σ t)]
  rw [hb, cupPair_sub, cupPair_singularChainPush, funext hid] at e3
  rw [← cupPair_mul_transport] at e1
  rw [← transport_transpose_mul_cupPair] at e2
  refine ⟨assemble N (m + 1) (rightFam c N.toTuples Kr) -
      assemble N (m + 1) (chainFam b N.toTuples fun k => N.toTuples k ∘ₗ push (translation g⁻¹) k) -
      assemble N (m + 1) (leftFam c Kl N.toTuples), ?_, ?_⟩
  · have h1 : ∀ (a : G) {k : ℕ} (σ : C(Splx k, X)), (∀ t u, dist (σ t) (σ u) ≤ δ) →
        ∀ v ∈ ((N.toTuples k ∘ₗ push (translation a) k) (single σ 1)).support,
          dist (a • simplexPos σ) (N.tuplePos v) ≤ δ + ε := fun a k σ hσ v hv =>
      dist_le_of_mem_toTuples_translation N a hσ hv
    have h0 : ∀ {k : ℕ} (σ : C(Splx k, X)), (∀ t u, dist (σ t) (σ u) ≤ δ) →
        ∀ v ∈ (N.toTuples k (single σ 1)).support,
          dist ((1 : G) • simplexPos σ) (N.tuplePos v) ≤ δ + ε := fun σ hσ v hv => by
      rw [one_smul]
      exact N.dist_le_of_mem_toTuples hσ hv
    refine IsLocal.sub (IsLocal.sub ?_ ?_) ?_
    all_goals rintro ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ h
    all_goals simp only [assemble, Matrix.of_apply, rightFam, leftFam, chainFam] at h
    · rcases l with _ | j
      · simp at h
      dsimp only at h
      by_cases hkj : k + j = m + 1
      · rw [if_pos hkj, Matrix.smul_apply, smul_eq_mul] at h
        have := dist_le_of_cupBlock_translated hcs h0
          (fun σ hσ v hv => dist_le_of_mem_translatedHomotopy hε g⁻¹ hσ hv) (right_ne_zero_of_mul h)
        rw [inv_inv, one_mul] at this
        exact this.trans (by linarith)
      · simp [hkj] at h
    · by_cases hkl : k + l = m + 2
      · rw [if_pos hkl, Matrix.smul_apply, smul_eq_mul] at h
        have := dist_le_of_cupBlock_translated hbs h0 (h1 g⁻¹) (right_ne_zero_of_mul h)
        rw [inv_inv, one_mul] at this
        exact this.trans (by linarith)
      · simp [hkl] at h
    · rcases k with _ | j
      · simp at h
      dsimp only at h
      by_cases hjl : j + l = m + 1
      · rw [if_pos hjl, Matrix.smul_apply, smul_eq_mul] at h
        have := dist_le_of_cupBlock_translated hcs
          (fun σ hσ v hv => dist_le_of_mem_translatedHomotopy hε g hσ hv) h0
          (right_ne_zero_of_mul h)
        rw [inv_one, mul_one] at this
        exact this.trans (by linarith)
      · simp [hjl] at h
  · simp only [Matrix.mul_sub, Matrix.sub_mul]
    linear_combination (norm := abel) e1 - e2 - e3

end Locality

end FarTopology.CG

end
