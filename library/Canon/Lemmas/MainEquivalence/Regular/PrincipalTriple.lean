import Canon.Lemmas.AlgebraicGroup.SL2
import Canon.Lemmas.MainEquivalence.Nilpotency.LeviReduction
import Canon.Lemmas.MainEquivalence.Regular.Levels
import Canon.Lemmas.FurtherNotions.Coroot.Bracket
import Canon.Lemmas.FurtherNotions.Coroot.RootHom
import Mathlib.Algebra.Lie.Sl2

/-!
# Principal triples

The vectors of the roots of height minus one, the sum of the positive coroots and suitable
combinations of the vectors of the simple roots form triples as in the Lie algebra of traceless
matrices of size two. So no combination of positive root vectors commutes with the first of them.

## Main definitions and results

* `HopfAlgebra.WeightRep.lowering`: combinations of the vectors of the roots of height minus one.
* `HopfAlgebra.WeightRep.rootMat_mul_sub_rootMat_mul`: the commutator of opposite root vectors.
* `HopfAlgebra.WeightRep.exists_isSl2Triple`
* `HopfAlgebra.WeightRep.eq_zero_of_commute_lowering`
-/

noncomputable section

open Matrix MatrixGroups FurtherNotions.Coroot

universe u

/-- Roots of height one are simple. -/
theorem RootPairing.Base.mem_support_of_height_eq_one {ι M N : Type*} [Finite ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {i : ι} (hi : b.height i = 1) :
    i ∈ b.support := by
  obtain ⟨j, hj, h⟩ := (b.isPos_iff.2 (by omega) : b.IsPos i).exists_mem_support_pos_pairingIn
  rw [P.zero_lt_pairingIn_iff'] at h
  by_contra hne
  obtain ⟨l, hl⟩ := P.root_sub_root_mem_of_pairingIn_pos h fun h' ↦ hne (h' ▸ hj)
  exact b.height_ne_zero l (by rw [b.height_sub hl, hi, b.height_one_of_mem_support hj, sub_self])

namespace HopfAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] {D : CellDatum k H ι X Y}

variable (D) in
/-- Opposite root points commute up to the coroot, to first order. -/
theorem CellDatum.x_mul_x_opp (i : ι) {R : Type u} [CommRing R] [Algebra k R] {s t : R} {b : Rˣ}
    (hs : s * s = 0) (ht : t * t = 0) (hb : (b : R) = 1 + s * t) :
    D.x i s * D.x (D.opp i) t = D.x (D.opp i) t * D.cotor i b * D.x i s := by
  have h1 : D.cotor i (1 : Rˣ) = 1 := by
    have h := D.cotor_mul i (1 : Rˣ) 1
    rwa [mul_one, left_eq_mul] at h
  have hb' : (↑b⁻¹ : R) = 1 - s * t :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -t * t * hs)
  have hs' : D.x i s = rootMap D i (SpecialLinearGroup.transvection zero_ne_one s) := by
    rw [rootMap_of_fst D i (a := 1) (by simp [SpecialLinearGroup.transvection_coe])]
    simp [cellFst, D.x_zero, h1, SpecialLinearGroup.transvection_coe]
  have ht' : D.x (D.opp i) t = rootMap D i (SpecialLinearGroup.transvection one_ne_zero t) := by
    rw [rootMap_of_fst D i (a := 1) (by simp [SpecialLinearGroup.transvection_coe])]
    simp [cellFst, D.x_zero, h1, SpecialLinearGroup.transvection_coe]
  have h2 : t * ↑b⁻¹ = t := by rw [hb']; linear_combination -s * ht
  have h3 : s * ↑b⁻¹ = s := by rw [hb']; linear_combination -t * hs
  conv_lhs => rw [hs', ht']
  rw [← rootMap_mul, rootMap_of_fst D i (a := b)
    (by simp [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, hb]), cellFst]
  simp [SpecialLinearGroup.transvection_coe, Matrix.mul_apply, h2, h3]

/-- Sums over the roots of height minus one. -/
theorem CellDatum.sum_height_neg_one [Fintype ι] (b : D.P.Base) {M : Type*}
    [AddCommMonoid M] (F : ι → M) :
    ∑ p with b.height p = -1, F p = ∑ j ∈ b.support, F (D.opp j) := by
  let := D.P.indexNeg
  have h (i : ι) : b.height (D.opp i) = -b.height i := b.height_reflectionPerm_self i
  refine Finset.sum_nbij' D.opp D.opp (fun i hi ↦ b.mem_support_of_height_eq_one ?_)
    (fun i hi ↦ ?_) (fun i _ ↦ D.opp_opp i) (fun i _ ↦ D.opp_opp i) fun i _ ↦ by rw [D.opp_opp]
  · rw [h, (Finset.mem_filter.1 hi).2, neg_neg]
  · simpa [h] using b.height_one_of_mem_support hi

namespace WeightRep

variable {n : ℕ} (V : WeightRep D.torus n)

/-- **The commutator of opposite root vectors is the coroot.** -/
theorem rootMat_mul_sub_rootMat_mul (i : ι) :
    V.rootMat i * V.rootMat (D.opp i) - V.rootMat (D.opp i) * V.rootMat i =
      diagonal fun j ↦ ((D.P.coroot' i (V.χ j) : ℤ) : k) := by
  let ξ (p : ι) : PointDerivation k H := PointDerivation.mk
    (Polynomial.lcoeff k 1 ∘ₗ (D.root p).toLinearMap) fun a b ↦ by
      simp [Polynomial.mul_coeff_one, (D.isRootHom p).coeff_zero]
  have h : ⁅ξ i, ξ (D.opp i)⁆ =
      torusLie D.torus ((Int.castAddHom k).comp (D.P.coroot' i).toAddMonoidHom) :=
    lie_eq_torusLie (D.isRootHom i) (D.isRootHom (D.opp i)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      fun R _ _ s t b hs ht hb ↦ D.x_mul_x_opp i hs ht hb
  exact (V.formMat_lie (ξ i) (ξ (D.opp i))).symm.trans
    ((congrArg (fun ζ ↦ V.formMat (WithConv.toConv (PointDerivation.toForm k H ζ))) h).trans
      (V.formMat_torusLie _))

variable {b : D.P.Base}

/-- The vectors of a simple root and of the negative of another one commute. -/
theorem commute_rootMat [NeZero (2 : k)] [Finite ι] {i j : ι} (hi : i ∈ b.support)
    (hj : j ∈ b.support) (hij : i ≠ j) : Commute (V.rootMat i) (V.rootMat (D.opp j)) := by
  have := Fintype.ofFinite ι
  have hopp : D.P.root (D.opp j) = -D.P.root j := by simp [CellDatum.opp]
  have h0 (p q : ι) {r s : Fin n} (h : (V.rootMat p * V.rootMat q) r s ≠ 0) :
      V.χ r - V.χ s = D.P.root p + D.P.root q := by
    rw [Matrix.mul_apply] at h
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [← V.sub_eq_root_of_rootMat_ne_zero (left_ne_zero_of_mul hl),
      ← V.sub_eq_root_of_rootMat_ne_zero (right_ne_zero_of_mul hl)]
    abel
  obtain ⟨w, hw⟩ := exists_tangentMat_eq_commutator V ((D.isRootHom i).rootTangent k)
    ((D.isRootHom (D.opp j)).rootTangent k)
  obtain ⟨c, a, ha⟩ := V.exists_tangentMat_eq w
  rw [V.tangentMat_rootTangent, V.tangentMat_rootTangent] at hw
  refine sub_eq_zero.1 (Matrix.ext fun r s ↦ by_contra fun h ↦ ?_)
  have hrs : V.χ r - V.χ s = D.P.root i - D.P.root j := by
    rw [Matrix.zero_apply, Matrix.sub_apply, sub_eq_zero] at h
    by_cases h1 : (V.rootMat i * V.rootMat (D.opp j)) r s = 0
    · rw [h0 _ _ fun h2 ↦ h (h1.trans h2.symm), hopp]
      abel
    · rw [h0 _ _ h1, hopp, sub_eq_add_neg]
  have hne : r ≠ s := fun h1 ↦
    hij (D.P.root.injective (sub_eq_zero.1 (by rw [← hrs, h1, sub_self])))
  have h1 : V.tangentMat w r s ≠ 0 := by
    rw [hw]
    exact h
  rw [ha, Matrix.add_apply, diagonal_apply_ne _ hne, zero_add, Matrix.sum_apply] at h1
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine b.sub_notMem_range_root hi hj ⟨p, ?_⟩
  rw [← hrs, V.sub_eq_root_of_rootMat_ne_zero (p := p) fun h2 ↦ hp (by simp [h2])]

variable {K : Type u} [Field K]

/-- The matrix of the sum of the positive coroots. -/
def levelMat (K : Type*) [Ring K] (b : D.P.Base) : Matrix (Fin n) (Fin n) K :=
  diagonal fun j ↦ (V.level b j : K)

attribute [local instance] LieRing.ofAssociativeRing

/-- The commutator of the sum of the coroots with a matrix that raises the level by a constant. -/
theorem levelMat_lie {A : Matrix (Fin n) (Fin n) K} {m : ℤ}
    (hA : ∀ r s, A r s ≠ 0 → V.level b r - V.level b s = m) :
    ⁅V.levelMat K b, A⁆ = (m : K) • A := by
  ext r s
  rw [Ring.lie_def, levelMat, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
    smul_eq_mul]
  by_cases h : A r s = 0
  · simp [h]
  · rw [← hA r s h]
    push_cast
    ring

variable [Algebra k K] [Fintype ι]

/-- The matrix of a combination of the vectors of the roots of height minus one. -/
def lowering (b : D.P.Base) (a : ι → K) : Matrix (Fin n) (Fin n) K :=
  ∑ p with b.height p = -1, a p • (V.rootMat p).map (algebraMap k K)

/-- **Principal triples.** -/
theorem exists_isSl2Triple [CharZero k] {a : ι → K} (ha : ∀ p, b.height p = -1 → a p ≠ 0)
    (h0 : V.levelMat K b ≠ 0) : ∃ e, IsSl2Triple (V.levelMat K b) e (V.lowering b a) := by
  classical
  let E (p : ι) : Matrix (Fin n) (Fin n) K := (V.rootMat p).map (algebraMap k K)
  have hE (p : ι) : ⁅V.levelMat K b, E p⁆ = ((2 * b.height p : ℤ) : K) • E p :=
    V.levelMat_lie fun r s h ↦ V.level_sub_of_rootMat_ne_zero b fun h1 ↦ h (by simp [E, h1])
  obtain ⟨m, hm⟩ : ∃ m : ι → ℤ, ∑ᶠ (i) (_ : b.IsPos i), D.P.coroot i =
      ∑ j ∈ b.support, m j • D.P.coroot j := by
    refine finsum_mem_induction (fun v ↦ ∃ m : ι → ℤ, v = ∑ j ∈ b.support, m j • D.P.coroot j)
      ⟨0, by simp⟩ (fun {v w} ⟨m, hm⟩ ⟨m', hm'⟩ ↦ ⟨m + m', ?_⟩) fun i _ ↦ ?_
    · rw [hm, hm', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_smul]
    · obtain ⟨f, -, -, hf⟩ := b.flip.exists_root_eq_sum_int i
      exact ⟨f, hf⟩
  have hlow : V.lowering b a = ∑ j ∈ b.support, a (D.opp j) • E (D.opp j) :=
    D.sum_height_neg_one b fun p ↦ a p • E p
  have hopp (j : ι) (hj : j ∈ b.support) : b.height (D.opp j) = -1 :=
    let := D.P.indexNeg
    (b.height_reflectionPerm_self j).trans (by rw [b.height_one_of_mem_support hj])
  refine ⟨∑ j ∈ b.support, (m j / a (D.opp j) : K) • E j, h0, ?_, ?_, ?_⟩
  · have hmap (A B : Matrix (Fin n) (Fin n) k) :
        ⁅A.map (algebraMap k K), B.map (algebraMap k K)⁆ =
          (A * B - B * A).map (algebraMap k K) := by
      rw [Ring.lie_def, Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
    have hEF (i : ι) (hi : i ∈ b.support) : ⁅E i, V.lowering b a⁆ =
        a (D.opp i) • diagonal fun r ↦ ((D.P.coroot' i (V.χ r) : ℤ) : K) := by
      rw [hlow, lie_sum, Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ ?_, lie_smul, hmap,
        V.rootMat_mul_sub_rootMat_mul, diagonal_map (map_zero _)]
      · simp
      · rw [lie_smul, hmap, (V.commute_rootMat hi hj hji.symm).eq, sub_self,
          Matrix.map_zero _ (map_zero _), smul_zero]
    have hlev : V.levelMat K b = ∑ i ∈ b.support, (m i : K) •
        diagonal fun r ↦ ((D.P.coroot' i (V.χ r) : ℤ) : K) := by
      ext r s
      rw [levelMat, Matrix.sum_apply]
      by_cases hrs : r = s
      · subst hrs
        have h : V.level b r = ∑ j ∈ b.support, m j * D.P.coroot' j (V.χ r) := by
          change D.P.toLinearMap.flip _ (V.χ r) = _
          rw [hm]
          simp
        simp [h]
      · simp [hrs]
    rw [sum_lie, hlev]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_lie, hEF i hi, smul_smul, div_mul_cancel₀ _ (ha _ (hopp i hi))]
  · rw [lie_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lie_smul, hE, b.height_one_of_mem_support hj, smul_comm, mul_one, Int.cast_ofNat,
      two_smul, two_smul]
  · rw [hlow, lie_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [lie_smul, hE, hopp j hj, smul_comm, mul_neg_one, Int.cast_neg, Int.cast_ofNat, neg_smul,
      two_smul, two_smul]

/-- Combinations of root vectors of height minus one lower the level by two. -/
theorem level_sub_of_lowering_ne_zero [NeZero (2 : k)] {a : ι → K} {r s : Fin n}
    (h : V.lowering b a r s ≠ 0) : V.level b r - V.level b s = -2 := by
  rw [lowering, Matrix.sum_apply] at h
  obtain ⟨p, hp, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [V.level_sub_of_rootMat_ne_zero b (p := p) fun h1 ↦ h (by simp [h1]),
    (Finset.mem_filter.1 hp).2]
  rfl

/-- A matrix that raises the level does not commute with one whose lowest term is a sum of the
vectors of all roots of height minus one. -/
theorem eq_zero_of_commute_lowering [CharZero k] {a : ι → K} (ha : ∀ p, b.height p = -1 → a p ≠ 0)
    {N : Matrix (Fin n) (Fin n) K} (hN : ∀ r s, V.level b r - V.level b s ≤ -2 →
      N r s = V.lowering b a r s) {A : Matrix (Fin n) (Fin n) K}
    (hA : ∀ r s, A r s ≠ 0 → 0 < V.level b r - V.level b s) (h : Commute A N) :
    A = 0 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let g (p : Fin n × Fin n) : ℤ := V.level b p.1 - V.level b p.2
  by_contra h0
  -- the lowest term of `A`
  obtain ⟨q, hq, hmin⟩ := Set.exists_min_image {p : Fin n × Fin n | A p.1 p.2 ≠ 0} g
    (Set.toFinite _) (by
      by_contra h1
      exact h0 (Matrix.ext fun r s ↦ by_contra fun h2 ↦ h1 ⟨(r, s), h2⟩))
  let B : Matrix (Fin n) (Fin n) K := of fun r s ↦ if g (r, s) = g q then A r s else 0
  have hB (r s) (h : B r s ≠ 0) : V.level b r - V.level b s = g q :=
    of_not_not fun h1 ↦ h (if_neg h1)
  have hlev : V.levelMat K b ≠ 0 := by
    intro h1
    have h2 (r) : V.level b r = 0 := by
      simpa [levelMat] using congrArg (fun M ↦ M r r) h1
    exact (hA q.1 q.2 hq).ne' (by rw [h2, h2, sub_self])
  obtain ⟨e, t⟩ := V.exists_isSl2Triple ha hlev
  have hBf : ⁅V.lowering b a, B⁆ = 0 := by
    have hadd (r l s) : g (r, s) = g (r, l) + g (l, s) := (sub_add_sub_cancel _ _ _).symm
    have hf (r s) (h1 : g (r, s) ≠ -2) : V.lowering b a r s = 0 :=
      of_not_not fun h2 ↦ h1 (V.level_sub_of_lowering_ne_zero h2)
    have hB0 (r s) (h1 : g (r, s) ≠ g q) : B r s = 0 := if_neg h1
    have hBA (r s) (h1 : g (r, s) = g q) : B r s = A r s := if_pos h1
    have hA0 (r s) (h1 : g (r, s) < g q) : A r s = 0 :=
      of_not_not fun h2 ↦ h1.not_ge (hmin (r, s) h2)
    ext r s
    rw [Ring.lie_def, Matrix.sub_apply, Matrix.zero_apply, Matrix.mul_apply, Matrix.mul_apply]
    by_cases hrs : g (r, s) = g q - 2
    · have h1 : (N * A) r s - (A * N) r s = 0 := by rw [h.eq, sub_self]
      rw [Matrix.mul_apply, Matrix.mul_apply] at h1
      rw [← h1]
      congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ ?_
      · have h2 := hadd r l s
        rcases lt_trichotomy (g (l, s)) (g q) with h3 | h3 | h3
        · rw [hA0 _ _ h3, hB0 _ _ h3.ne, mul_zero, mul_zero]
        · rw [hBA _ _ h3, hN r l (by change g (r, l) ≤ -2; omega)]
        · rw [hN r l (by change g (r, l) ≤ -2; omega), hf r l (by omega), zero_mul, zero_mul]
      · have h2 := hadd r l s
        rcases lt_trichotomy (g (r, l)) (g q) with h3 | h3 | h3
        · rw [hA0 _ _ h3, hB0 _ _ h3.ne, zero_mul, zero_mul]
        · rw [hBA _ _ h3, hN l s (by change g (l, s) ≤ -2; omega)]
        · rw [hN l s (by change g (l, s) ≤ -2; omega), hf l s (by omega), mul_zero, mul_zero]
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_self]
      · intro l _
        have h2 := hadd r l s
        by_cases h3 : g (r, l) = g q
        · rw [hf l s (by omega), mul_zero]
        · rw [hB0 _ _ h3, zero_mul]
      · intro l _
        have h2 := hadd r l s
        by_cases h3 : g (l, s) = g q
        · rw [hf r l (by omega), zero_mul]
        · rw [hB0 _ _ h3, mul_zero]
  have hB1 : ⁅-V.levelMat K b, B⁆ = ((-g q : ℤ) : K) • B := by
    rw [neg_lie, V.levelMat_lie hB, Int.cast_neg, neg_smul]
  have hB2 : B ≠ 0 := fun h1 ↦ hq (by simpa [B] using congrArg (fun M ↦ M q.1 q.2) h1)
  obtain ⟨m, hm⟩ := (⟨hB2, hB1, hBf⟩ :
    t.symm.HasPrimitiveVectorWith B ((-g q : ℤ) : K)).exists_nat
  have h2 : -g q = m := by exact_mod_cast hm
  have h3 : 0 < g q := hA q.1 q.2 hq
  omega

end WeightRep

end HopfAlgebra

end
