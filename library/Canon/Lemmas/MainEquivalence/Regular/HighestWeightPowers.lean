import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Borel.PositiveSystem
import Canon.Lemmas.MainEquivalence.Regular.PrincipalTriple
import Canon.MainEquivalence.RegularityTest
import Mathlib.Algebra.Lie.Matrix

/-!
# Powers of nilpotent matrices and the highest weight

Let `m` be the greatest level of a representation. By the theory of principal triples the least
level is `-m`, and the `m`-th power of a sum of negative root vectors with all simple coordinates
carries vectors of level `m` to vectors of level `-m`. Without the coordinate at a simple root it
does not: the values would be positive on the coroot of this root, and weights of least level are
not. So a representation with one highest weight that is positive on all positive coroots tests
regularity.

## Main results

* `HopfAlgebra.CellDatum.exists_level_eq_neg`: the opposite base.
* `HopfAlgebra.WeightRep.exists_lowering_pow_ne_zero`: the powers.
* `HopfAlgebra.WeightRep.coroot'_nonpos`: weights of least level.
* `HopfAlgebra.WeightRep.nonempty_regularityTest`
-/

noncomputable section

open Matrix

universe u

/-- Powers multiply the bound. -/
theorem Matrix.pow_mem_raising {ν R : Type*} [CommRing R] [Fintype ν] [DecidableEq ν] {g : ν → ℤ}
    {A : Matrix ν ν R} {c : ℤ} (hA : A ∈ raising R g c) (m : ℕ) : A ^ m ∈ raising R g (m * c) := by
  induction m with
  | zero => simpa using one_mem_raising
  | succ m ih =>
    rw [pow_succ, Nat.cast_succ, add_one_mul]
    exact mul_mem_raising ih hA

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] {D : CellDatum k H ι Λ Y} {n : ℕ} [Fintype ι]

variable (D) in
/-- The base of the negative roots changes the sign of the level. -/
theorem CellDatum.exists_level_eq_neg [D.P.IsReduced] (b : D.P.Base) :
    ∃ b' : D.P.Base, (∀ i, b'.IsPos i ↔ ¬ b.IsPos i) ∧ D.level b' = -D.level b := by
  let := D.P.indexNeg
  obtain ⟨b', hb'⟩ := RootPairing.exists_base_isPos_iff (P := D.P) (S := {i | ¬ b.IsPos i})
    (fun i hi j hj m hm hpos => by
      have := b.height_add hm
      simp only [Set.mem_ofPred_eq, RootPairing.Base.isPos_iff] at hi hj hpos
      omega)
    (fun i => by
      change ¬b.IsPos i ↔ ¬¬b.IsPos (-i)
      rw [not_not]
      exact (RootPairing.Base.IsPos.neg_iff_not b i).symm)
  refine ⟨b', hb', ?_⟩
  have h : ∑ᶠ (i) (_ : b'.IsPos i), D.P.coroot i = -∑ᶠ (i) (_ : b.IsPos i), D.P.coroot i := by
    have h1 := finsum_mem_neg_distrib (s := {i | b.IsPos i}) D.P.coroot (Set.toFinite _)
    refine Eq.trans (finsum_mem_eq_of_bijOn (s := {i | b.IsPos i}) (t := {i | b'.IsPos i})
      (fun i ↦ -i) ⟨fun i hi ↦ (hb' _).2 fun h ↦ ?_, neg_injective.injOn,
        fun i hi ↦ ⟨-i, ?_, neg_neg i⟩⟩ fun i _ ↦ by simp).symm h1
    · exact (RootPairing.Base.IsPos.neg_iff_not b i).1 h hi
    · exact (RootPairing.Base.IsPos.neg_iff_not b i).2 ((hb' i).1 hi)
  ext x
  change D.P.toLinearMap x _ = -D.P.toLinearMap x _
  rw [h, map_neg]

namespace WeightRep

variable (V : WeightRep D.torus n) {b : D.P.Base} {K : Type u} [Field K] [Algebra k K]

attribute [local instance] LieRing.ofAssociativeRing

/-- The greatest level is a natural number `m`, and the `m`-th power of a combination of the vectors
of the roots of height minus one carries a vector of this level to the opposite one. -/
theorem exists_lowering_pow_ne_zero [CharZero k] {p : Fin n} (hp : ∀ q, V.level b q ≤ V.level b p)
    {a : ι → K} (ha : ∀ i, b.height i = -1 → a i ≠ 0) :
    ∃ m : ℕ, V.level b p = m ∧ ∃ q, V.level b q ≤ -m ∧ (V.lowering b a ^ m) q p ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  by_cases h0 : V.levelMat K b = 0
  · have h2 : V.level b p = 0 := by
      simpa [levelMat] using congrArg (fun M ↦ M p p) h0
    exact ⟨0, h2, p, by simp [h2], by simp⟩
  obtain ⟨e, t⟩ := V.exists_isSl2Triple ha h0
  have he (q) : e q p = 0 := by
    have h1 := congrArg (fun M ↦ M q p) t.lie_h_e_nsmul
    rw [Ring.lie_def, levelMat, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply,
      nsmul_eq_mul, mul_comm (e q p), ← sub_mul] at h1
    by_contra h2
    have h3 : V.level b q - V.level b p = 2 := by exact_mod_cast mul_right_cancel₀ h2 h1
    have := hp q
    omega
  have P : t.HasPrimitiveVectorWith (Pi.single p 1 : Fin n → K) (V.level b p : K) := by
    refine ⟨by simp, ?_, ?_⟩
    · rw [Matrix.lie_apply, levelMat, mulVec_single_one]
      refine funext fun q ↦ ?_
      by_cases h : q = p
      · subst h
        simp
      · simp [h]
    · rw [Matrix.lie_apply, mulVec_single_one]
      exact funext he
  obtain ⟨m, hm⟩ := P.exists_nat
  have hm' : V.level b p = m := by exact_mod_cast hm
  have h1 := P.pow_toEnd_f_ne_zero_of_eq_nat hm le_rfl
  have h2 : (V.lowering b a ^ m) *ᵥ Pi.single p 1 ≠ 0 := by
    rwa [show LieModule.toEnd K _ (Fin n → K) (V.lowering b a) = toLin' (V.lowering b a) from rfl,
      ← toLin'_pow, toLin'_apply] at h1
  rw [mulVec_single_one] at h2
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h2
  refine ⟨m, hm', q, ?_, hq⟩
  have h3 : V.lowering b a ∈ raising K (fun r ↦ -V.level b r) 2 := fun r s h ↦ by
    have := V.level_sub_of_lowering_ne_zero h
    change 2 ≤ -V.level b r - -V.level b s
    omega
  have h4 : m * 2 ≤ -V.level b q - -V.level b p := pow_mem_raising h3 m q p hq
  omega

omit [Fintype ι] in
/-- The coroot of a root and a root vector. -/
theorem diagonal_lie_rootMat [NeZero (2 : k)] (j p : ι) :
    ⁅(diagonal fun q ↦ ((D.P.coroot' j (V.χ q) : ℤ) : k)), V.rootMat p⁆ =
      (D.P.pairing p j : k) • V.rootMat p := by
  ext r s
  rw [Ring.lie_def, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
  by_cases h : V.rootMat p r s = 0
  · simp [h]
  · rw [← D.P.root_coroot'_eq_pairing, ← V.sub_eq_root_of_rootMat_ne_zero h, map_sub]
    push_cast
    ring

/-- Weights of least level are not positive on positive coroots. -/
theorem coroot'_nonpos [CharZero k] {r : Fin n} (hr : ∀ q, V.level b r ≤ V.level b q) {j : ι}
    (hj : b.IsPos j) : D.P.coroot' j (V.χ r) ≤ 0 := by
  set h : Matrix (Fin n) (Fin n) k := diagonal fun q ↦ ((D.P.coroot' j (V.χ q) : ℤ) : k) with hh
  by_cases h0 : h = 0
  · have h1 : D.P.coroot' j (V.χ r) = 0 := by
      simpa [hh] using congrArg (fun M ↦ M r r) h0
    exact h1.le
  have t : IsSl2Triple h (V.rootMat j) (V.rootMat (D.opp j)) := by
    refine ⟨h0, V.rootMat_mul_sub_rootMat_mul j, ?_, ?_⟩
    · rw [V.diagonal_lie_rootMat, D.P.pairing_same, Int.cast_ofNat, ofNat_smul_eq_nsmul]
    · rw [V.diagonal_lie_rootMat, CellDatum.opp, D.P.pairing_reflectionPerm_self_left,
        D.P.pairing_same, Int.cast_neg, Int.cast_ofNat, neg_smul, ofNat_smul_eq_nsmul]
  have P : t.symm.HasPrimitiveVectorWith (Pi.single r 1 : Fin n → k)
      ((-D.P.coroot' j (V.χ r) : ℤ) : k) := by
    refine ⟨by simp, ?_, ?_⟩
    · rw [Matrix.lie_apply, mulVec_single_one]
      refine funext fun q ↦ ?_
      by_cases h : q = r
      · subst h
        simp [hh]
      · simp [h, hh]
    · rw [Matrix.lie_apply, mulVec_single_one]
      refine funext fun q ↦ by_contra fun h1 ↦ ?_
      have h2 := V.level_sub_of_rootMat_ne_zero b h1
      have h3 : b.height (D.opp j) = -b.height j :=
        let := D.P.indexNeg
        b.height_reflectionPerm_self j
      have h4 : 0 < b.height j := hj
      have := hr q
      omega
  obtain ⟨m, hm⟩ := P.exists_nat
  have h1 : -D.P.coroot' j (V.χ r) = m := by exact_mod_cast hm
  omega

/-- Combinations of root vectors raise a grading if these root vectors do. -/
theorem tangentMat_mem_raising {g : Fin n → ℤ} {c : ℤ} {a : ι → K}
    (h : ∀ p r s, a p ≠ 0 → V.rootMat p r s ≠ 0 → c ≤ g r - g s) :
    V.tangentMat (bigCellTangent D.isRootHom (0, a)) ∈ raising K g c := by
  have h0 : (diagonal fun i ↦ (0 : Λ →+ K) (V.χ i)) = 0 := diagonal_zero
  rw [V.tangentMat_bigCellTangent, h0, zero_add]
  refine sum_mem fun p _ r s hrs ↦ h p r s (fun h1 ↦ hrs ?_) fun h1 ↦ hrs ?_ <;> simp [h1]

/-- **A representation whose weights are lower than a regular dominant one tests regularity.** -/
theorem nonempty_regularityTest [CharZero k] [D.P.IsReduced]
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ V.c p.1 p.2) = ⊤) {t : Fin n}
    (ht : ∀ q, q ≠ t → V.level b q < V.level b t)
    (hpos : ∀ i, b.IsPos i → 0 < D.P.coroot' i (V.χ t)) : Nonempty (RegularityTest D b) := by
  classical
  obtain ⟨b', hb', hlev⟩ := D.exists_level_eq_neg b
  have hlev' (q : Fin n) : V.level b' q = -V.level b q := DFunLike.congr_fun hlev (V.χ q)
  have hheight (i : ι) : b'.height i = -b.height i := by
    have h := DFunLike.congr_fun hlev (D.P.root i)
    rw [AddMonoidHom.neg_apply, D.level_root, D.level_root] at h
    omega
  have hle (q : Fin n) : V.level b q ≤ V.level b t := by
    by_cases h : q = t
    · rw [h]
    · exact (ht q h).le
  obtain ⟨m, hm, q₀, hq₀, -⟩ := V.exists_lowering_pow_ne_zero hle (a := (1 : ι → k)) (by simp)
  have : Nonempty (Fin n) := ⟨t⟩
  obtain ⟨r₀, hr₀⟩ := Finite.exists_min (V.level b)
  have hle' (q : Fin n) : V.level b' q ≤ V.level b' r₀ := by
    rw [hlev', hlev']
    exact neg_le_neg (hr₀ q)
  have hlow (q : Fin n) : -m ≤ V.level b q := by
    obtain ⟨m', hm', q', hq', -⟩ :=
      V.exists_lowering_pow_ne_zero hle' (a := (1 : ι → k)) (by simp)
    rw [hlev'] at hm' hq'
    have := hr₀ q
    have := hle q'
    omega
  have hneg {K : Type u} [Field K] [Algebra k K] {a : ι → K} (ha : ∀ i, b.IsPos i → a i = 0) :
      V.tangentMat (bigCellTangent D.isRootHom (0, a)) ∈ raising K (V.level b') 2 := by
    refine V.tangentMat_mem_raising fun p r s hp h ↦ ?_
    have h1 := (hb' p).2 fun h2 ↦ hp (ha p h2)
    rw [V.level_sub_of_rootMat_ne_zero b' h]
    have h2 : 0 < b'.height p := h1
    omega
  have hpow {K : Type u} [Field K] [Algebra k K] {a : ι → K} (ha : ∀ i, b.IsPos i → a i = 0)
      {p q : Fin n} (h : (V.tangentMat (bigCellTangent D.isRootHom (0, a)) ^ m) p q ≠ 0) :
      q = t ∧ V.level b p = -m := by
    have h1 := pow_mem_raising (hneg ha) m p q h
    rw [hlev', hlev'] at h1
    have h2 := hlow p
    have h3 := hle q
    refine ⟨by_contra fun h4 ↦ ?_, by omega⟩
    have := ht q h4
    omega
  refine ⟨⟨n, V, t, m, hV, fun {i} hi ↦ ?_, fun {K} _ _ i hi r q ↦ ?_, fun {K} _ _ a ha p q hq ↦ ?_,
    fun {K} _ _ a ha h i hi ↦ ?_, fun {K} _ _ a ha ha' ↦ ?_⟩⟩
  · by_contra! h
    have h1 := congrArg (fun M ↦ M t t) (V.rootMat_mul_sub_rootMat_mul i)
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply, diagonal_apply_eq,
      Finset.sum_eq_zero fun q _ ↦ by rw [h, zero_mul],
      Finset.sum_eq_zero fun q _ ↦ ?_, sub_zero] at h1
    · exact (hpos i hi).ne (by exact_mod_cast h1)
    · by_contra h2
      have h3 := V.level_sub_of_rootMat_ne_zero b (right_ne_zero_of_mul h2)
      have h4 : 0 < b.height i := hi
      have := hle q
      omega
  · rw [← sub_eq_zero]
    by_contra h
    have h1 := V.mat_x_sub_one_mem b' ((hb' i).2 hi) r t q h
    rw [hlev', hlev'] at h1
    have := hle q
    omega
  · exact by_contra fun h ↦ hq (hpow ha h).1
  · intro h0
    obtain ⟨p, q, hpq⟩ : ∃ p q,
        (V.tangentMat (bigCellTangent D.isRootHom (0, a)) ^ m) p q ≠ 0 := by
      by_contra! h1
      exact h (Matrix.ext h1)
    obtain ⟨rfl, hp⟩ := hpow ha hpq
    have hopp (p : ι) : b.height (D.opp p) = -b.height p :=
      let := D.P.indexNeg
      b.height_reflectionPerm_self p
    let j := D.opp i
    have hj : j ∈ b.support := b.mem_support_of_height_eq_one (by rw [hopp, hi, neg_neg])
    obtain ⟨C, hC⟩ := Finite.exists_le fun p ↦ |D.P.pairing p j|
    have h1 : V.tangentMat (bigCellTangent D.isRootHom (0, a)) ∈
        raising K (fun r ↦ C * V.level b' r + D.P.coroot' j (V.χ r)) (2 * C) := by
      refine V.tangentMat_mem_raising fun p r s hp h ↦ ?_
      have h1 : D.P.coroot' j (V.χ r) - D.P.coroot' j (V.χ s) = D.P.pairing p j := by
        rw [← map_sub, V.sub_eq_root_of_rootMat_ne_zero h, D.P.root_coroot'_eq_pairing]
      have h2 := V.level_sub_of_rootMat_ne_zero b' h
      have h3 : 0 < b'.height p := (hb' p).2 fun h2 ↦ hp (ha p h2)
      have h4 := abs_le.1 (hC p)
      change 2 * C ≤ C * V.level b' r + _ - (C * V.level b' s + _)
      have h5 : C * V.level b' r - C * V.level b' s = C * (2 * b'.height p) := by
        rw [← h2, mul_sub]
      by_cases h6 : b'.height p = 1
      · have h7 : D.P.pairing (D.opp p) j ≤ 0 := by
          have h := b.pairingIn_le_zero_of_ne (i := D.opp p) (j := j) (fun h7 ↦ hp ?_)
            (b.mem_support_of_height_eq_one (by rw [hopp, ← hheight, h6])) hj
          · exact (D.P.algebraMap_pairingIn ℤ _ _).symm.trans_le h
          · rw [← D.opp_opp p, h7, D.opp_opp, h0]
        rw [CellDatum.opp, D.P.pairing_reflectionPerm_self_left] at h7
        rw [h6] at h5
        linarith
      · have h7 : 2 ≤ b'.height p := by omega
        nlinarith
    have h2 : m * (2 * C) ≤ C * V.level b' p + D.P.coroot' j (V.χ p) -
      (C * V.level b' q + D.P.coroot' j (V.χ q)) := pow_mem_raising h1 m _ _ hpq
    rw [hlev', hlev', hp, hm] at h2
    have h3 := V.coroot'_nonpos (r := p) (fun s ↦ hp.le.trans (hlow s)) (b.isPos_of_mem_support hj)
    have h4 := hpos j (b.isPos_of_mem_support hj)
    linarith
  · obtain ⟨m', hm', q, hq, h⟩ := V.exists_lowering_pow_ne_zero hle ha'
    obtain rfl : m' = m := by omega
    set x := V.tangentMat (bigCellTangent D.isRootHom (0, a)) with hx
    set e := V.lowering b a with he
    have he2 : e ∈ raising K (V.level b') 2 := fun r s hrs ↦ by
      have := V.level_sub_of_lowering_ne_zero hrs
      rw [hlev', hlev']
      omega
    have hxe : x - e ∈ raising K (V.level b') 4 := by
      have h0 : (diagonal fun i ↦ (0 : Λ →+ K) (V.χ i)) = 0 := diagonal_zero
      rw [hx, he, V.tangentMat_bigCellTangent, h0, zero_add, lowering, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      refine sum_mem fun p _ ↦ ?_
      split_ifs with hp
      · rw [sub_self]
        exact zero_mem _
      · rw [sub_zero]
        intro r s hrs
        have h1 : ¬ b.IsPos p := fun h ↦ hrs (by simp [ha p h])
        have h2 := V.level_sub_of_rootMat_ne_zero b' (p := p) (r := r) (s := s)
          fun h ↦ hrs (by simp [h])
        have h3 : 0 < b'.height p := (hb' p).2 h1
        rw [hheight] at h2 h3
        omega
    have key (l : ℕ) : x ^ l - e ^ l ∈ raising K (V.level b') (l * 2 + 2) := by
      induction l with
      | zero => simp
      | succ l ih =>
        have h1 : x ^ (l + 1) - e ^ (l + 1) = x ^ l * (x - e) + (x ^ l - e ^ l) * e := by
          rw [pow_succ, pow_succ]
          noncomm_ring
        rw [h1]
        exact add_mem (raising_anti (by push_cast; omega)
          (mul_mem_raising (pow_mem_raising (hneg ha) l) hxe))
          (raising_anti (by push_cast; omega) (mul_mem_raising ih he2))
    intro h0
    have h1 := key m' q t (by
      rw [h0, zero_sub, Matrix.neg_apply]
      exact neg_ne_zero.2 h)
    have := hlow q
    rw [hlev', hlev'] at h1
    omega

end WeightRep

end HopfAlgebra
