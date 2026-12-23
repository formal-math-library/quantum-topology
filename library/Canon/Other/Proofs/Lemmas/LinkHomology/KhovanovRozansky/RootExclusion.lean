import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.HomogeneousPart
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RootModel
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowExclusion
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Excluding a row by a monic polynomial in the last internal variable

Exchanging the entries of one row of a Koszul factorization changes the parity. If a first entry is
then, up to a scalar, a monic polynomial `M` in the only internal variable, the factorization is
homotopy equivalent to the one of the other rows over the algebra of the root of `M`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

section Swap

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The sign `(-1)` to the number of rows of `S` before `r`. -/
def leadingSign (S : Finset (Fin m)) (r : Fin m) : R :=
  (-1) ^ (S.filter fun t => t < r).card

lemma leadingSign_symmDiff (S : Finset (Fin m)) (r j : Fin m) :
    leadingSign (symmDiff S {j}) r = (if j < r then -1 else 1) * (leadingSign S r : R) := by
  classical
  have hF : (symmDiff S {j}).filter (· < r) =
      if j < r then symmDiff (S.filter (· < r)) {j} else S.filter (· < r) := by
    ext t
    by_cases h : j < r <;> by_cases ht : t = j <;> simp [Finset.mem_symmDiff, h, ht]
  unfold leadingSign
  rw [hF]
  by_cases h : j < r
  · rw [if_pos h, if_pos h]
    by_cases hj : j ∈ S.filter (· < r)
    · rw [show symmDiff (S.filter (· < r)) {j} = (S.filter (· < r)).erase j by
        ext t; by_cases ht : t = j <;> simp_all [Finset.mem_symmDiff]]
      conv_rhs => rw [← Finset.card_erase_add_one hj, pow_succ]
      ring
    · rw [show symmDiff (S.filter (· < r)) {j} = insert j (S.filter (· < r)) by
        ext t; by_cases ht : t = j <;> simp_all [Finset.mem_symmDiff]]
      rw [Finset.card_insert_of_notMem hj, pow_succ]
      ring
  · rw [if_neg h, if_neg h, one_mul]

lemma leadingSign_mul_self (S : Finset (Fin m)) (r : Fin m) :
    (leadingSign S r : R) * leadingSign S r = 1 := by
  rw [leadingSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The involution turning the row `r` over. -/
def swapRow (r : Fin m) : (Finset (Fin m) → R) →ₗ[R] (Finset (Fin m) → R) where
  toFun v S := leadingSign S r * v (symmDiff S {r})
  map_add' v w := funext fun S => mul_add _ _ _
  map_smul' c v := funext fun S => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma swapRow_apply (r : Fin m) (v : Finset (Fin m) → R) (S : Finset (Fin m)) :
    swapRow r v S = leadingSign S r * v (symmDiff S {r}) := rfl

lemma swapRow_swapRow (r : Fin m) (v : Finset (Fin m) → R) : swapRow r (swapRow r v) = v := by
  funext S
  rw [swapRow_apply, swapRow_apply, symmDiff_symmDiff_cancel_right, leadingSign_symmDiff,
    if_neg (lt_irrefl r), one_mul, ← mul_assoc, leadingSign_mul_self, one_mul]

/-- Exchanging the entries of the row `r` commutes with the Koszul differentials. -/
theorem swapRow_koszulDifferential (a b : Fin m → R) (r : Fin m) (v : Finset (Fin m) → R) :
    swapRow r (koszulDifferential a b v) =
      koszulDifferential (Function.update a r (b r)) (Function.update b r (a r)) (swapRow r v) := by
  classical
  funext S
  simp only [swapRow_apply, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, swapRow_apply, koszulSign_symmDiff,
    leadingSign_symmDiff]
  by_cases hir : i = r
  · subst hir
    rw [Function.update_self, Function.update_self, symmDiff_symmDiff_cancel_right]
    by_cases hi : i ∈ S
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton, hi, lt_irrefl, if_false, if_true,
        not_true, and_false, or_self]
      ring
    · simp only [Finset.mem_symmDiff, Finset.mem_singleton, hi, lt_irrefl, if_false, if_true,
        not_false_iff, and_true, or_true]
      ring
  · rw [Function.update_of_ne hir, Function.update_of_ne hir, symmDiff_right_comm S {r} {i}]
    have hmem : i ∈ symmDiff S {r} ↔ i ∈ S := by simp [Finset.mem_symmDiff, hir]
    simp only [hmem]
    ring

end Swap

variable {ι σ : Type} [Unique ι] {M : Polynomial (MvPolynomial σ ℚ)} {hM : M.Monic}

variable (ι M) in
/-- The map sending the only internal variable to the root. -/
def rootMap : MvPolynomial ι (MvPolynomial σ ℚ) →ₐ[MvPolynomial σ ℚ] AdjoinRoot M :=
  aeval fun _ => AdjoinRoot.root M

lemma rootMap_symm (q : Polynomial (MvPolynomial σ ℚ)) :
    rootMap ι M ((uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm q) = AdjoinRoot.mk M q := by
  refine AlgHom.congr_fun (φ₁ := (rootMap ι M).comp
    (uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm.toAlgHom) (φ₂ := AdjoinRoot.mkₐ M)
    (Polynomial.algHom_ext ?_) q
  simp [rootMap]

variable (ι hM) in
/-- The section of `rootMap` by remainders, with the division by a multiple of `M`. -/
def rootSection {b : MvPolynomial ι (MvPolynomial σ ℚ)}
    (hb : Associated (uniqueAlgEquiv (MvPolynomial σ ℚ) ι b) M) : RowSection (rootMap ι M) b :=
  RowSection.ofDvd
    ((uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm.toLinearMap ∘ₗ AdjoinRoot.modByMonicHom hM)
    (by
      obtain ⟨q, hq⟩ := hb.symm.dvd
      rw [← (uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm_apply_apply b, rootMap_symm, hq,
        AdjoinRoot.mk_eq_zero]
      exact dvd_mul_right _ _)
    (IsLeftCancelMulZero.mul_left_cancel_of_ne_zero fun h => hM.ne_zero
      (zero_dvd_iff.1 (by simpa [h] using hb.dvd)))
    (fun v => by
      show rootMap ι M ((uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm
        (AdjoinRoot.modByMonicHom hM v)) = v
      rw [rootMap_symm]
      exact AdjoinRoot.mk_leftInverse hM v)
    (fun u => by
      set e := uniqueAlgEquiv (MvPolynomial σ ℚ) ι
      rw [← e.symm_apply_apply u]
      show b ∣ e.symm (e u) - e.symm (AdjoinRoot.modByMonicHom hM (rootMap ι M (e.symm (e u))))
      rw [rootMap_symm, AdjoinRoot.modByMonicHom_mk, ← map_sub, ← e.symm_apply_apply b]
      refine map_dvd e.symm ((hb.dvd).trans ?_)
      rw [Polynomial.modByMonic_eq_sub_mul_div, sub_sub_cancel]
      exact dvd_mul_right _ _)

omit [Unique ι] in
lemma hasRootDegree_rootMap (hH : HasUnivariateDegree M (2 * M.natDegree))
    {u : MvPolynomial ι (MvPolynomial σ ℚ)} {d : ℤ} (hu : HasTotalDegree u d) :
    HasRootDegree hM (rootMap ι M u) d :=
  hasRootDegree_aeval hH (fun _ => by simpa using HasRootDegree.root_pow hH 1) hu

variable {n : ℕ} {w : MvPolynomial σ ℚ} {m : ℕ}
  {a b : Fin (m + 1) → MvPolynomial ι (MvPolynomial σ ℚ)} {r : Fin (m + 1)}

variable (ι M) in
/-- The entries of the rows other than `r` at the root. -/
def rootRest (r : Fin (m + 1)) (a : Fin (m + 1) → MvPolynomial ι (MvPolynomial σ ℚ)) :
    Fin m → AdjoinRoot M :=
  rowRest (rootMap ι M) r a

lemma sum_rootRest (hr : Associated (uniqueAlgEquiv (MvPolynomial σ ℚ) ι (a r)) M)
    (hw : ∑ i, a i * b i = C w) :
    ∑ i, rootRest ι M r a i * rootRest ι M r b i =
      algebraMap (MvPolynomial σ ℚ) (AdjoinRoot M) w := by
  have h := congrArg (rootMap ι M) hw
  have h0 : rootMap ι M (a r) = 0 := by
    obtain ⟨q, hq⟩ := hr.symm.dvd
    rw [← (uniqueAlgEquiv (MvPolynomial σ ℚ) ι).symm_apply_apply (a r), rootMap_symm, hq,
      AdjoinRoot.mk_eq_zero]
    exact dvd_mul_right _ _
  rw [map_sum, Fin.sum_univ_succAbove _ r, map_mul, h0, zero_mul, zero_add] at h
  simp only [rootMap, aeval_C] at h
  rw [← h]
  simp [rootRest, rowRest, rootMap]

variable {shift : Fin (m + 1) → ℤ} {offset : ℤ}

/-- The factorization of the rows other than `r` over the algebra of the root, of the opposite
parity, the offset increased by the shift of `r`. -/
def rootExcluded (hH : HasUnivariateDegree M (2 * M.natDegree))
    (hr : Associated (uniqueAlgEquiv (MvPolynomial σ ℚ) ι (a r)) M) (hw : ∑ i, a i * b i = C w)
    (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) : MatrixFactorization n w :=
  rootFactorization hM hH (rootRest ι M r a) (rootRest ι M r b) (fun i => shift (r.succAbove i))
    (offset + shift r) 1 (sum_rootRest hr hw) (fun _ => hasRootDegree_rootMap hH (ha _))
    fun _ => hasRootDegree_rootMap hH (hb _)

variable (ι M r) in
/-- The projection to the rows other than `r`, the row `r` turned over. -/
def rootProjection : (Finset (Fin (m + 1)) → MvPolynomial ι (MvPolynomial σ ℚ))
    →ₗ[MvPolynomial σ ℚ] (Finset (Fin m) → AdjoinRoot M) :=
  rowProjection (rootMap ι M) r ∘ₗ (swapRow r).restrictScalars (MvPolynomial σ ℚ)

omit [Unique ι] in
lemma rootProjection_apply (v : Finset (Fin (m + 1)) → MvPolynomial ι (MvPolynomial σ ℚ))
    (T : Finset (Fin m)) : rootProjection ι M r v T =
      leadingSign (withRow r T) r * rootMap ι M (v (insert r (withRow r T))) := by
  have h : symmDiff (withRow r T) {r} = insert r (withRow r T) := by
    ext t
    by_cases ht : t = r <;> simp [Finset.mem_symmDiff, ht, notMem_withRow]
  show rootMap ι M (swapRow r v (withRow r T)) = _
  rw [swapRow_apply, h, map_mul, leadingSign, map_pow, map_neg, map_one]
  rfl

lemma rootProjection_isHomogeneousMap (hH : HasUnivariateDegree M (2 * M.natDegree)) :
    GradedFreeModule.IsHomogeneousMap
      (M := koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i)
      (N := rootModule hM (fun S => offset + shift r + ∑ i ∈ S, shift (r.succAbove i)) 1)
      (rootProjection ι M r) 0 0 := by
  classical
  rintro ⟨S, c⟩ ⟨T, k⟩ e h
  have hbasis : (koszulModule ι σ fun S => offset + ∑ i ∈ S, shift i).basis ⟨S, c⟩ =
      (Pi.single S (monomial c 1) : Finset (Fin (m + 1)) → MvPolynomial ι (MvPolynomial σ ℚ)) := by
    show (Pi.basis fun _ => basisMonomials ι (MvPolynomial σ ℚ)) ⟨S, c⟩ = _
    rw [Pi.basis_apply, coe_basisMonomials]
  rw [hbasis] at h
  erw [rootModule_repr] at h
  have hval : rootProjection ι M r (Pi.single S (monomial c 1)) T ≠ 0 := fun h0 => h (by
    erw [h0, map_zero]
    rw [Polynomial.coeff_zero, coeff_zero])
  rw [rootProjection_apply] at hval
  erw [rootProjection_apply] at h
  obtain rfl : insert r (withRow r T) = S := by
    by_contra hne
    exact hval (by rw [Pi.single_eq_of_ne hne, map_zero, mul_zero])
  rw [Pi.single_eq_same] at h
  refine ⟨?_, ?_⟩
  · show ((T.card : ZMod 2) + 1) = ((insert r (withRow r T)).card : ZMod 2) + 0
    rw [Finset.card_insert_of_notMem (notMem_withRow T), card_withRow, Nat.cast_add, Nat.cast_one,
      add_zero]
  have hdeg : HasRootDegree hM (leadingSign (withRow r T) r *
      rootMap ι M (monomial c 1)) (2 * (c.degree : ℤ)) := by
    have hm : HasTotalDegree (monomial c (1 : MvPolynomial σ ℚ)) (2 * (c.degree : ℤ)) := by
      intro a b hab
      classical
      rw [coeff_monomial] at hab
      split at hab
      · next hac =>
        rw [coeff_one] at hab
        split at hab
        · next hb => simp [← hac, ← hb]
        · exact absurd rfl hab
      · exact absurd (coeff_zero b) hab
    rcases neg_one_pow_eq_or (AdjoinRoot M) ((withRow r T).filter fun t => t < r).card with h' | h'
    · simpa [leadingSign, h'] using hasRootDegree_rootMap (hM := hM) hH hm
    · simpa [leadingSign, h'] using (hasRootDegree_rootMap (hM := hM) hH hm).neg
  have := hdeg k e h
  show 2 * (e.degree : ℤ) + (offset + shift r + ∑ i ∈ T, shift (r.succAbove i) + 2 * ((k : ℕ) : ℤ))
    = offset + ∑ i ∈ insert r (withRow r T), shift i + 2 * (c.degree : ℤ) + 0
  rw [Finset.sum_insert (notMem_withRow T), withRow, Finset.sum_map]
  simp only [Fin.succAboveEmb_apply]
  omega

/-- The projection of a Koszul factorization onto the one over the root. -/
def rootExclusionHom (hH : HasUnivariateDegree M (2 * M.natDegree))
    (hr : Associated (uniqueAlgEquiv (MvPolynomial σ ℚ) ι (a r)) M) (hw : ∑ i, a i * b i = C w)
    (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) :
    koszulFactorization a b shift offset hw ha hb ⟶
      rootExcluded (hM := hM) (offset := offset) hH hr hw ha hb :=
  ⟨rootProjection ι M r, rootProjection_isHomogeneousMap hH, LinearMap.ext fun v => by
    have hz : rootMap ι M (Function.update b r (a r) r) = 0 := by
      rw [Function.update_self]
      exact (rootSection ι hM hr).map_eq_zero
    have hne : ∀ i : Fin m, r.succAbove i ≠ r := Fin.succAbove_ne r
    refine Eq.symm ((congrArg (rowProjection (rootMap ι M) r)
      (swapRow_koszulDifferential a b r v)).trans ((rowProjection_koszulDifferential
          hz _).trans ?_))
    have e : ∀ c : Fin (m + 1) → MvPolynomial ι (MvPolynomial σ ℚ), ∀ x,
        rowRest (rootMap ι M) r (Function.update c r x) = rootRest ι M r c := fun c x => by
      funext i
      simp [rootRest, rowRest]
    rw [e, e]
    rfl⟩

/-- Excluding a row by the root of a monic polynomial is a homotopy equivalence. -/
theorem exists_rootExclusion_inverse (hH : HasUnivariateDegree M (2 * M.natDegree))
    (hr : Associated (uniqueAlgEquiv (MvPolynomial σ ℚ) ι (a r)) M) (hw : ∑ i, a i * b i = C w)
    (ha : ∀ i, HasTotalDegree (a i) (n + 1 - shift i))
    (hb : ∀ i, HasTotalDegree (b i) (n + 1 + shift i)) :
    ∃ g, MatrixFactorization.IsNullHomotopic
        (rootExclusionHom (hM := hM) (offset := offset) hH hr hw ha hb ≫ g - 𝟙 _) ∧
      MatrixFactorization.IsNullHomotopic
        (g ≫ rootExclusionHom (hM := hM) (offset := offset) hH hr hw ha hb - 𝟙 _) := by
  set a' := Function.update a r (b r) with ha'
  set b' := Function.update b r (a r) with hb'
  let R := MvPolynomial σ ℚ
  let X := Finset (Fin (m + 1)) → MvPolynomial ι R
  let E : RowSection (rootMap ι M) (b' r) :=
    { rootSection ι hM hr with
      map_eq_zero := by rw [hb', Function.update_self]; exact (rootSection ι hM hr).map_eq_zero
      mul_quot := fun u => by
        rw [hb', Function.update_self]; exact (rootSection ι hM hr).mul_quot u
      quot_mul := fun u => by
        rw [hb', Function.update_self]; exact (rootSection ι hM hr).quot_mul u }
  have hw' : ∑ i, a' i * b' i = algebraMap R (MvPolynomial ι R) w := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hw
    by_cases hi : i = r
    · subst hi
      rw [ha', hb', Function.update_self, Function.update_self, mul_comm]
    · rw [ha', hb', Function.update_of_ne hi, Function.update_of_ne hi]
  have hrest : rowRest (rootMap ι M) r a' = rootRest ι M r a ∧
      rowRest (rootMap ι M) r b' = rootRest ι M r b := by
    constructor <;> funext i <;>
      simp [rootRest, rowRest, ha', hb']
  let s : X →ₗ[R] X := (swapRow r).restrictScalars R
  let g : (Finset (Fin m) → AdjoinRoot M) →ₗ[R] X := s ∘ₗ E.rowInclusion a'
  let h : X →ₗ[R] X := -(s ∘ₗ E.rowHomotopy ∘ₗ s)
  have hg : (koszulDifferential a b).restrictScalars R ∘ₗ g = g ∘ₗ
      (koszulDifferential (rootRest ι M r a) (rootRest ι M r b)).restrictScalars R :=
    LinearMap.ext fun y => by
      show koszulDifferential a b (swapRow r (E.rowInclusion a' y)) = swapRow r _
      rw [← hrest.1, ← hrest.2]
      refine Eq.trans ?_ (congrArg (swapRow r) (E.rowInclusion_koszulDifferential w hw' y))
      conv_lhs => rw [← swapRow_swapRow r (koszulDifferential a b _)]
      rw [swapRow_koszulDifferential, ← ha', ← hb', swapRow_swapRow]
  suffices H : (∀ v : X, swapRow r (E.rowInclusion a' (rowProjection (rootMap ι M) r
        (swapRow r v))) - v = koszulDifferential a b (-(swapRow r (E.rowHomotopy (swapRow r v)))) +
          -(swapRow r (E.rowHomotopy (swapRow r (koszulDifferential a b v))))) ∧
      ∀ y, rowProjection (rootMap ι M) r (swapRow r (swapRow r (E.rowInclusion a' y))) = y by
    obtain ⟨g₀, -, h₁, h₂⟩ := MatrixFactorization.exists_homotopy_inverse_of_linear
      (M := koszulFactorization a b shift offset hw ha hb)
      (rootExclusionHom (hM := hM) (offset := offset) hH hr hw ha hb) g hg h H.1 0
      fun y => by
        refine (sub_eq_zero.2 (H.2 y)).trans ?_
        rw [LinearMap.zero_apply, LinearMap.zero_apply, map_zero, add_zero]
        rfl
    exact ⟨g₀, h₁, h₂⟩
  refine ⟨fun v => ?_, fun y => ?_⟩
  · have e := congrArg (swapRow r) (E.id_sub_rowInclusion_rowProjection (a := a') (swapRow r v))
    rw [map_sub, map_add, swapRow_swapRow] at e
    rw [swapRow_koszulDifferential a b r v, ← ha', ← hb']
    have e2 : ∀ z, swapRow r (koszulDifferential a' b' z) =
        koszulDifferential a b (swapRow r z) := fun z => by
      conv_lhs => rw [← swapRow_swapRow r z]
      rw [ha', hb', ← swapRow_koszulDifferential, swapRow_swapRow]
    rw [e2] at e
    rw [map_neg, ← neg_add, ← e, neg_sub]
  · rw [swapRow_swapRow, E.rowProjection_rowInclusion]

end Canon.LinkHomology.KhovanovRozansky
