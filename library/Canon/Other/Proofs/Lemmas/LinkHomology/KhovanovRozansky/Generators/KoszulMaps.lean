import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.GluingKoszul
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.HomogeneousPart
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.KoszulStabilisation
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RegularExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.TriangularColumn

/-!
# Maps out of Koszul factorizations with regular second column

A map between Koszul factorizations over the external variables alone is a vector in the rows of
both, and `d' f ∓ f d` is the Koszul differential of that vector. If the second column of the
source is regular, excluding its rows shows that such a map is determined up to homotopy by the
image of the top vector modulo the ideal of the column, which may be any cycle.

## Main results

* `exists_homotopy_of_top`: a cycle whose top image lies in the ideal is null-homotopic;
* `exists_map_of_top`: a cycle modulo the ideal is the top image of a cycle.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

open Gluing GradedFreeModule

section Sets

variable {m : ℕ} {R : Type*} [CommRing R]

/-- The parities of a set of rows and of its complement add up to that of all rows. -/
lemma natCast_card_compl (S : Finset (Fin m)) : ((Sᶜ.card : ℕ) : ZMod 2) = m + S.card := by
  rw [Finset.card_compl, Fintype.card_fin,
    Nat.cast_sub ((Finset.card_le_univ S).trans_eq (Fintype.card_fin m)), CharTwo.sub_eq_add]

lemma neg_one_pow_congr {i j : ℕ} (h : (i : ZMod 2) = j) : (-1 : R) ^ i = (-1) ^ j := by
  rw [neg_one_pow_eq_pow_mod_two i, neg_one_pow_eq_pow_mod_two j]
  exact congrArg _ ((ZMod.natCast_eq_natCast_iff' i j 2).1 h)

lemma neg_one_pow_mul_self (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 := by simp [← mul_pow]

lemma koszulSign_mul_compl (S : Finset (Fin m)) (i : Fin m) :
    koszulSign Sᶜ i * koszulSign S i = (koszulSign Finset.univ i : R) := by
  rw [koszulSign_eq_prod, koszulSign_eq_prod, koszulSign_eq_prod, Finset.prod_compl_mul_prod]

lemma compl_symmDiff_singleton (S : Finset (Fin m)) (i : Fin m) :
    symmDiff Sᶜ {i} = (symmDiff S {i})ᶜ := by
  ext j
  simp only [Finset.mem_symmDiff, Finset.mem_compl, Finset.mem_singleton]
  tauto

/-- The sign `(-1) ^ C(|S|, 2)` of reversing a set of rows. -/
def reverseSign (S : Finset (Fin m)) : R := (-1) ^ S.card.choose 2

lemma reverseSign_mul_self (S : Finset (Fin m)) :
    (reverseSign S : R) * reverseSign S = 1 := by
  rw [reverseSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The sign with one row changed. -/
lemma reverseSign_symmDiff (S : Finset (Fin m)) (i : Fin m) :
    (reverseSign (symmDiff S {i}) : R) =
      (if i ∈ S then -1 else 1) * (-1) ^ S.card * reverseSign S := by
  by_cases hi : i ∈ S
  · have h : symmDiff S {i} = S.erase i := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hj : j = i <;> simp [hj, hi]
    obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 :=
      ⟨_, (Nat.sub_add_cancel (Finset.card_pos.2 ⟨i, hi⟩)).symm⟩
    rw [if_pos hi, h, reverseSign, reverseSign, Finset.card_erase_of_mem hi, hk,
      Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right, pow_add, pow_add]
    have hsq := neg_one_pow_mul_self (R := R) k
    simp only [pow_one, Nat.succ_eq_add_one, Nat.reduceAdd]
    linear_combination (-((-1 : R) ^ k.choose 2)) * hsq
  · have h : symmDiff S {i} = insert i S := by
      ext j
      simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hj : j = i <;> simp [hj, hi]
    rw [if_neg hi, one_mul, h, reverseSign, reverseSign, Finset.card_insert_of_notMem hi,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

end Sets

variable {ι σ : Type} [IsEmpty ι] {m m' : ℕ}

/-- The polynomials in internal variables `ι` over those in external ones `σ`. -/
abbrev MarkPolynomial (ι σ : Type) : Type := MvPolynomial ι (MvPolynomial σ ℚ)

/-- The vectors of a Koszul factorization with `r` rows. -/
abbrev RowVector (ι σ : Type) (r : ℕ) : Type := Finset (Fin r) → MarkPolynomial ι σ

/-- The maps between them that are linear over the external variables. -/
abbrev RowMap (ι σ : Type) (m m' : ℕ) : Type :=
  RowVector ι σ m →ₗ[MvPolynomial σ ℚ] RowVector ι σ m'

/-- A map has parity `p` if it takes the vector of a set to sets of size of that parity more. -/
def HasRowParity (f : RowMap ι σ m m') (p : ZMod 2) : Prop :=
  ∀ S T, f (Pi.single S 1) T ≠ 0 → (T.card : ZMod 2) = S.card + p

/-- A map as a vector in the rows of both sides. -/
def mapVector (f : RowMap ι σ m m') : RowVector ι σ (m + m') := fun U =>
  reverseSign (leftPart U)ᶜ * f (Pi.single (leftPart U)ᶜ 1) (rightPart U)

/-- The map of a vector in the rows of both sides. -/
def ofMapVector (v : RowVector ι σ (m + m')) : RowMap ι σ m m' :=
  (LinearMap.pi fun T => ∑ S, (reverseSign S * v (joinSets (Sᶜ, T))) •
    LinearMap.proj (R := MarkPolynomial ι σ) (φ := fun _ => MarkPolynomial ι σ) S).restrictScalars
      (MvPolynomial σ ℚ)

omit [IsEmpty ι] in
lemma ofMapVector_apply (v : RowVector ι σ (m + m')) (x : RowVector ι σ m) (T : Finset (Fin m')) :
    ofMapVector v x T = ∑ S, reverseSign S * v (joinSets (Sᶜ, T)) * x S := by
  simp [ofMapVector]

omit [IsEmpty ι] in
lemma ofMapVector_single (v : RowVector ι σ (m + m')) (S : Finset (Fin m)) (T : Finset (Fin m')) :
    ofMapVector v (Pi.single S 1) T = reverseSign S * v (joinSets (Sᶜ, T)) := by
  classical
  simp [ofMapVector_apply, Pi.single_apply]

omit [IsEmpty ι] in
lemma mapVector_ofMapVector (v : RowVector ι σ (m + m')) : mapVector (ofMapVector v) = v := by
  funext U
  have h := joinSets.right_inv U
  change joinSets (leftPart U, rightPart U) = U at h
  rw [mapVector, ofMapVector_single, compl_compl, h, ← mul_assoc, reverseSign_mul_self, one_mul]

/-- Without internal variables a map is linear over all polynomials. -/
lemma apply_single (f : RowMap ι σ m m') (S : Finset (Fin m)) (r : MarkPolynomial ι σ)
    (T : Finset (Fin m')) :
    f (Pi.single S r) T = r * f (Pi.single S 1) T := by
  obtain ⟨c, rfl⟩ := MvPolynomial.C_surjective ι r
  rw [← MvPolynomial.smul_eq_C_mul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul',
    MvPolynomial.smul_eq_C_mul, mul_one]

lemma ofMapVector_mapVector (f : RowMap ι σ m m') : ofMapVector (mapVector f) = f := by
  classical
  refine LinearMap.ext fun x => funext fun T => ?_
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
  rw [ofMapVector_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [apply_single f S (x S), mapVector, leftPart_joinSets, rightPart_joinSets, compl_compl,
    ← mul_assoc, reverseSign_mul_self, one_mul, mul_comm]

lemma mapVector_injective : Function.Injective (mapVector (ι := ι) (σ := σ) (m := m) (m' := m')) :=
  Function.LeftInverse.injective ofMapVector_mapVector

section Columns

variable (a b : Fin m → MarkPolynomial ι σ) (a' b' : Fin m' → MarkPolynomial ι σ)

/-- The first column of the rows of both sides. -/
def mapFirst : Fin (m + m') → MarkPolynomial ι σ :=
  Fin.append (fun i => (koszulSign Finset.univ i : MarkPolynomial ι σ) * a i) a'

/-- The second column of the rows of both sides. -/
def mapSecond : Fin (m + m') → MarkPolynomial ι σ :=
  Fin.append (fun i => -(koszulSign Finset.univ i : MarkPolynomial ι σ) * b i) b'

omit [IsEmpty ι] in
lemma sum_mapFirst_mul_mapSecond (hw : ∑ i, a i * b i = ∑ i, a' i * b' i) :
    ∑ r, mapFirst a a' r * mapSecond b b' r = 0 := by
  simp only [mapFirst, mapSecond, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  rw [Finset.sum_congr rfl fun i _ => show (koszulSign Finset.univ i : MarkPolynomial ι σ) * a i *
      (-(koszulSign Finset.univ i : MarkPolynomial ι σ) * b i) = -(a i * b i) by
    linear_combination (-(a i * b i)) * koszulSign_mul_self (R := MarkPolynomial ι σ) Finset.univ i,
    Finset.sum_neg_distrib, hw, neg_add_cancel]

/-- The Koszul differential over the external variables. -/
abbrev externalDifferential {r : ℕ} (a b : Fin r → MarkPolynomial ι σ) :
    RowMap ι σ r r :=
  externalMap (koszulDifferential a b)

omit [IsEmpty ι] in
lemma koszulDifferential_single (S : Finset (Fin m)) :
    koszulDifferential a b (Pi.single S 1) =
      ∑ i, Pi.single (symmDiff S {i}) (koszulSign S i * if i ∈ S then b i else a i) := by
  classical
  funext T
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [koszulTerm_single, Pi.single_apply]
  by_cases h : symmDiff T {i} = S
  · subst h
    rw [if_pos rfl, if_pos (symmDiff_symmDiff_cancel_right _ _).symm, koszulSign_symmDiff,
      if_neg (lt_irrefl i), one_mul]
    by_cases hi : i ∈ T <;> simp [hi, Finset.mem_symmDiff]
  · rw [if_neg h, if_neg fun h' => h (by rw [h', symmDiff_symmDiff_cancel_right])]

/-- `d' f ∓ f d` is the differential of the vector of `f`. -/
theorem koszulDifferential_mapVector {f : RowMap ι σ m m'} {p : ZMod 2}
    (hf : HasRowParity f p) :
    koszulDifferential (mapFirst a a') (mapSecond b b') (mapVector f) =
      mapVector (externalDifferential a' b' ∘ₗ f -
        (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b)) := by
  classical
  funext U
  set S := (leftPart U)ᶜ with hS
  set T := rightPart U with hT
  have hL : leftPart U = Sᶜ := (compl_compl _).symm
  have hright : ∀ j, koszulTerm (mapFirst a a') (mapSecond b b') (Fin.natAdd m j) (mapVector f) U =
      reverseSign S * koszulTerm a' b' j (f (Pi.single S 1)) T := by
    intro j
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, mapVector, mapFirst, mapSecond,
      Fin.append_right, leftPart_symmDiff_natAdd, rightPart_symmDiff_natAdd, ← hS, ← hT,
      show (koszulSign U (Fin.natAdd m j) : MarkPolynomial ι σ) = koszulSign T j by
        rw [koszulSign, koszulSign, card_filter_natAdd_lt, hT],
      show (Fin.natAdd m j ∈ U ↔ j ∈ T) from mem_rightPart.symm]
    ring
  have hleft : ∀ i, koszulTerm (mapFirst a a') (mapSecond b b') (Fin.castAdd m' i) (mapVector f) U =
      -((-1) ^ p.val * (reverseSign S * ((koszulSign S i * if i ∈ S then b i else a i) *
        f (Pi.single (symmDiff S {i}) 1) T))) := by
    intro i
    have hsign : (koszulSign U (Fin.castAdd m' i) : MarkPolynomial ι σ) =
        koszulSign Sᶜ i * (-1) ^ T.card := by
      rw [koszulSign, koszulSign, card_filter_castAdd_lt, pow_add, hL, hT]
    have hmem : Fin.castAdd m' i ∈ U ↔ i ∉ S := by rw [← mem_leftPart, hL, Finset.mem_compl]
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, mapVector, mapFirst, mapSecond,
      Fin.append_left, leftPart_symmDiff_castAdd, rightPart_symmDiff_castAdd, hsign, hmem, ← hT,
      hL, compl_symmDiff_singleton, compl_compl, reverseSign_symmDiff]
    by_cases h0 : f (Pi.single (symmDiff S {i}) 1) T = 0
    · simp [h0]
    · have hpar : ((-1 : MarkPolynomial ι σ) ^ T.card) = (-1) ^ (S.card + p.val + 1) :=
        neg_one_pow_congr (by
        rw [hf _ _ h0, card_symmDiff_singleton]
        push_cast
        rw [ZMod.natCast_zmod_val]
        ring)
      rw [hpar, pow_succ, pow_add]
      have hsq := neg_one_pow_mul_self (R := MarkPolynomial ι σ) S.card
      have huniv := koszulSign_mul_compl (R := MarkPolynomial ι σ) S i
      have hc := koszulSign_mul_self (R := MarkPolynomial ι σ) Sᶜ i
      by_cases hi : i ∈ S
      · simp only [hi, not_true, if_false, if_true]
        linear_combination (-((-1) ^ p.val * reverseSign S * b i *
          f (Pi.single (symmDiff S {i}) 1) T * koszulSign Sᶜ i * koszulSign Finset.univ i)) * hsq +
          ((-1) ^ p.val * reverseSign S * b i * f (Pi.single (symmDiff S {i}) 1) T *
            koszulSign Sᶜ i) * huniv -
          ((-1) ^ p.val * reverseSign S * b i * f (Pi.single (symmDiff S {i}) 1) T *
            koszulSign S i) * hc
      · simp only [hi, not_false_iff, if_false, if_true]
        linear_combination (-((-1) ^ p.val * reverseSign S * a i *
          f (Pi.single (symmDiff S {i}) 1) T * koszulSign Sᶜ i * koszulSign Finset.univ i)) * hsq +
          ((-1) ^ p.val * reverseSign S * a i * f (Pi.single (symmDiff S {i}) 1) T *
            koszulSign Sᶜ i) * huniv -
          ((-1) ^ p.val * reverseSign S * a i * f (Pi.single (symmDiff S {i}) 1) T *
            koszulSign S i) * hc
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, Fin.sum_univ_add,
    Finset.sum_congr rfl fun i _ => hleft i, Finset.sum_congr rfl fun j _ => hright j,
    ← Finset.mul_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hd' : ∑ j, koszulTerm a' b' j (f (Pi.single S 1)) T =
      externalDifferential a' b' (f (Pi.single S 1)) T := by
    show _ = koszulDifferential a' b' _ T
    rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  have hd : ∑ i, ((koszulSign S i * if i ∈ S then b i else a i) *
      f (Pi.single (symmDiff S {i}) 1) T) = f (externalDifferential a b (Pi.single S 1)) T := by
    show _ = f (koszulDifferential a b (Pi.single S 1)) T
    rw [koszulDifferential_single, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (apply_single f _ _ T).symm
  rw [hd, hd']
  simp only [mapVector, ← hS, ← hT, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.sub_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_pow,
    map_neg, map_one]
  ring

omit [IsEmpty ι] in
lemma isRegularColumn_mapSecond (hreg : IsRegularColumn b) :
    IsRegularColumn (mapSecond b b' ∘ Fin.castAdd m') :=
  hreg.of_unit fun i => ⟨⟨-(koszulSign Finset.univ i : MarkPolynomial ι σ),
    -(koszulSign Finset.univ i : MarkPolynomial ι σ),
    by linear_combination koszulSign_mul_self (R := MarkPolynomial ι σ) Finset.univ i,
    by linear_combination koszulSign_mul_self (R := MarkPolynomial ι σ) Finset.univ i⟩,
    by simp [mapSecond]⟩

omit [IsEmpty ι] in
lemma span_mapSecond : Ideal.span (Set.range (mapSecond b b' ∘ Fin.castAdd m')) =
    Ideal.span (Set.range b) := by
  apply le_antisymm <;> rw [Ideal.span_le] <;> rintro _ ⟨i, rfl⟩
  · rw [Function.comp_apply, mapSecond, Fin.append_left, SetLike.mem_coe]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [SetLike.mem_coe, show b i = -(koszulSign Finset.univ i : MarkPolynomial ι σ) *
      (mapSecond b b' ∘ Fin.castAdd m') i by
        simp only [Function.comp_apply, mapSecond, Fin.append_left]
        linear_combination -(b i) * koszulSign_mul_self (R := MarkPolynomial ι σ) Finset.univ i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)

variable {a b a' b'} (hreg : IsRegularColumn b) (hw : ∑ i, a i * b i = ∑ i, a' i * b' i)
  {p : ZMod 2}

include hreg hw in
omit [IsEmpty ι] in
/-- A vector of parity `q` that is a cycle and in the ideal at the top is the image of one of the
other parity that is in the ideal at the top. -/
lemma exists_boundary_parity (q : ZMod 2) (v : RowVector ι σ (m + m'))
    (hv : koszulDifferential (mapFirst a a') (mapSecond b b') v = 0)
    (hpar : ∀ U, v U ≠ 0 → (U.card : ZMod 2) = q)
    (htop : ∀ T, v (joinSets (∅, T)) ∈ Ideal.span (Set.range b)) :
    ∃ u : RowVector ι σ (m + m'), (∀ U, u U ≠ 0 → (U.card : ZMod 2) = q + 1) ∧
      (∀ T, u (joinSets (∅, T)) ∈ Ideal.span (Set.range b)) ∧
      koszulDifferential (mapFirst a a') (mapSecond b b') u = v := by
  classical
  set J := Ideal.span (Set.range b)
  let φ : MarkPolynomial ι σ →ₗ[ℚ] MarkPolynomial ι σ ⧸ J := (Ideal.Quotient.mkₐ ℚ J).toLinearMap
  have hφ : ∀ x, φ x = 0 ↔ x ∈ J := fun x => Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨u, hu, hdu⟩ := exists_boundary_of_regular_rows (e := Fin.castAdd m')
    (Fin.castAdd_injective m m') (isRegularColumn_mapSecond b b' hreg)
    (sum_mapFirst_mul_mapSecond a b a' b' hw) φ
    (fun x => by rw [hφ, span_mapSecond]) v hv fun U hU => by
      have h := joinSets.right_inv U
      change joinSets (leftPart U, rightPart U) = U at h
      rw [Finset.eq_empty_of_forall_notMem fun i hi => hU i (mem_leftPart.1 hi)] at h
      rw [hφ, ← h]
      exact htop _
  refine ⟨fun U => if (U.card : ZMod 2) = q + 1 then u U else 0, fun U h => ?_, fun T => ?_,
    funext fun U => ?_⟩
  · by_contra hne
    exact h (if_neg hne)
  · dsimp only
    split
    · refine (hφ _).1 (hu _ fun i hi => ?_)
      have := mem_leftPart.2 hi
      rw [leftPart_joinSets] at this
      exact absurd this (Finset.notMem_empty i)
    · exact zero_mem _
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, card_symmDiff_singleton]
  by_cases hU : (U.card : ZMod 2) = q
  · simp only [hU, if_pos]
    conv_rhs => rw [← hdu, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply]
    rfl
  · rw [Finset.sum_eq_zero fun i _ => by rw [if_neg fun h => hU (add_right_cancel h), mul_zero]]
    exact (not_not.1 (mt (hpar U) hU)).symm

omit [IsEmpty ι] in
lemma parity_mapVector {f : RowMap ι σ m m'} (hf : HasRowParity f p) (U : Finset (Fin (m + m')))
    (h : mapVector f U ≠ 0) : (U.card : ZMod 2) = m + p := by
  have h' := hf _ _ (right_ne_zero_of_mul h)
  have hU := joinSets.right_inv U
  change joinSets (leftPart U, rightPart U) = U at hU
  rw [← hU, card_joinSets, Nat.cast_add, h', natCast_card_compl]
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination ((leftPart U).card : ZMod 2) * h2

omit [IsEmpty ι] in
lemma hasRowParity_ofMapVector {v : RowVector ι σ (m + m')} {q : ZMod 2}
    (hv : ∀ U, v U ≠ 0 → (U.card : ZMod 2) = m + q) : HasRowParity (ofMapVector v) q := by
  intro S T h
  rw [ofMapVector_single] at h
  have h' := hv _ (right_ne_zero_of_mul h)
  rw [card_joinSets, Nat.cast_add, natCast_card_compl] at h'
  have h2 : (2 : ZMod 2) = 0 := by decide
  linear_combination h' + (-(S.card : ZMod 2)) * h2

omit [IsEmpty ι] in
lemma mapVector_joinSets_empty (f : RowMap ι σ m m') (T : Finset (Fin m')) :
    mapVector f (joinSets (∅, T)) =
      reverseSign (Finset.univ : Finset (Fin m)) * f (Pi.single Finset.univ 1) T := by
  rw [mapVector, leftPart_joinSets, rightPart_joinSets, Finset.compl_empty]

include hreg hw in
/-- A cycle whose image of the top vector lies in the ideal of the column is null-homotopic. -/
theorem exists_homotopy_of_top {f : RowMap ι σ m m'} (hf : HasRowParity f p)
    (hc : externalDifferential a' b' ∘ₗ f =
      (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b))
    (htop : ∀ T, f (Pi.single Finset.univ 1) T ∈ Ideal.span (Set.range b)) :
    ∃ h : RowMap ι σ m m',
      f = externalDifferential a' b' ∘ₗ h +
        (-1 : MvPolynomial σ ℚ) ^ p.val • (h ∘ₗ externalDifferential a b) := by
  have hzero : koszulDifferential (mapFirst a a') (mapSecond b b') (mapVector f) = 0 := by
    rw [koszulDifferential_mapVector a b a' b' hf, hc]
    funext U
    simp only [mapVector, LinearMap.sub_apply, Pi.sub_apply, Pi.zero_apply]
    ring
  obtain ⟨u, hu, -, hdu⟩ := exists_boundary_parity hreg hw (m + p) (mapVector f) hzero
    (parity_mapVector hf) fun T => by
      rw [mapVector_joinSets_empty]
      exact Ideal.mul_mem_left _ _ (htop T)
  have hh : HasRowParity (ofMapVector u) (p + 1) :=
    hasRowParity_ofMapVector fun U h => (hu U h).trans (add_assoc _ _ _)
  refine ⟨ofMapVector u, mapVector_injective ?_⟩
  conv_lhs => rw [← hdu, ← mapVector_ofMapVector u, koszulDifferential_mapVector a b a' b' hh]
  congr 1
  have hz : ∀ q : ZMod 2, q = 0 ∧ (q + 1).val = 1 ∧ q.val = 0 ∨
      q = 1 ∧ (q + 1).val = 0 ∧ q.val = 1 := by decide
  refine LinearMap.ext fun x => funext fun T => ?_
  rcases hz p with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩ <;>
    simp only [h1, h2, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_neg, map_one,
      pow_zero, pow_one] <;>
    ring

include hreg hw in
/-- A cycle modulo the ideal of the column is the image of the top vector by a cycle. -/
theorem exists_map_of_top (v : RowVector ι σ m') (hv : ∀ T, v T ≠ 0 → (T.card : ZMod 2) = m + p)
    (hd : ∀ T, koszulDifferential a' b' v T ∈ Ideal.span (Set.range b)) :
    ∃ f : RowMap ι σ m m', HasRowParity f p ∧
      externalDifferential a' b' ∘ₗ f =
        (-1 : MvPolynomial σ ℚ) ^ p.val • (f ∘ₗ externalDifferential a b) ∧
      ∀ T, f (Pi.single Finset.univ 1) T - v T ∈ Ideal.span (Set.range b) := by
  classical
  let g : RowMap ι σ m m' :=
    ((LinearMap.proj (R := MarkPolynomial ι σ) (φ := fun _ => MarkPolynomial ι σ)
      Finset.univ).smulRight v).restrictScalars (MvPolynomial σ ℚ)
  have hg : ∀ x T, g x T = x Finset.univ * v T := fun x T => rfl
  have hgp : HasRowParity g p := fun S T h => by
    rw [hg] at h
    obtain rfl : S = Finset.univ := by
      by_contra hS
      exact h (by rw [Pi.single_eq_of_ne (Ne.symm hS), zero_mul])
    rw [Finset.card_univ, Fintype.card_fin, hv T (right_ne_zero_of_mul h)]
  set D := externalDifferential a' b' ∘ₗ g -
    (-1 : MvPolynomial σ ℚ) ^ p.val • (g ∘ₗ externalDifferential a b)
  have hDv := koszulDifferential_mapVector a b a' b' hgp
  obtain ⟨u, hu, hutop, hdu⟩ := exists_boundary_parity hreg hw (m + p + 1) (mapVector D)
    (by rw [← hDv, koszulDifferential_sq, sum_mapFirst_mul_mapSecond a b a' b' hw, zero_smul])
    (fun U h => by
      rw [← hDv, koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply] at h
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
      have := parity_mapVector hgp _ (right_ne_zero_of_mul hi)
      rw [card_symmDiff_singleton] at this
      rw [← this, add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero])
    fun T => by
      have h0 : g (externalDifferential a b (Pi.single Finset.univ 1)) T = 0 := by
        rw [hg, show externalDifferential a b (Pi.single Finset.univ 1) Finset.univ =
          koszulDifferential a b (Pi.single Finset.univ 1) Finset.univ from rfl,
          koszulDifferential_single, Finset.sum_apply, Finset.sum_eq_zero, zero_mul]
        intro i _
        rw [Pi.single_eq_of_ne]
        intro h
        have := h ▸ Finset.mem_univ i
        simp [Finset.mem_symmDiff] at this
      have h1 : g (Pi.single Finset.univ 1) = v := funext fun T => by rw [hg]; simp
      rw [mapVector_joinSets_empty]
      refine Ideal.mul_mem_left _ _ ?_
      simp only [D, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Pi.sub_apply,
        Pi.smul_apply, h0, smul_zero, sub_zero, h1]
      exact hd T
  have huh : HasRowParity (ofMapVector u) p := hasRowParity_ofMapVector fun U h =>
    (hu U h).trans (by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 from by decide, add_zero])
  have hfp : HasRowParity (g - ofMapVector u) p := fun S T h => by
    by_cases h' : g (Pi.single S 1) T = 0
    · exact huh S T fun h'' => h (by simp [h', h''])
    · exact hgp S T h'
  refine ⟨g - ofMapVector u, hfp, sub_eq_zero.1 (mapVector_injective ?_), fun T => ?_⟩
  · have hsub : mapVector (g - ofMapVector u) = mapVector g - u := by
      funext U
      conv_rhs => rw [← mapVector_ofMapVector u]
      simp [mapVector, mul_sub]
    rw [← koszulDifferential_mapVector a b a' b' hfp, hsub, map_sub, hdu, hDv, sub_self]
    funext U
    simp [mapVector]
  · rw [LinearMap.sub_apply, Pi.sub_apply, hg, Pi.single_eq_same, one_mul, sub_sub_cancel_left,
      ofMapVector_single, Finset.compl_univ]
    exact neg_mem (Ideal.mul_mem_left _ _ (hutop T))

end Columns

end Canon.LinkHomology.KhovanovRozansky

end
