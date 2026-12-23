import Canon.Algebra.Vertex.Rational
import Canon.Lemmas.Vertex.BosonFock
import Mathlib.Algebra.Field.NegOnePow

/-!
# The chiral algebra of a free boson

The Fock space of momentum zero is a chiral algebra of central charge one: its fields are generated
by the current, and its conformal vector is half the square of the first oscillator.
-/

open MvPolynomial VertexOperator VertexOperator.Local

noncomputable section

/-- A linear map to mutually local fields which takes the vectors `a₍ᵣ₎ b` to the products of the
fields satisfies the Borcherds identity. -/
theorem VertexOperator.Local.borcherdsIdentity {V M : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] {Y : V →ₗ[ℂ] VertexOperator ℂ V}
    {YM : V →ₗ[ℂ] VertexOperator ℂ M} (hlocal : ∀ a b, IsLocal (YM a) (YM b))
    (hprod : ∀ a b r, YM (ncoeff (Y a) r b) = product (YM a) (YM b) r) :
    BorcherdsIdentity Y YM := by
  intro a b v m n r
  have hc : ∀ (m : ℤ) (j : ℕ), Ring.choose (m : ℂ) j = (Ring.choose m j : ℤ) := fun m j =>
    (Ring.map_choose (Int.castRingHom ℂ) m j).symm
  have h := (hlocal a b).borcherds m n r v
  simp only [← hprod, ← Int.cast_smul_eq_zsmul ℂ] at h
  simp only [hc]
  rw [h, commutatorExpansion_apply]
  obtain ⟨N, hN⟩ := isBounded_comp (YM a) (YM b) v
  obtain ⟨N', hN'⟩ := isBounded_comp (YM b) (YM a) v
  dsimp only at hN hN'
  have hM : N ≤ n + (max (N - n) (N' - m)).toNat := by omega
  have hM' : N' ≤ m + (max (N - n) (N' - m)).toNat := by omega
  rw [expansion_eq_sum hN r m n hM, expansion_eq_sum hN' r n m hM',
    finsum_eq_finsetSum_of_support_subset (s := Finset.range (max (N - n) (N' - m)).toNat) _
      fun j hj => ?_, Finset.smul_sum, ← Finset.sum_sub_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_negOnePow ℂ r]
    simp only [← Int.cast_smul_eq_zsmul ℂ]
    push_cast
    module
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hjM
    refine hj ?_
    dsimp only
    rw [hN _ _ (by omega), hN' _ _ (by omega), smul_zero, sub_zero, smul_zero]

namespace BosonFock

/-- The derivation that takes `α₋ₙ` to `n α₋ₙ₋₁`. -/
def translation : Derivation ℂ Fock Fock := mkDerivation ℂ fun i => ((i : ℂ) + 1) • X (i + 1)

theorem translation_mul_X (f : Fock) (i : ℕ) :
    translation (f * X i) = translation f * X i + ((i : ℂ) + 1) • (f * X (i + 1)) := by
  rw [Derivation.leibniz, translation, mkDerivation_X, smul_eq_mul, smul_eq_mul, mul_smul_comm,
    mul_comm (X i), add_comm]

theorem translation_pderiv (i : ℕ) (f : Fock) :
    translation (pderiv i f) = pderiv i (translation f) - (i : ℂ) • pderiv (i - 1) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    simp only [map_add, hf, hg, smul_add]
    abel
  | mul_X f k hf =>
    have h : ((k : ℂ) + 1) • (if i = k + 1 then f else 0) =
        (i : ℂ) • (if i - 1 = k then f else 0) := by
      rcases i.eq_zero_or_pos with rfl | hi
      · simp
      · by_cases h : i = k + 1
        · rw [if_pos h, if_pos (by omega), h]
          push_cast
          rfl
        · rw [if_neg h, if_neg (by omega), smul_zero, smul_zero]
    have h' : translation (if i = k then f else 0) = if i = k then translation f else 0 := by
      split_ifs
      · rfl
      · exact map_zero _
    rw [pderiv_mul_X, map_add, translation_mul_X, hf, translation_mul_X, map_add, pderiv_mul_X,
      Derivation.map_smul, pderiv_mul_X, pderiv_mul_X, smul_add, smul_add, h, h', sub_mul,
      smul_mul_assoc]
    abel

theorem translation_mode (n : ℤ) (f : Fock) :
    translation (mode 0 n f) = mode 0 n (translation f) - n • mode 0 (n - 1) f := by
  rw [← Int.cast_smul_eq_zsmul ℂ]
  induction n using int_cases with
  | hneg k =>
    rw [mode_neg, mode_neg, show -(k : ℤ) - 1 - 1 = -(k + 1 : ℕ) - 1 by push_cast; ring, mode_neg,
      translation_mul_X]
    push_cast
    module
  | h0 =>
    rw [mode_zero, mode_zero, zero_smul, zero_smul, map_zero, Int.cast_zero, zero_smul, sub_zero]
  | hpos k =>
    rw [mode_pos, mode_pos, Derivation.map_smul, translation_pderiv, smul_sub, add_sub_cancel_right]
    congr 1
    push_cast
    congr 1
    cases k with
    | zero => rw [Nat.cast_zero, Nat.cast_zero, zero_smul, mode_zero, zero_smul]
    | succ k =>
      push_cast
      rw [mode_pos]

theorem mode_one_of_nonneg {n : ℤ} (hn : 0 ≤ n) : mode 0 n 1 = 0 := by
  induction n using int_cases with
  | hneg k => omega
  | h0 => rw [mode_zero, zero_smul]
  | hpos k => rw [mode_pos, pderiv_one, smul_zero]

theorem mode_neg_one_one : mode 0 (-1) 1 = X 0 := by
  have h := mode_neg 0 0 1
  rwa [one_mul, Nat.cast_zero, neg_zero, zero_sub] at h

theorem current_mem_localFields :
    {current 0} ⊆ (localFields (1 : Fock) translation.toLinearMap {current 0} : Set _) := by
  rintro _ rfl
  refine ⟨fun n hn => ?_, fun n v => ?_, ?_⟩
  · rw [ncoeff_current, mode_one_of_nonneg hn]
  · rw [ncoeff_current, ncoeff_current]
    exact translation_mode n v
  · rintro _ rfl
    exact isLocal_current 0

/-- The modes generate the Fock space from the vacuum. -/
theorem eq_top_of_mode_mem (p : ℂ) {W : Submodule ℂ Fock} (h1 : 1 ∈ W)
    (hW : ∀ n, ∀ v ∈ W, mode p n v ∈ W) : W = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun f => ?_
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [← mul_one (C a), ← smul_eq_C_mul]
    exact W.smul_mem a h1
  | add f g hf hg => exact W.add_mem hf hg
  | mul_X f k hf =>
    rw [← mode_neg p]
    exact hW _ _ hf

theorem exists_stateField : ∃ Y : Fock →ₗ[ℂ] VertexOperator ℂ Fock,
    Y 1 = identity ℂ Fock ∧ Y (X 0) = current 0 ∧ (∀ a, ncoeff (Y a) (-1) 1 = a) ∧
      (∀ a, Y a ∈ localFields 1 translation.toLinearMap (Set.range Y)) ∧
      ∀ a b r, Y (ncoeff (Y a) r b) = product (Y a) (Y b) r := by
  obtain ⟨Y, h₁, h₂, h₃⟩ := Local.exists_stateField (vac := (1 : Fock))
    (T := translation.toLinearMap) (by simp) current_mem_localFields fun W h1 hW =>
      eq_top_of_mode_mem 0 h1 fun n v hv => by
        have h := hW _ rfl n v hv
        rwa [ncoeff_current] at h
  have h := h₂ _ rfl
  rw [ncoeff_current, mode_neg_one_one] at h
  exact ⟨Y, h₁, h, h₃⟩

/-- The field of a vector of the Fock space. -/
def stateField : Fock →ₗ[ℂ] VertexOperator ℂ Fock := exists_stateField.choose

theorem stateField_one : stateField 1 = identity ℂ Fock := exists_stateField.choose_spec.1

theorem stateField_X_zero : stateField (X 0) = current 0 := exists_stateField.choose_spec.2.1

theorem ncoeff_stateField_neg_one_one (a : Fock) : ncoeff (stateField a) (-1) 1 = a :=
  exists_stateField.choose_spec.2.2.1 a

theorem stateField_mem_localFields (a : Fock) :
    stateField a ∈ localFields 1 translation.toLinearMap (Set.range stateField) :=
  exists_stateField.choose_spec.2.2.2.1 a

theorem stateField_ncoeff (a b : Fock) (r : ℤ) :
    stateField (ncoeff (stateField a) r b) = product (stateField a) (stateField b) r :=
  exists_stateField.choose_spec.2.2.2.2 a b r

theorem isLocal_stateField (a b : Fock) : IsLocal (stateField a) (stateField b) :=
  (stateField_mem_localFields a).2.2 _ ⟨b, rfl⟩

theorem ncoeff_stateField_translation (a : Fock) (n : ℤ) :
    ncoeff (stateField (translation a)) n = -n • ncoeff (stateField a) (n - 1) := by
  have h : translation (ncoeff (stateField a) (-1) 1) =
      ncoeff (stateField a) (-1) (translation 1) - (-1 : ℤ) • ncoeff (stateField a) (-1 - 1) 1 :=
    (stateField_mem_localFields a).2.1 (-1) 1
  rw [ncoeff_stateField_neg_one_one, Derivation.map_one_eq_zero, map_zero, zero_sub, neg_smul,
    one_smul, neg_neg] at h
  rw [h, stateField_ncoeff, stateField_one]
  exact ncoeff_product_identity _ n

/-- The conformal vector, half the square of the first oscillator. -/
def conformalVector : Fock := (2⁻¹ : ℂ) • (X 0 * X 0)

theorem conformalVector_eq :
    conformalVector = (2⁻¹ : ℂ) • mode 0 (-1) (mode 0 (-1) 1) := by
  have h := mode_neg 0 0 (X 0)
  rw [Nat.cast_zero, neg_zero, zero_sub] at h
  rw [mode_neg_one_one, h, conformalVector]

theorem mode_conformalVector (n : ℕ) :
    mode 0 n conformalVector = if n = 1 then X 0 else 0 := by
  cases n with
  | zero => rw [Nat.cast_zero, mode_zero, zero_smul, if_neg zero_ne_one]
  | succ k =>
    push_cast
    rw [mode_pos, conformalVector, Derivation.map_smul, pderiv_mul_X]
    by_cases hk : k = 0
    · subst hk
      rw [pderiv_X_self, if_pos rfl, one_mul, Nat.cast_zero]
      module
    · rw [pderiv_X_of_ne (Ne.symm hk), if_neg hk, zero_mul, add_zero, smul_zero, smul_zero]

/-- The modes of the conformal vector move those of the current. -/
theorem ncoeff_conformalVector_mode (m n : ℤ) (v : Fock) :
    ncoeff (stateField conformalVector) m (mode 0 n v) =
      mode 0 n (ncoeff (stateField conformalVector) m v) - n • mode 0 (m + n - 1) v := by
  have h := (isLocal_stateField (X 0) conformalVector).borcherds n m 0 v
  simp only [← stateField_ncoeff, zero_add, commutatorExpansion_zero] at h
  rw [stateField_X_zero] at h
  simp only [ncoeff_current, mode_conformalVector] at h
  rw [finsum_eq_single _ 1 fun j hj => by
      rw [if_neg hj, map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero],
    if_pos rfl, stateField_X_zero, ncoeff_current, Ring.choose_one_right, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, add_comm n m, Nat.cast_one] at h
  rw [h, sub_sub_cancel]

theorem ncoeff_conformalVector_one {n : ℤ} (hn : 0 ≤ n) :
    ncoeff (stateField conformalVector) n 1 = 0 :=
  (stateField_mem_localFields conformalVector).1 n hn

/-- The mode `L₋₁` is the translation. -/
theorem ncoeff_conformalVector_zero (a : Fock) :
    ncoeff (stateField conformalVector) 0 a = translation a := by
  have h := eq_top_of_mode_mem 0
    (W := LinearMap.eqLocus (ncoeff (stateField conformalVector) 0) translation.toLinearMap)
    ((ncoeff_conformalVector_one le_rfl).trans translation.map_one_eq_zero.symm) fun n v hv => by
      rw [LinearMap.mem_eqLocus] at hv ⊢
      rw [ncoeff_conformalVector_mode, hv, zero_add]
      exact (translation_mode n v).symm
  exact LinearMap.congr_fun (LinearMap.eqLocus_eq_top.1 h) a

/-- The products of the conformal vector with itself. -/
theorem ncoeff_conformalVector_self {n : ℤ} (hn : 0 ≤ n) :
    ncoeff (stateField conformalVector) n conformalVector =
      (2⁻¹ : ℂ) • (mode 0 (-1) (mode 0 (n - 2) 1) + mode 0 (n - 2) (mode 0 (-1) 1)) := by
  have h := congrArg (ncoeff (stateField conformalVector) n) conformalVector_eq
  rw [map_smul, ncoeff_conformalVector_mode, ncoeff_conformalVector_mode,
    ncoeff_conformalVector_one hn, map_zero, zero_sub, neg_smul, neg_neg, one_smul, neg_smul,
    sub_neg_eq_add, one_smul, show n + -1 - 1 = n - 2 by ring] at h
  exact h

/-- The mode `L₀` grades the Fock space by the weights, which are natural numbers. -/
theorem iSup_eigenspace_conformalVector :
    ⨆ k : ℕ, Module.End.eigenspace (ncoeff (stateField conformalVector) 1) (k : ℂ) = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun f => ?_
  induction f using MvPolynomial.induction_on with
  | C a =>
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [Module.End.mem_eigenspace_iff, ← mul_one (C a), ← smul_eq_C_mul, map_smul,
      ncoeff_conformalVector_one zero_le_one, smul_zero, Nat.cast_zero, zero_smul]
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | mul_X f i hf =>
    have h : (⨆ k : ℕ, Module.End.eigenspace (ncoeff (stateField conformalVector) 1) (k : ℂ)) ≤
        Submodule.comap (mode 0 (-i - 1)) (⨆ k : ℕ,
          Module.End.eigenspace (ncoeff (stateField conformalVector) 1) (k : ℂ)) :=
      iSup_le fun k v hv => by
        refine Submodule.mem_iSup_of_mem (k + i + 1) ?_
        rw [Module.End.mem_eigenspace_iff] at hv ⊢
        rw [ncoeff_conformalVector_mode, hv, map_smul, ← Int.cast_smul_eq_zsmul ℂ,
          show 1 + (-(i : ℤ) - 1) - 1 = -i - 1 by ring, ← sub_smul]
        congr 1
        push_cast
        ring
    rw [← mode_neg 0]
    exact h hf

/-- The chiral algebra of one free boson, of central charge one. -/
def chiralAlgebra : ChiralAlgebra Fock where
  vacuum := 1
  field := stateField
  conformalVector := conformalVector
  centralCharge := 1
  vacuum_ne_zero := one_ne_zero
  ncoeff_field_vacuum n := by rw [stateField_one, ncoeff_identity]
  ncoeff_neg_one_vacuum := ncoeff_stateField_neg_one_one
  ncoeff_vacuum_of_nonneg a := (stateField_mem_localFields a).1
  borcherds := borcherdsIdentity isLocal_stateField stateField_ncoeff
  ncoeff_one_conformalVector := by
    rw [ncoeff_conformalVector_self zero_le_one, show (1 : ℤ) - 2 = -1 by norm_num, ← two_smul ℂ,
      smul_comm, ← conformalVector_eq]
  ncoeff_two_conformalVector := by
    rw [ncoeff_conformalVector_self zero_le_two, sub_self, mode_zero, mode_zero, zero_smul,
      zero_smul, map_zero, add_zero, smul_zero]
  ncoeff_three_conformalVector := by
    rw [ncoeff_conformalVector_self (by norm_num), mode_one_of_nonneg (by norm_num), map_zero,
      mode_neg_one_one, zero_add, show (3 : ℤ) - 2 = (0 : ℕ) + 1 by norm_num, mode_pos,
      pderiv_X_self, Nat.cast_zero, zero_add, one_smul, one_div]
  ncoeff_conformalVector_of_four_le j hj := by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k + 4 := ⟨(j - 4).toNat, by omega⟩
    rw [ncoeff_conformalVector_self (by omega), mode_one_of_nonneg (by omega), map_zero, zero_add,
      mode_neg_one_one, show (k : ℤ) + 4 - 2 = (k + 1 : ℕ) + 1 by push_cast; ring, mode_pos,
      pderiv_X_of_ne (by omega), smul_zero, smul_zero]
  translation a n := by
    rw [ncoeff_conformalVector_zero, ncoeff_stateField_translation, ← Int.cast_smul_eq_zsmul ℂ,
      Int.cast_neg]
  iSup_eigenspace := iSup_eigenspace_conformalVector

/-- A nonzero subspace stable under the modes contains the vacuum. -/
theorem one_mem_of_mode_mem (p : ℂ) {N : Submodule ℂ Fock} (hN : ∀ n, ∀ v ∈ N, mode p n v ∈ N)
    {f : Fock} (hf : f ∈ N) (hf0 : f ≠ 0) : 1 ∈ N := by
  induction hd : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    by_cases h : ∀ i, pderiv i f = 0
    · have hC : f = C (coeff 0 f) := by
        ext s
        rw [coeff_C]
        split_ifs with hs
        · rw [hs]
        · obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (Ne.symm hs)
          have h1 := coeff_pderiv (i := i) f (s - Finsupp.single i 1)
          rw [h i, coeff_zero, tsub_add_cancel_of_le (Finsupp.single_le_iff.2
            (Nat.one_le_iff_ne_zero.2 hi)), eq_comm] at h1
          exact (mul_eq_zero.1 h1).resolve_right (Nat.cast_add_one_ne_zero _)
      have h0 : coeff 0 f ≠ 0 := fun h0 => hf0 (by rw [hC, h0, C_0])
      have h1 := N.smul_mem (coeff 0 f)⁻¹ hf
      rwa [hC, coeff_C, if_pos rfl, smul_eq_C_mul, ← C_mul, inv_mul_cancel₀ h0, C_1] at h1
    · push Not at h
      obtain ⟨i, hi⟩ := h
      have hlt : ∀ s ∈ (pderiv i f).support, (s.sum fun _ e => e) < f.totalDegree := fun s hs => by
        rw [mem_support_iff, coeff_pderiv] at hs
        have h1 := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hs))
        rwa [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
          Finsupp.sum_single_index rfl] at h1
      refine ih _ ?_ ?_ hi rfl
      · obtain ⟨s, hs⟩ := support_nonempty.2 hi
        rw [← hd]
        exact (Finset.sup_lt_iff (Nat.zero_lt_of_lt (hlt s hs))).2 hlt
      · have h1 := N.smul_mem ((i : ℂ) + 1)⁻¹ (hN (i + 1) f hf)
        rwa [mode_pos, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)] at h1

/-- The Fock space is irreducible for the fields of the chiral algebra. -/
theorem isIrreducible_stateField : ChiralAlgebra.IsIrreducible stateField :=
  ⟨inferInstance, fun N hN => by
    have h : ∀ n, ∀ v ∈ N, mode 0 n v ∈ N := fun n v hv => by
      rw [← ncoeff_current, ← stateField_X_zero]
      exact hN _ _ _ hv
    refine or_iff_not_imp_left.2 fun h0 => ?_
    obtain ⟨f, hf, hf0⟩ := N.ne_bot_iff.1 h0
    exact eq_top_of_mode_mem 0 (one_mem_of_mode_mem 0 h hf hf0) h⟩

/-- The sign of the number of oscillators. -/
def parity : Fock →ₐ[ℂ] Fock := aeval fun i => -X i

theorem parity_mode (n : ℤ) (f : Fock) : parity (mode 0 n f) = -mode 0 n (parity f) := by
  induction n using int_cases with
  | hneg k => rw [mode_neg, mode_neg, map_mul, parity, aeval_X, mul_neg]
  | h0 => rw [mode_zero, mode_zero, zero_smul, zero_smul, map_zero, neg_zero]
  | hpos k =>
    rw [mode_pos, mode_pos, map_smul, ← smul_neg]
    congr 1
    induction f using MvPolynomial.induction_on with
    | C a => simp [parity]
    | add f g hf hg => simp only [map_add, hf, hg, neg_add]
    | mul_X f i hf =>
      have h : parity (f * X i) = -(parity f * X i) := by
        rw [map_mul, parity, aeval_X, mul_neg]
      have h' : parity (pderiv k f * X i) = pderiv k (parity f) * X i := by
        rw [map_mul, hf, parity, aeval_X, neg_mul_neg]
      rw [pderiv_mul_X, map_add, h', h, map_neg, neg_neg, pderiv_mul_X]
      split_ifs
      · rfl
      · rw [map_zero]

/-- The polynomials with an even number of oscillators. -/
def evenPart : Submodule ℂ Fock := LinearMap.eqLocus parity.toLinearMap LinearMap.id

theorem mem_evenPart {f : Fock} : f ∈ evenPart ↔ parity f = f := Iff.rfl

/-- The modes of the conformal vector keep the even part. -/
theorem ncoeff_conformalVector_mem_evenPart (n : ℤ) {f : Fock} (hf : f ∈ evenPart) :
    ncoeff (stateField conformalVector) n f ∈ evenPart := by
  have h : stateField conformalVector = (2⁻¹ : ℂ) • product (current 0) (current 0) (-1) := by
    rw [conformalVector_eq, mode_neg_one_one, map_smul, ← stateField_X_zero, ← stateField_ncoeff,
      stateField_X_zero, ncoeff_current]
  have h' : ∀ q r : ℤ, ncoeff (current 0) q (ncoeff (current 0) r f) ∈ evenPart.toAddSubgroup :=
    fun q r => by
      rw [Submodule.mem_toAddSubgroup, mem_evenPart, ncoeff_current, ncoeff_current, parity_mode,
        parity_mode, map_neg, neg_neg, mem_evenPart.1 hf]
  rw [h, map_smul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_product, commutatorExpansion_apply]
  exact evenPart.smul_mem _ (evenPart.sub_mem (expansion_mem h' _ _ _)
    (evenPart.smul_of_tower_mem _ (expansion_mem h' _ _ _)))

end BosonFock
