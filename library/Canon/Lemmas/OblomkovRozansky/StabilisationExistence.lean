/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StabilisationLinearPart

/-!
# Stabilisations of Koszul complexes exist

The obstruction of a stage of order `k` is, in its lowest degree, a family of cycles of the
Koszul complex once the corrections already chosen for fewer generators are taken into account.
Their preimages of the same weights, which exist as the equations are a regular sequence, give a
stage of order `k + 1`.  After finitely many steps the square is the potential.

Route: the existence lemma of Oblomkov and Rozansky for `d⁺` and the corrections, by induction on
the Koszul degree raised, with the weights of `G × T^ℓ × T_sc` kept by weight projections in place
of a reductive invariant part.

## Main results

* `OblomkovRozansky.KoszulData.exists_isStage_succ`: the step.
* `OblomkovRozansky.KoszulData.exists_isKoszulStabilisation`: existence.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

namespace KoszulData

variable {K : KoszulData S F ι} {k : ℕ} {d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)}

theorem raisesBy_restField (hd : K.IsStage k d) :
    S.RaisesBy Finset.card 0 (K.restField d) := fun T A B hB => by
  funext z
  simp only [Nat.add_zero] at hB
  by_cases hT : T = ∅
  · subst hT
    have h := hd.lowering z A B hB
    have hK := congrFun (K.entry_koszulField_empty A B) z
    simp only [BorelSpace.entry, restField, Pi.sub_apply, LinearMap.sub_apply] at h hK ⊢
    rw [h, hK, sub_self]
    rfl
  · have hR : ¬K.Raises A B := fun h => h.elim (fun h => by omega) fun h => by omega
    have h := congrFun (hd.correction T hT A B hR) z
    have hK := congrFun (K.entry_koszulField_of_ne hT A B) z
    simp only [BorelSpace.entry, restField, Pi.sub_apply, LinearMap.sub_apply] at h hK ⊢
    rw [h, hK, sub_self]
    rfl

theorem atLeast_obstruction (hd : K.IsStage k d) (A : Finset ι) :
    S.AtLeast Finset.card (A.card + k) (K.obstruction d A) := fun T z B hB =>
  hd.square T z A B hB

theorem raisesBy_obstructionField (hd : K.IsStage k d) :
    S.RaisesBy Finset.card k (K.obstructionField d) := fun T A B hB => by
  rw [entry_obstructionField]
  exact funext fun z => hd.square T z A B hB

/-- In its lowest degree the obstruction is a chain map of the Koszul complex. -/
theorem koszulMap_obstruction (hd : K.IsStage k d) (T : Finset (Root n ℓ)) (z : S.Point)
    (A B : Finset ι) (hB : B.card < A.card + k) :
    (-1 : ℂ) ^ T.card * K.koszulMap z (K.obstruction d A T z) B =
      ∑ C, koszulCoeff K.row z A C * K.obstruction d C T z B := by
  rw [← total_apply_of_atLeast hd.homogeneous (raisesBy_restField hd)
    (obstruction_mem hd.homogeneous A) (atLeast_obstruction hd A) T z hB,
    totalOp_obstruction hd.homogeneous, total_const_eq, BorelSpace.act_add, Pi.add_apply,
    Pi.add_apply, Pi.add_apply,
    (atLeast_restCol hd.homogeneous (raisesBy_restField hd) A).act (raisesBy_obstructionField hd)
      (isHomogeneous_obstructionField hd.homogeneous).parity T z B hB, add_zero,
    BorelSpace.act, Forms.mul_single_empty]
  simp only [LinearMap.id_coe, id_eq]
  rw [BorelSpace.apply_eq_sum_entry]
  simp [koszulMap_single, entry_obstructionField]

/-- The bottom component of the obstruction lies in the ideal of the equations. -/
theorem obstruction_bottom_mem (hd : K.IsStage 0 d) (T : Finset (Root n ℓ)) :
    (⟨fun z => K.obstruction d ∅ T z ∅, obstruction_mem_leftInvariants hd.homogeneous T ∅ ∅⟩ :
        S.leftInvariants) ∈
      Ideal.span (Set.range fun a => (⟨K.row a, K.row_mem a⟩ : S.leftInvariants)) := by
  set m := K.total d (const (Pi.single (∅ : Finset ι) (1 : ℂ)))
  have hm : m ∈ S.cochains (Finset ι → ℂ) := total_mem hd.homogeneous (const_mem _)
  have hentry : ∀ U z B, m U z B = BorelSpace.entry d U ∅ B z := fun U z B => by
    rw [BorelSpace.entry, ← total_const (K := K) (d := d)]
  have hm1 : S.AtLeast Finset.card 1 m := fun U z B hB => by
    obtain rfl : B = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [hentry]
    by_cases hU : U = ∅
    · subst hU
      refine congrFun (hd.homogeneous.entry_eq_zero ∅ ∅ ∅ ?_) z
      simp only [Finset.card_empty, Nat.cast_zero, add_zero, zpow_one]
      intro h
      have h2 := congrArg (· * (-1 : ℂ) ^ K.degree ∅) h
      simp only [mul_assoc, ← mul_pow] at h2
      norm_num at h2
    · exact congrFun (hd.correction U hU ∅ ∅ fun h => h.elim (lt_irrefl _)
        fun h => lt_irrefl _ h.2) z
  have hmem : ∀ a, BorelSpace.entry d T ∅ {a} ∈ S.leftInvariants := fun a => by
    refine BorelSpace.mem_leftInvariants.2 ⟨hd.homogeneous.entry_mem T ∅ {a}, fun g z => ?_⟩
    have h := hd.homogeneous.entry_smul T ∅ {a} (g, 1, 1) z
    rw [BorelSpace.strongIncl_left, BorelSpace.monomialWeight_left, K.monomialChar_left,
      K.monomialChar_left] at h
    simpa using h
  have e : (⟨fun z => K.obstruction d ∅ T z ∅,
      obstruction_mem_leftInvariants hd.homogeneous T ∅ ∅⟩ : S.leftInvariants) =
      ∑ a, ((-1 : ℂ) ^ T.card • (⟨BorelSpace.entry d T ∅ {a}, hmem a⟩ : S.leftInvariants)) *
          ⟨K.row a, K.row_mem a⟩ -
        (if T = ∅ then ⟨F, K.potential_mem⟩ else 0) := by
    refine Subtype.ext (funext fun z => ?_)
    show K.obstruction d ∅ T z ∅ = _
    rw [obstruction, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
      total_apply_of_atLeast hd.homogeneous (raisesBy_restField hd) hm hm1 T z (B := ∅)
        (by simp), koszulMap_apply]
    simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, Finset.mul_sum]
    congr 1
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [hentry, mul_comm]
    · by_cases hT : T = ∅
      · subst hT
        simp [BorelSpace.potentialMul, Forms.single_apply_self]
      · simp [BorelSpace.potentialMul, Forms.single_apply_ne hT, hT]
  rw [e]
  refine sub_mem (Ideal.sum_mem _ fun a _ => Ideal.mul_mem_left _ _
    (Ideal.subset_span ⟨a, rfl⟩)) ?_
  split_ifs
  · exact K.potential_mem_ideal
  · exact zero_mem _

/-- The character of an entry of a correction. -/
def entryChar (K : KoszulData S F ι) (T : Finset (Root n ℓ)) (A B : Finset ι) :
    StrongGroup G n ℓ →* ℂˣ :=
  monomialWeight G T * muCharacter G n ℓ * K.monomialChar B * (K.monomialChar A)⁻¹

/-- The components of a correction on the monomials with fewer than `m` generators. -/
theorem exists_correction (hd : K.IsStage k d) (m : ℕ) :
    ∃ y : Finset (Root n ℓ) → Finset ι → Finset ι → S.Point → ℂ,
      (∀ T A B, y T A B ∈ S.leftInvariants) ∧
      (∀ T A B, S.HasWeight (K.entryChar T A B) (y T A B)) ∧
      (∀ T A B, ¬(B.card = A.card + (k + 1) ∧ Even (T.card + k)) → y T A B = 0) ∧
      ∀ A : Finset ι, A.card < m → ∀ T z B, B.card = A.card + k →
        K.koszulMap z (fun C => y T A C z) B = (-1 : ℂ) ^ (T.card + 1) *
          (K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z) := by
  classical
  induction m with
  | zero => exact ⟨0, fun _ _ _ => zero_mem _, fun _ _ _ => BorelSpace.hasWeight_zero,
      fun _ _ _ _ => rfl, fun A hA => absurd hA (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨y, hy, hyw, hy0, heq⟩ := ih
    have hstep : ∀ (A : Finset ι) (T : Finset (Root n ℓ)), A.card = m →
        ∃ w : Finset ι → S.Point → ℂ, (∀ B, w B ∈ S.leftInvariants) ∧
          (∀ B, S.HasWeight (K.entryChar T A B) (w B)) ∧
          (∀ B, ¬(B.card = A.card + (k + 1) ∧ Even (T.card + k)) → w B = 0) ∧
          ∀ z B, B.card = A.card + k →
            K.koszulMap z (fun C => w C z) B = (-1 : ℂ) ^ (T.card + 1) *
              (K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z) := by
      intro A T hA
      by_cases hp : Even (T.card + k)
      swap
      · refine ⟨0, fun _ => zero_mem _, fun _ => BorelSpace.hasWeight_zero, fun _ _ => rfl,
          fun z B hB => ?_⟩
        have h0 : K.obstruction d A T z B = 0 := by
          refine obstruction_eq_zero_of_parity hd.homogeneous T A B z fun h => ?_
          rw [degree, degree, hB, ← pow_add] at h
          have h2 := congrArg (· * (-1 : ℂ) ^ (K.p₀ + A.card)) h
          simp only [← pow_add] at h2
          have hp' : Odd (T.card + k) := Nat.not_even_iff_odd.1 hp
          have e1 : (-1 : ℂ) ^ (K.p₀ + (A.card + k) + (K.p₀ + A.card)) = (-1) ^ k := by
            rw [show K.p₀ + (A.card + k) + (K.p₀ + A.card) = k + 2 * (K.p₀ + A.card) by ring,
              pow_add, pow_mul]
            simp
          have e2 : (-1 : ℂ) ^ (T.card + (K.p₀ + A.card) + (K.p₀ + A.card)) = (-1) ^ T.card := by
            rw [show T.card + (K.p₀ + A.card) + (K.p₀ + A.card) =
              T.card + 2 * (K.p₀ + A.card) by ring, pow_add, pow_mul]
            simp
          rw [e1, e2] at h2
          have h3 := congrArg (· * (-1 : ℂ) ^ T.card) h2
          simp only [← pow_add] at h3
          rw [Odd.neg_one_pow (by rwa [add_comm]), Even.neg_one_pow ⟨_, rfl⟩] at h3
          norm_num at h3
        have hy' : ∀ C, y T C B z = 0 := fun C => by rw [hy0 T C B fun h => hp h.2]; rfl
        simp [koszulMap_apply, h0, hy']
      let c : Finset ι → S.Point → ℂ := fun B => if B.card = A.card + k then fun z =>
        (-1 : ℂ) ^ (T.card + 1) *
          (K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z) else 0
      let θ : Finset ι → StrongGroup G n ℓ →* ℂˣ := fun B =>
        monomialWeight G T * K.monomialChar B * (K.monomialChar A)⁻¹ *
          muCharacter G n ℓ ^ (((A.card + k : ℕ) : ℤ) + 2 - (B.card : ℤ))
      have hcmem : ∀ B, c B ∈ S.leftInvariants := fun B => by
        simp only [c]
        split_ifs
        · have e : (fun z => (-1 : ℂ) ^ (T.card + 1) *
              (K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z)) =
              (-1 : ℂ) ^ (T.card + 1) • ((fun z => K.obstruction d A T z B) +
                ∑ C, (fun z => koszulCoeff K.row z A C) * y T C B) := by
            funext z
            simp [Finset.sum_apply]
          rw [e]
          exact Subalgebra.smul_mem _ (add_mem (obstruction_mem_leftInvariants hd.homogeneous T A B)
            (Subalgebra.sum_mem _ fun C _ => mul_mem (K.koszulCoeff_mem A C) (hy T C B))) _
        · exact zero_mem _
      have hcw : ∀ B, S.HasWeight (θ B) (c B) := fun B => by
        by_cases hB : B.card = A.card + k
        swap
        · simp only [c, if_neg hB]
          exact BorelSpace.hasWeight_zero
        intro s z
        have hθ : (θ B s : ℂ) = (monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ 2 *
            (K.monomialChar B s : ℂ) * ((K.monomialChar A s : ℂ))⁻¹ := by
          simp only [θ, hB, show ((A.card + k : ℕ) : ℤ) + 2 - ((A.card + k : ℕ) : ℤ) =
            (2 : ℕ) by push_cast; ring]
          simp [Units.val_inv_eq_inv_val]
          ring
        have hobs := obstruction_smul hd.homogeneous T A B s z
        simp only [c, if_pos hB, hθ, mul_add, Finset.mul_sum]
        congr 1
        · have e : K.obstruction d A T (strongIncl G n ℓ s • z) B =
              (monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ 2 * (K.monomialChar B s : ℂ) *
                ((K.monomialChar A s : ℂ))⁻¹ * K.obstruction d A T z B := by
            have hA0 : (K.monomialChar A s : ℂ) ≠ 0 := Units.ne_zero _
            field_simp
            linear_combination hobs
          rw [e]
          ring
        · refine Finset.sum_congr rfl fun C _ => ?_
          have e := K.hasWeight_koszulCoeff A C s z
          dsimp only at e
          rw [e, hyw T C B s z]
          simp [entryChar, Units.val_inv_eq_inv_val]
          field_simp
      have hshift : ∀ a B, a ∉ B →
          θ B = muCharacter G n ℓ * (K.char a)⁻¹ * θ (insert a B) := fun a B ha => by
        refine MonoidHom.ext fun s => Units.ext ?_
        simp only [θ, K.monomialChar_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_succ,
          MonoidHom.mul_apply, MonoidHom.inv_apply, Units.val_mul, muCharacter_apply,
          MonoidHom.zpow_apply, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val]
        have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
        rw [show ((A.card + k : ℕ) : ℤ) + 2 - (B.card : ℤ) =
          (((A.card + k : ℕ) : ℤ) + 2 - ((B.card : ℤ) + 1)) + 1 by ring, zpow_add_one₀ hμ]
        field_simp
      have hθ0 : ∀ B (g : G), θ B (g, 1, 1) = 1 := fun B g => by
        simp [θ, BorelSpace.monomialWeight_left, K.monomialChar_left]
      have hcc : Forms.contract K.row c = 0 := by
        funext B z
        rw [contract_eq_koszulMap, Pi.zero_apply, Pi.zero_apply]
        by_cases hB : B.card + 1 = A.card + k
        swap
        · rw [koszulMap_apply]
          refine Finset.sum_eq_zero fun a _ => ?_
          by_cases ha : a ∈ B
          · simp [ha]
          · simp [c, Finset.card_insert_of_notMem ha, hB]
        have hlow : ∀ v : Finset ι → ℂ, K.koszulMap z v B =
            K.koszulMap z (fun D => if D.card = A.card + k then v D else 0) B := fun v => by
          rw [koszulMap_apply, koszulMap_apply]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : a ∈ B
          · simp [ha]
          · simp [ha, Finset.card_insert_of_notMem ha, hB]
        have hc' : K.koszulMap z (fun D => c D z) B = (-1 : ℂ) ^ (T.card + 1) *
            (K.koszulMap z (K.obstruction d A T z) B +
              ∑ C, koszulCoeff K.row z A C * K.koszulMap z (fun D => y T C D z) B) := by
          rw [show (fun D => c D z) = fun D => if D.card = A.card + k then
            ((-1 : ℂ) ^ (T.card + 1) • (K.obstruction d A T z +
              ∑ C, koszulCoeff K.row z A C • fun D => y T C D z)) D else 0 from
            funext fun D => by
              simp only [c]
              split_ifs <;> simp [Finset.sum_apply], ← hlow, map_smul, map_add, map_sum]
          simp [Finset.sum_apply]
        rw [hc']
        have hyeq : ∀ C, koszulCoeff K.row z A C * K.koszulMap z (fun D => y T C D z) B =
            koszulCoeff K.row z A C * ((-1 : ℂ) ^ (T.card + 1) *
              (K.obstruction d C T z B + ∑ D, koszulCoeff K.row z C D * y T D B z)) := fun C => by
          by_cases hC : C.card + 1 = A.card
          · rw [heq C (by omega) T z B (by omega)]
          · rw [K.koszulCoeff_eq_zero z hC, zero_mul, zero_mul]
        simp only [hyeq]
        have hKK : ∑ C, koszulCoeff K.row z A C * ∑ D, koszulCoeff K.row z C D * y T D B z = 0 := by
          have h : ∀ D, ∑ C, koszulCoeff K.row z A C * koszulCoeff K.row z C D = 0 := fun D => by
            have := congrFun (K.koszulMap_koszulMap z (Pi.single A 1)) D
            rw [map_eq_sum_apply (K.koszulMap z), Finset.sum_apply] at this
            simpa [koszulMap_single] using this
          simp only [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp [← Finset.sum_mul, h]
        have hE := koszulMap_obstruction hd T z A B (by omega)
        have hsum : ∀ (u v : Finset ι → ℂ) (e : ℂ),
            ∑ C, koszulCoeff K.row z A C * (e * (u C + v C)) =
              e * ((∑ C, koszulCoeff K.row z A C * u C) + ∑ C, koszulCoeff K.row z A C * v C) :=
          fun u v e => by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun C _ => by ring
        rw [hsum, hKK, add_zero, ← hE, pow_succ]
        have hsq : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
        linear_combination ((-1 : ℂ) ^ T.card * K.koszulMap z (K.obstruction d A T z) B) * hsq
      have hzero : A.card + k = 0 → (⟨c ∅, hcmem ∅⟩ : S.leftInvariants) ∈
          Ideal.span (Set.range fun a => (⟨K.row a, K.row_mem a⟩ : S.leftInvariants)) := by
        intro h0
        obtain ⟨h1, rfl⟩ := Nat.add_eq_zero_iff.1 h0
        obtain rfl : A = ∅ := Finset.card_eq_zero.1 h1
        have e : (⟨c ∅, hcmem ∅⟩ : S.leftInvariants) = (-1 : ℂ) ^ (T.card + 1) •
            ⟨fun z => K.obstruction d ∅ T z ∅,
              obstruction_mem_leftInvariants hd.homogeneous T ∅ ∅⟩ := by
          refine Subtype.ext (funext fun z => ?_)
          simp [c, koszulCoeff]
        rw [e, Algebra.smul_def]
        exact Ideal.mul_mem_left _ _ (obstruction_bottom_mem hd T)
      obtain ⟨w, hw, hww, hw0, hwc⟩ := BorelSpace.exists_contract_eq K.row_mem K.row_weight
        K.order_nodup K.mem_order K.regular hθ0 hshift hcmem hcw
        (fun B hB => by simp [c, hB]) hcc hzero
      refine ⟨w, hw, fun B => ?_, fun B hB => hw0 B fun h => hB ⟨by omega, hp⟩, fun z B hB => ?_⟩
      · by_cases hB : B.card = A.card + k + 1
        · have e : K.entryChar T A B = θ B := MonoidHom.ext fun s => Units.ext <| by
            simp only [θ, hB, Nat.cast_succ,
              show ((A.card + k : ℕ) : ℤ) + 2 - (((A.card + k : ℕ) : ℤ) + 1) = 1 by ring]
            simp [entryChar]
            ring
          exact e ▸ hww B
        · rw [hw0 B hB]
          exact BorelSpace.hasWeight_zero
      · rw [← contract_eq_koszulMap, hwc]
        simp [c, hB]
    choose w hw hww hw0 hweq using hstep
    refine ⟨fun T A B => if h : A.card = m then w A T h B else y T A B, fun T A B => ?_,
      fun T A B => ?_, fun T A B hB => ?_, fun A hA T z B hB => ?_⟩
    · dsimp only
      split_ifs with h
      exacts [hw A T h B, hy T A B]
    · dsimp only
      split_ifs with h
      exacts [hww A T h B, hyw T A B]
    · dsimp only
      split_ifs with h
      exacts [hw0 A T h B hB, hy0 T A B hB]
    have hsame : ∑ C, koszulCoeff K.row z A C *
        (if h : C.card = m then w C T h B else y T C B) z =
        ∑ C, koszulCoeff K.row z A C * y T C B z := by
      refine Finset.sum_congr rfl fun C _ => ?_
      by_cases hC : C.card + 1 = A.card
      · rw [dif_neg (by omega)]
      · rw [K.koszulCoeff_eq_zero z hC, zero_mul, zero_mul]
    rw [hsame]
    by_cases h : A.card = m
    · simp only [dif_pos h]
      exact hweq A T h z B hB
    · simp only [dif_neg h]
      exact heq A (by omega) T z B hB

/-- A stage of order `k` extends to one of order `k + 1`. -/
theorem exists_isStage_succ (hd : K.IsStage k d) : ∃ d', K.IsStage (k + 1) d' := by
  obtain ⟨y, hy, hyw, hy0, heq⟩ := exists_correction hd (Fintype.card ι + 1)
  set f : S.Field (Finset ι → ℂ) (Finset ι → ℂ) := BorelSpace.fieldOfEntries y
  have hf : ∀ T A B, BorelSpace.entry f T A B = y T A B := BorelSpace.entry_fieldOfEntries y
  have hhom : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 f := by
    refine BorelSpace.isHomogeneous_of_entry (fun T A B => ?_) (fun T A B s z => ?_)
      fun T A B h => ?_
    · rw [hf]
      exact (BorelSpace.mem_leftInvariants.1 (hy T A B)).1
    · rw [hf, hyw T A B s z]
      simp [entryChar, Units.val_inv_eq_inv_val]
      field_simp
    · rw [hf]
      refine hy0 T A B fun hc => h ?_
      rw [degree, degree, hc.1, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, zpow_natCast]
      obtain ⟨r, hr⟩ := hc.2
      have hTk : (-1 : ℂ) ^ T.card = (-1) ^ k := by
        have h1 : (-1 : ℂ) ^ T.card * (-1) ^ k = 1 := by
          rw [← pow_add, hr]
          exact Even.neg_one_pow ⟨r, rfl⟩
        have h2 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
        linear_combination (-1 : ℂ) ^ k * h1 - (-1 : ℂ) ^ T.card * h2
      rw [hTk]
      simp only [pow_add, pow_one]
      ring
  have hraise : S.RaisesBy Finset.card (k + 1) f := fun T A B hB => by
    rw [hf]
    exact hy0 T A B fun h => by omega
  refine ⟨d + f, hd.homogeneous.add hhom, fun z A B hB => ?_, fun T hT A B hR => ?_,
    fun T z A B hB => ?_⟩
  · have h1 := hd.lowering z A B hB
    have h2 := congrFun (hraise ∅ A B (by omega)) z
    simp only [BorelSpace.entry, Pi.add_apply, LinearMap.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    simp
  · funext z
    have h1 := congrFun (hd.correction T hT A B hR) z
    have h2 : y T A B z = 0 :=
      congrFun (hy0 T A B fun h => hR (Or.inl (by omega))) z
    have h3 := congrFun (hf T A B) z
    simp only [BorelSpace.entry, Pi.add_apply, LinearMap.add_apply] at h1 h3 ⊢
    rw [h1, h3, h2]
    simp
  set u := const (S := S) (n := n) (ℓ := ℓ) (Pi.single A (1 : ℂ)) with hu
  have huc : u ∈ S.cochains (Finset ι → ℂ) := const_mem _
  have hplus : ∀ x, K.total (d + f) x = K.total d x + S.act K.sign K.sign f x := fun x => by
    simp only [total, BorelSpace.totalOp, BorelSpace.add_act]
    abel
  have hfu : S.act K.sign K.sign f u ∈ S.cochains (Finset ι → ℂ) :=
    BorelSpace.act_mem_cochains hhom.regular huc
  have hfu1 : S.AtLeast Finset.card (A.card + (k + 1)) (S.act K.sign K.sign f u) :=
    (atLeast_const_single A).act hraise hhom.parity
  have hff : S.act K.sign K.sign f (S.act K.sign K.sign f u) T z B = 0 :=
    hfu1.act hraise hhom.parity T z B (by omega)
  have hfd : S.act K.sign K.sign f (K.total d u) T z B =
      ∑ C, koszulCoeff K.row z A C * y T C B z := by
    rw [total_const_eq, BorelSpace.act_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      (atLeast_restCol hd.homogeneous (raisesBy_restField hd) A).act hraise hhom.parity T z B hB,
      add_zero, BorelSpace.act, Forms.mul_single_empty]
    simp only [LinearMap.id_coe, id_eq]
    rw [BorelSpace.apply_eq_sum_entry]
    simp [koszulMap_single, hf]
  have hdf : K.total d (S.act K.sign K.sign f u) T z B =
      (-1 : ℂ) ^ T.card * K.koszulMap z (fun C => y T A C z) B := by
    rw [total_apply_of_atLeast hd.homogeneous (raisesBy_restField hd) hfu hfu1 T z hB]
    have e : S.act K.sign K.sign f u T z = fun C => y T A C z := by
      funext C
      rw [hu, BorelSpace.act_single_const, ← hf T A C]
      rfl
    rw [e]
  have hobs : K.obstruction (d + f) A T z B = K.obstruction d A T z B +
      K.total d (S.act K.sign K.sign f u) T z B + S.act K.sign K.sign f (K.total d u) T z B +
        S.act K.sign K.sign f (S.act K.sign K.sign f u) T z B := by
    simp only [obstruction, hplus, ← hu]
    rw [total_add (total_mem hd.homogeneous huc) hfu, BorelSpace.act_add]
    simp only [Pi.add_apply, Pi.sub_apply]
    abel
  rw [hobs, hff, add_zero, hfd, hdf]
  rcases Nat.lt_succ_iff_lt_or_eq.1 (show B.card < (A.card + k) + 1 by omega) with hlt | heqB
  · have h1 : ∑ C, koszulCoeff K.row z A C * y T C B z = 0 := Finset.sum_eq_zero fun C _ => by
      by_cases hC : C.card + 1 = A.card
      · rw [hy0 T C B fun h => by omega]
        simp
      · rw [K.koszulCoeff_eq_zero z hC, zero_mul]
    have h2 : K.koszulMap z (fun C => y T A C z) B = 0 := by
      rw [koszulMap_apply]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha : a ∈ B
      · simp [ha]
      · rw [hy0 T A (insert a B) fun h => by
          rw [Finset.card_insert_of_notMem ha] at h; omega]
        simp
    rw [hd.square T z A B hlt, h1, h2]
    simp
  · rw [heq A (by have := A.card_le_univ; omega) T z B heqB, pow_succ]
    have hsq : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
    linear_combination
      -(K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z) * hsq

variable (K) in
/-- Stages of every order exist. -/
theorem exists_isStage (k : ℕ) : ∃ d, K.IsStage k d := by
  induction k with
  | zero => exact K.exists_isStage_zero
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    exact exists_isStage_succ hd

variable (K) in
/-- Semi-invariant equations that form a regular sequence and a potential in their ideal have a
stabilisation of their Koszul complex. -/
theorem exists_isKoszulStabilisation : ∃ X : MixedFactorization S F,
    IsKoszulStabilisation K.row (fun a s => K.char a s) (fun s => K.bottom s) K.p₀ X := by
  classical
  obtain ⟨d, hd⟩ := K.exists_isStage (Fintype.card ι + 1)
  have hE : K.obstructionField d = 0 := by
    funext T z
    refine LinearMap.ext fun v => funext fun B => ?_
    rw [BorelSpace.apply_eq_sum_entry, Finset.sum_eq_zero fun A _ => ?_]
    · rfl
    rw [entry_obstructionField]
    simp [hd.square T z A B (by have := B.card_le_univ; omega)]
  let M := ∑ a, K.level a
  let g : Finset ι → ℕ := fun A => A.card * (M + 1) + ∑ a ∈ A, K.level a
  let Φ : ℕ → Submodule ℂ (Finset ι → ℂ) := fun j =>
    { carrier := {w | ∀ A, g A < j → w A = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun hv hw A hA => by simp [hv A hA, hw A hA]
      smul_mem' := fun c w hw A hA => by simp [hw A hA] }
  refine ⟨{ carrier := Finset ι → ℂ
            rep := K.rep
            rational := K.isRationalRep
            sign := K.sign
            sign_sign := diagSign_diagSign
            sign_rep := diagSign_diagRep
            diff := d
            homogeneous := hd.homogeneous
            filtered := ⟨(Fintype.card ι + 1) * (M + 1), Φ, ?_, ?_, ?_, ?_, ?_, ?_⟩
            total_total := fun m hm => ?_ }, Pi.basisFun ℂ (Finset ι), ?_, ?_, ?_, ?_⟩
  · exact eq_top_iff.2 fun w _ A hA => absurd hA (Nat.not_lt_zero _)
  · refine eq_bot_iff.2 fun w hw => funext fun A => hw A ?_
    have h1 : ∑ a ∈ A, K.level a ≤ M :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ A)
    calc g A ≤ Fintype.card ι * (M + 1) + M :=
          add_le_add (Nat.mul_le_mul_right _ A.card_le_univ) h1
      _ < (Fintype.card ι + 1) * (M + 1) := by rw [add_mul, one_mul]; omega
  · exact fun i j hij w hw A hA => hw A (lt_of_lt_of_le hA hij)
  · intro j h w hw A hA
    simp [hw A hA]
  · intro j w hw A hA
    simp [hw A hA]
  · intro T hT z j w hw B hB
    rw [BorelSpace.apply_eq_sum_entry]
    refine Finset.sum_eq_zero fun A _ => ?_
    by_cases hA : g A < j
    · simp [hw A hA]
    · rw [hd.correction T hT A B fun hR => ?_]
      · simp
      have h1 : ∑ a ∈ A, K.level a ≤ M :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ A)
      rcases hR with h | ⟨h, h'⟩
      · have : (A.card + 1) * (M + 1) ≤ B.card * (M + 1) := Nat.mul_le_mul_right _ h
        simp only [g] at hA hB
        rw [add_mul, one_mul] at this
        omega
      · simp only [g] at hA hB
        rw [← h] at hB
        omega
  · have h := total_total_sub hd.homogeneous hm
    rw [hE, BorelSpace.zero_act, sub_eq_zero] at h
    exact h
  · intro s A
    rw [Pi.basisFun_apply]
    show K.rep (strongIncl G n ℓ s) (Pi.single A 1) = _
    rw [diagRep_single, strongProj_strongIncl]
    simp [monomialChar, MonoidHom.finsetProd_apply]
  · intro A
    rw [Pi.basisFun_apply]
    exact diagSign_single A
  · intro z A A' h
    rw [Pi.basisFun_apply, Pi.basisFun_repr]
    exact hd.lowering z A A' h
  · intro T hT z A A' hA
    rw [Pi.basisFun_apply, Pi.basisFun_repr]
    refine congrFun (hd.correction T hT A A' fun h => ?_) z
    rcases hA with hA | rfl
    · exact h.elim (fun h => by omega) fun h => by omega
    · refine h.elim (fun h => absurd h (by simp)) fun h => ?_
      simp [Finset.card_eq_zero.1 h.1] at h

end KoszulData

end OblomkovRozansky
