/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StabilisationLinearPart

/-!
# The first stage with its linear changes of generators

The stage of order zero whose part with forms consists of the derivations induced by the linear
changes of the generators along the root subgroups: the weakly equivariant structure of a Koszul
matrix starts with it.

## Main results

* `OblomkovRozansky.KoszulData.isStage_zero_changeField`: it is a stage of order zero.
* `OblomkovRozansky.KoszulData.entry_changeField_singleton`: its entries.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

namespace KoszulData

variable (K : KoszulData S F ι)

/-- The contraction with the equations and the linear changes of the generators along the root
subgroups form a stage of order zero. -/
theorem isStage_zero_changeField : K.IsStage 0 (K.koszulField + K.changeField) := by
  classical
  set d := K.koszulField + K.changeField
  have hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d :=
    K.isHomogeneous_koszulField.add K.isHomogeneous_changeField
  have hrestd : K.restField d = K.changeField := by simp [restField, d]
  have hrest : S.RaisesBy Finset.card 0 (K.restField d) := fun T A B hB => by
    rw [hrestd]
    exact K.entry_changeField_eq_zero fun h => by omega
  refine ⟨hd, fun z A B hB => ?_, fun T hT A B hR => ?_, fun T z A B hB => ?_⟩
  · have h0 := congrFun (K.entry_changeField_eq_zero (T := ∅) (A := A) (B := B)
      fun h => by simp at h) z
    have hK := congrFun (K.entry_koszulField_empty A B) z
    simp only [BorelSpace.entry, d, Pi.add_apply, LinearMap.add_apply] at h0 hK ⊢
    rw [h0, hK]
    simp
  · funext z
    have h0 := congrFun (K.entry_changeField_eq_zero (T := T) (A := A) (B := B)
      fun h => hR h.2.2) z
    have hK := congrFun (K.entry_koszulField_of_ne hT A B) z
    simp only [BorelSpace.entry, d, Pi.add_apply, LinearMap.add_apply] at h0 hK ⊢
    rw [h0, hK]
    simp
  simp only [Nat.add_zero] at hB
  have hne : B ≠ A := fun e => by simp [e] at hB
  have hF : S.potentialMul F (const (Pi.single A 1)) T z B = 0 := by
    by_cases hT : T = ∅
    · subst hT
      simp [BorelSpace.potentialMul, Forms.single_apply_self, hne]
    · simp [BorelSpace.potentialMul, Forms.single_apply_ne hT]
  simp only [obstruction, Pi.sub_apply, hF, sub_zero]
  rw [total_const_eq, hrestd,
    total_add (koszulCol_mem _) (hrestd ▸ restCol_mem hd _), Pi.add_apply, Pi.add_apply,
    Pi.add_apply,
    total_apply_of_atLeast hd hrest
      (m := S.act K.sign K.sign K.changeField (const (Pi.single A 1)))
      (hrestd ▸ restCol_mem hd _) (hrestd ▸ atLeast_restCol hd hrest A) T z hB,
    BorelSpace.act_single_const, total, BorelSpace.totalOp]
  simp only [Pi.add_apply, BorelSpace.act, Forms.mul_single_empty, BorelSpace.ce,
    BorelSpace.ceOn_single_empty, Finset.sum_apply, Forms.ext_apply, LinearMap.id_coe, id_eq]
  by_cases hT : T.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hT
    rw [Finset.sum_eq_single r (fun b _ hb => by simp [hb]) (fun h => absurd (by simp) h),
      if_pos (Finset.mem_singleton_self r), Finset.erase_singleton, Forms.shuffle_empty_right,
      one_smul, Forms.single_apply_self]
    have hreg : (fun y => K.koszulMap y (Pi.single A 1)) ∈ regularMaps S.ring (Finset ι → ℂ) := by
      simpa [Forms.single_apply_self] using koszulCol_mem (K := K) (Pi.single A 1) ∅
    rw [BorelSpace.lie_diagRep r hreg z B]
    have hdr : d {r} z = K.changeMap r z := by
      simp [d, K.changeField_singleton r, koszulField, Forms.single_apply_ne]
    rw [hdr, K.changeField_singleton r]
    let m : Finset ι → S.Point → ℂ := fun C _ => (Pi.single A 1 : Finset ι → ℂ) C
    have hKm : K.koszulMap z (Pi.single A 1) = fun C => Forms.contract K.row m C z :=
      funext fun C => (contract_eq_koszulMap K m C z).symm
    have hCm : K.changeMap r z (Pi.single A 1) = fun C => Forms.extInt (K.lieCoeff r) m C z :=
      funext fun C => K.changeMap_eq_extInt r z m C
    rw [hCm, ← contract_eq_koszulMap, hKm, K.changeMap_eq_extInt]
    have key := Forms.contract_extInt K.row (K.lieCoeff r) m B z
    let e : ι → ℂ := fun b => if b ∈ B then 0 else
      Forms.shuffle {b} B * (Pi.single A 1 : Finset ι → ℂ) (insert b B)
    have hint : ∀ b, Forms.int b m B z = e b := fun b => by
      simp [Forms.int, m, e]
    have hlie : S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r
        (fun y => K.koszulMap y (Pi.single A 1) B) z =
        ∑ b, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (K.row b) z * e b := by
      have hfun : (fun y => K.koszulMap y (Pi.single A 1) B) = ∑ b, e b • K.row b := by
        funext y
        rw [koszulMap_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, e]
        split_ifs <;> ring
      have hmem : ∀ b, K.row b ∈ regularMaps S.ring ℂ := fun b =>
        regularMaps_complex.2 (BorelSpace.mem_leftInvariants.1 (K.row_mem b)).1
      rw [hfun, BorelSpace.lie_sum isRationalRep_trivial r _ _
        (fun b _ => Submodule.smul_mem _ _ (hmem b)), Finset.sum_apply]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [BorelSpace.lie_smul isRationalRep_trivial r _ (hmem b)]
      simp [mul_comm]
    have hrel : ∀ b, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (K.row b) z =
        ∑ c, K.lieCoeff r b c z * K.row c z :=
      fun b => (K.exists_lie_coefficients r b).choose_spec.2.2.2 z
    simp only [hint, ← hrel, ← hlie] at key
    simp only [Finset.card_singleton, pow_one]
    linear_combination -key
  · have hsum : ∑ r : Root n ℓ, (if r ∈ T then Forms.shuffle {r} (T.erase r) •
        Forms.single ∅ (S.lie K.rep r fun y => K.koszulMap y (Pi.single A 1)) (T.erase r) z
        else (0 : Finset ι → ℂ)) B = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with hr
      · rw [Forms.single_apply_ne fun e => hT ?_]
        · simp
        · rw [← Finset.card_erase_add_one hr, e, Finset.card_empty]
      · rfl
    have h0 : ∀ v, K.changeField T z v B = 0 := fun v => by simp [K.changeField_of_card hT]
    have hKK : d T z (K.koszulMap z (Pi.single A 1)) B = 0 := by
      by_cases hT0 : T = ∅
      · subst hT0
        simp [d, koszulField, Forms.single_apply_self, h0, koszulMap_koszulMap]
      · simp [d, koszulField, Forms.single_apply_ne hT0, h0]
    have h1 : K.koszulMap z (K.changeField T z (Pi.single A 1)) B = 0 := by
      simp [K.changeField_of_card hT]
    simp [hKK, h1, hsum]

/-- An entry of the part with one form is that of the derivation of the generators. -/
theorem entry_changeField_singleton (r : Root n ℓ) (A B : Finset ι) (z : S.Point) :
    BorelSpace.entry K.changeField {r} A B z =
      Forms.extInt (K.lieCoeff r) (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) B z := by
  rw [BorelSpace.entry, changeField_singleton]
  exact K.changeMap_eq_extInt r z (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) B

end KoszulData

end OblomkovRozansky
