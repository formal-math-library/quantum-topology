/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StabilisationStage

/-!
# The first stage of the stabilisation of a Koszul complex

The derivatives of the equations along the root subgroups are combinations of the equations with
semi-invariant coefficients, triangular for the levels.  The linear changes of generators with
these coefficients are the corrections of form degree one that make the square of the Koszul
differential vanish in negative degrees.

## Main results

* `OblomkovRozansky.KoszulData.exists_isStage_zero`: the first stage exists.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

namespace KoszulData

variable (K : KoszulData S F ι)

/-- The part of a field besides the Koszul differential. -/
abbrev restField (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) :
    S.Field (Finset ι → ℂ) (Finset ι → ℂ) :=
  d - K.koszulField

variable {K} {d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)}

theorem isHomogeneous_restField (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d) :
    S.IsHomogeneous K.rep K.sign K.rep K.sign 1 (K.restField d) := by
  rw [restField, sub_eq_add_neg]
  exact hd.add K.isHomogeneous_koszulField.neg

theorem act_koszulField (m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ)
    (T : Finset (Root n ℓ)) (z : S.Point) :
    S.act K.sign K.sign K.koszulField m T z = (-1 : ℂ) ^ T.card • K.koszulMap z (m T z) := by
  have hodd : ∀ y w, K.sign (K.koszulMap y w) = -K.koszulMap y (K.sign w) := fun y w => by
    have h := K.isHomogeneous_koszulField.parity ∅ y w
    simpa [koszulField, Forms.single_apply_self] using h
  rw [koszulField, BorelSpace.act_single_empty diagSign_diagSign hodd]
  rfl

theorem total_eq_koszul_add (m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ) :
    K.total d m = S.ce K.rep m + S.act K.sign K.sign K.koszulField m +
      S.act K.sign K.sign (K.restField d) m := by
  rw [restField, BorelSpace.sub_act, total, BorelSpace.totalOp]
  abel

/-- Below the weights of a cochain the total operator is the Koszul differential. -/
theorem total_apply_of_atLeast (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    (hrest : S.RaisesBy Finset.card 0 (K.restField d)) {j : ℕ}
    {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ} (hm : m ∈ S.cochains (Finset ι → ℂ))
    (hj : S.AtLeast Finset.card j m) (T : Finset (Root n ℓ)) (z : S.Point) {B : Finset ι}
    (hB : B.card < j) :
    K.total d m T z B = (-1 : ℂ) ^ T.card * K.koszulMap z (m T z) B := by
  have h₁ : S.ce K.rep m T z B = 0 := hj.ce hm T z B hB
  have h₂ : S.act K.sign K.sign (K.restField d) m T z B = 0 :=
    hj.act hrest (isHomogeneous_restField hd).parity T z B (by omega)
  rw [total_eq_koszul_add]
  simp [h₁, h₂, act_koszulField]

theorem act_koszulField_const (v : Finset ι → ℂ) :
    S.act K.sign K.sign K.koszulField (const v) =
      Forms.single ∅ fun z => K.koszulMap z v := by
  funext T z
  by_cases hT : T = ∅
  · subst hT
    rw [BorelSpace.act_single_const]
    simp [koszulField, Forms.single_apply_self]
  · rw [BorelSpace.act_single_const, Forms.single_apply_ne hT]
    simp [koszulField, Forms.single_apply_ne hT]

theorem total_const_eq (v : Finset ι → ℂ) :
    K.total d (const v) = (Forms.single ∅ fun z => K.koszulMap z v) +
      S.act K.sign K.sign (K.restField d) (const v) := by
  rw [total_eq_koszul_add, K.ce_const, zero_add, act_koszulField_const]

theorem koszulCol_mem (v : Finset ι → ℂ) :
    (Forms.single ∅ fun z => K.koszulMap z v) ∈ S.cochains (Finset ι → ℂ) := by
  rw [← act_koszulField_const]
  exact BorelSpace.act_mem_cochains K.isHomogeneous_koszulField.regular (const_mem v)

theorem restCol_mem (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d) (v : Finset ι → ℂ) :
    S.act K.sign K.sign (K.restField d) (const v) ∈ S.cochains (Finset ι → ℂ) :=
  BorelSpace.act_mem_cochains (isHomogeneous_restField hd).regular (const_mem v)

omit [Fintype ι] [LinearOrder ι] in
theorem atLeast_const_single [DecidableEq ι] (A : Finset ι) :
    S.AtLeast Finset.card A.card (const (Pi.single A 1)) := fun T z B hB => by
  by_cases hT : T = ∅
  · subst hT
    simp [Forms.single_apply_self, show B ≠ A from fun e => by simp [e] at hB]
  · simp [Forms.single_apply_ne hT]

theorem atLeast_restCol (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    (hrest : S.RaisesBy Finset.card 0 (K.restField d)) (A : Finset ι) :
    S.AtLeast Finset.card A.card (S.act K.sign K.sign (K.restField d) (const (Pi.single A 1))) :=
  (atLeast_const_single A).act hrest (isHomogeneous_restField hd).parity

variable (K)

/-- The character of the derivative of an equation along a root subgroup. -/
def lieRowChar (r : Root n ℓ) (b : ι) : StrongGroup G n ℓ →* ℂˣ :=
  muCharacter G n ℓ * (K.char b)⁻¹ * (rootWeight G r * muCharacter G n ℓ)

theorem hasWeight_lie_row (r : Root n ℓ) (b : ι) :
    S.HasWeight (K.lieRowChar r b) (S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r
      (K.row b)) := by
  intro s z
  set f := S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (K.row b)
  have hrow : S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (strongIncl G n ℓ s)
      (K.row b) = ((muCharacter G n ℓ * (K.char b)⁻¹) s : ℂ)⁻¹ • K.row b := by
    funext y
    have h := K.row_weight b s ((strongIncl G n ℓ s)⁻¹ • y)
    rw [smul_inv_smul] at h
    rw [BorelSpace.mapRep_apply, Pi.smul_apply, smul_eq_mul, h, ← mul_assoc,
      inv_mul_cancel₀ (Units.ne_zero _), one_mul]
    rfl
  have hf : K.row b ∈ regularMaps S.ring ℂ :=
    regularMaps_complex.2 (BorelSpace.mem_leftInvariants.1 (K.row_mem b)).1
  have h := congrFun (BorelSpace.mapRep_lie (S := S) (s := s) isRationalRep_trivial r hf)
    (strongIncl G n ℓ s • z)
  rw [BorelSpace.mapRep_apply, inv_smul_smul, hrow, BorelSpace.lie_smul isRationalRep_trivial r _ hf]
    at h
  simp only [MonoidHom.one_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul] at h
  change f z = _ * (_ * f (strongIncl G n ℓ s • z)) at h
  rw [h, lieRowChar]
  simp [rootWeight, Units.val_inv_eq_inv_val]
  field_simp

/-- The character of the coefficient of an equation in the derivative of another. -/
def coefficientChar (r : Root n ℓ) (b c : ι) : StrongGroup G n ℓ →* ℂˣ :=
  rootWeight G r * muCharacter G n ℓ * K.char c * (K.char b)⁻¹

/-- Semi-invariant coefficients of the derivatives of the equations. -/
theorem exists_lie_coefficients (r : Root n ℓ) (b : ι) : ∃ C : ι → S.Point → ℂ,
    (∀ c, C c ∈ S.leftInvariants) ∧ (∀ c, S.HasWeight (K.coefficientChar r b c) (C c)) ∧
    (∀ c, ¬K.level b < K.level c → C c = 0) ∧
    ∀ z, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (K.row b) z =
      ∑ c, C c z * K.row c z := by
  classical
  obtain ⟨C, hC, hC0, hsum⟩ := K.lie_row r b
  let hU := BorelSpace.iSup_weightVectors_invariantTranslate (S := S)
  let P := fun θ : StrongGroup G n ℓ →* ℂˣ =>
    weightProjection hU (toCharacter (BorelSpace.translateCharacter θ))
  have hroot : ∀ g : G, rootWeight G r (g, 1, 1) = 1 := fun g => by simp [rootWeight]
  have hleft : ∀ c g, K.coefficientChar r b c (g, 1, 1) = 1 := fun c g => by
    simp [coefficientChar, hroot, K.char_left]
  let C' : ι → Subalgebra.toSubmodule S.leftInvariants := fun c =>
    P (K.coefficientChar r b c) ⟨C c, hC c⟩
  refine ⟨fun c => (C' c).1, fun c => (C' c).2, fun c =>
    (BorelSpace.hasWeight_iff (hleft c) _).2 (weightProjection_mem _ _ _), fun c hc => ?_,
    fun z => ?_⟩
  · simp only [C']
    rw [show (⟨C c, hC c⟩ : Subalgebra.toSubmodule S.leftInvariants) = 0 from
      Subtype.ext (hC0 c hc), map_zero]
    exact Submodule.coe_zero
  let L : Subalgebra.toSubmodule S.leftInvariants :=
    ∑ c, ⟨K.row c * C c, S.leftInvariants.mul_mem (K.row_mem c) (hC c)⟩
  have hL : L.1 = S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (K.row b) := by
    rw [hsum, Submodule.coe_sum]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hfix : P (K.lieRowChar r b) L = L := weightProjection_of_mem hU
    ((BorelSpace.hasWeight_iff (fun g => by simp [lieRowChar, hroot, K.char_left]) L).1
      (hL ▸ K.hasWeight_lie_row r b))
  have hterm : ∀ c, P (K.lieRowChar r b)
      ⟨K.row c * C c, S.leftInvariants.mul_mem (K.row_mem c) (hC c)⟩ =
        BorelSpace.invariantMulLeft ⟨K.row c, K.row_mem c⟩ (C' c) := fun c => by
    have h := (BorelSpace.intertwinesUpTo_invariantMulLeft ⟨K.row c, K.row_mem c⟩
      (K.row_weight c)).map_weightProjection hU hU
      (toCharacter (BorelSpace.translateCharacter (K.coefficientChar r b c))) ⟨C c, hC c⟩
    have hχ : toCharacter (BorelSpace.translateCharacter (muCharacter G n ℓ * (K.char c)⁻¹)) *
        toCharacter (BorelSpace.translateCharacter (K.coefficientChar r b c)) =
          toCharacter (BorelSpace.translateCharacter (K.lieRowChar r b)) := by
      rw [← toCharacter_mul]
      congr 1
      refine MonoidHom.ext fun s => Units.ext ?_
      simp [BorelSpace.translateCharacter, coefficientChar, lieRowChar,
        Units.val_inv_eq_inv_val]
      field_simp
    rw [hχ] at h
    exact h.symm
  rw [← hL, ← hfix, map_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hterm c]
  exact mul_comm _ _

/-- The chosen coefficients. -/
def lieCoeff (r : Root n ℓ) (b : ι) : ι → S.Point → ℂ :=
  (K.exists_lie_coefficients r b).choose

/-- The linear change of the generators at a point. -/
def changeMap (r : Root n ℓ) (z : S.Point) : (Finset ι → ℂ) →ₗ[ℂ] Finset ι → ℂ :=
  LinearMap.pi fun B => ∑ b, ∑ c, if c ∈ B ∧ b ∉ B.erase c then
    (K.lieCoeff r b c z * (Forms.shuffle {c} (B.erase c) * Forms.shuffle {b} (B.erase c))) •
      LinearMap.proj (insert b (B.erase c)) else 0

theorem changeMap_eq_extInt (r : Root n ℓ) (z : S.Point) (m : Finset ι → S.Point → ℂ)
    (B : Finset ι) :
    K.changeMap r z (fun C => m C z) B = Forms.extInt (K.lieCoeff r) m B z := by
  rw [Forms.extInt_apply, changeMap, LinearMap.pi_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Forms.ext_apply]
  by_cases hc : c ∈ B
  · by_cases hb : b ∈ B.erase c
    · simp [hc, hb, Forms.int]
    · simp [hc, hb, Forms.int, mul_assoc]
  · simp [hc]

/-- The field of the linear changes of the generators. -/
def changeField : S.Field (Finset ι → ℂ) (Finset ι → ℂ) :=
  ∑ r, Forms.single {r} (K.changeMap r)

theorem changeField_singleton (r : Root n ℓ) : K.changeField {r} = K.changeMap r := by
  rw [changeField, Finset.sum_apply, Finset.sum_eq_single r
    (fun b _ hb => Forms.single_apply_ne (by simpa using hb.symm) _)
    (fun h => absurd (Finset.mem_univ r) h), Forms.single_apply_self]

theorem changeField_of_card {T : Finset (Root n ℓ)} (hT : T.card ≠ 1) : K.changeField T = 0 := by
  rw [changeField, Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => Forms.single_apply_ne (fun e => hT (by simp [e])) _

/-- A linear change keeps the number of generators and raises their levels. -/
theorem entry_changeField {T : Finset (Root n ℓ)} {A B : Finset ι} {z : S.Point}
    (h : BorelSpace.entry K.changeField T A B z ≠ 0) :
    ∃ r b c E, T = {r} ∧ b ∉ E ∧ c ∉ E ∧ A = insert b E ∧ B = insert c E ∧
      K.level b < K.level c := by
  by_cases hT : T.card = 1
  · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hT
    simp only [BorelSpace.entry, changeField_singleton, changeMap, LinearMap.pi_apply,
      LinearMap.sum_apply] at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨c, -, hbc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    split_ifs at hbc with hcond
    · simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Pi.single_apply,
        mul_ite, mul_one, mul_zero] at hbc
      split_ifs at hbc with hA
      · refine ⟨r, b, c, B.erase c, rfl, hcond.2, Finset.notMem_erase c B, hA.symm,
          (Finset.insert_erase hcond.1).symm, by_contra fun hl => hbc ?_⟩
        have h0 : K.lieCoeff r b c = 0 :=
          (K.exists_lie_coefficients r b).choose_spec.2.2.1 c hl
        simp [h0]
      · exact absurd rfl hbc
    · simp at hbc
  · exact absurd (by simp [BorelSpace.entry, K.changeField_of_card hT]) h

theorem entry_changeField_eq_zero {T : Finset (Root n ℓ)} {A B : Finset ι}
    (h : ¬(T.card = 1 ∧ A.card = B.card ∧ K.Raises A B)) :
    BorelSpace.entry K.changeField T A B = 0 := by
  funext z
  by_contra hz
  obtain ⟨r, b, c, E, rfl, hb, hc, rfl, rfl, hl⟩ := K.entry_changeField hz
  refine h ⟨Finset.card_singleton r, by simp [hb, hc], Or.inr ⟨by simp [hb, hc], ?_⟩⟩
  rw [Finset.sum_insert hb, Finset.sum_insert hc]
  omega

theorem isHomogeneous_changeField :
    S.IsHomogeneous K.rep K.sign K.rep K.sign 1 K.changeField := by
  have hspec := fun r b => (K.exists_lie_coefficients r b).choose_spec
  refine BorelSpace.isHomogeneous_of_entry (fun T A B => ?_) (fun T A B s z => ?_)
    fun T A B h => ?_
  · by_cases hT : T.card = 1
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hT
      have e : BorelSpace.entry K.changeField {r} A B = ∑ b, ∑ c,
          if c ∈ B ∧ b ∉ B.erase c then (Forms.shuffle {c} (B.erase c) *
            Forms.shuffle {b} (B.erase c) * (Pi.single A 1 : Finset ι → ℂ)
              (insert b (B.erase c))) • K.lieCoeff r b c else 0 := by
        funext z
        simp only [BorelSpace.entry, changeField_singleton, changeMap, LinearMap.pi_apply,
          LinearMap.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        split_ifs <;> simp [mul_comm, mul_left_comm]
        ring
      rw [e]
      refine Subalgebra.sum_mem _ fun b _ => Subalgebra.sum_mem _ fun c _ => ?_
      split_ifs
      · exact Subalgebra.smul_mem _ (BorelSpace.mem_leftInvariants.1 ((hspec r b).1 c)).1 _
      · exact zero_mem _
    · rw [show BorelSpace.entry K.changeField T A B = 0 from
        K.entry_changeField_eq_zero fun h => hT h.1]
      exact zero_mem _
  · by_cases hT : T.card = 1
    · obtain ⟨r, rfl⟩ := Finset.card_eq_one.1 hT
      simp only [BorelSpace.entry, changeField_singleton, changeMap, LinearMap.pi_apply,
        LinearMap.sum_apply, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      split_ifs with hcond
      · simp only [LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul, Pi.single_apply]
        split_ifs with hA
        · subst hA
          have hB : K.monomialChar B = K.char c * K.monomialChar (B.erase c) := by
            rw [← K.monomialChar_insert (Finset.notMem_erase c B), Finset.insert_erase hcond.1]
          have hw : K.lieCoeff r b c (strongIncl G n ℓ s • z) =
              (K.coefficientChar r b c s : ℂ) * K.lieCoeff r b c z := (hspec r b).2.1 c s z
          rw [hw, hB, K.monomialChar_insert hcond.2]
          simp [coefficientChar, monomialWeight, Units.val_inv_eq_inv_val]
          field_simp
        · simp
      · simp
    · have h0 := K.entry_changeField_eq_zero (T := T) (A := A) (B := B) fun h => hT h.1
      simp [h0]
  · refine K.entry_changeField_eq_zero fun hc => h ?_
    rw [degree, degree, hc.2.1, hc.1]
    norm_num

/-- The first stage of the stabilisation. -/
theorem exists_isStage_zero : ∃ d, K.IsStage 0 d := by
  classical
  set d := K.koszulField + K.changeField
  have hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d :=
    K.isHomogeneous_koszulField.add K.isHomogeneous_changeField
  have hrestd : K.restField d = K.changeField := by simp [restField, d]
  have hrest : S.RaisesBy Finset.card 0 (K.restField d) := fun T A B hB => by
    rw [hrestd]
    exact K.entry_changeField_eq_zero fun h => by omega
  refine ⟨d, hd, fun z A B hB => ?_, fun T hT A B hR => ?_, fun T z A B hB => ?_⟩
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

end KoszulData

end OblomkovRozansky
