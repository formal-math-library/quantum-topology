/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StabilisationExistence
import Canon.Lemmas.StatementNotions.OblomkovRozansky.ChangeStage

/-!
# Stabilisations with a given second column

A Koszul matrix has two columns `a` and `b` with `∑ a b = F`: its differential contracts with the
first and multiplies with the second.  Semi-invariant equations that form a regular sequence
therefore have a stabilisation whose differential without forms is exactly the one of such a
matrix, the corrections being needed with forms only: in form degree one the part that keeps the
exterior degree is the derivation of a linear change of the generators, and all other corrections
raise it.

## Main results

* `OblomkovRozansky.KoszulData.exists_isKoszulStabilisation_wedge`: the existence.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]

namespace KoszulData

variable (K : KoszulData S F ι) (col : ι → S.Point → ℂ)

/-- The multiplication with the second column at a point. -/
def wedgeMap (z : S.Point) : (Finset ι → ℂ) →ₗ[ℂ] Finset ι → ℂ :=
  LinearMap.pi fun B => ∑ a ∈ B,
    (col a z * Forms.shuffle {a} (B.erase a)) • LinearMap.proj (B.erase a)

/-- The multiplication with the second column is a combination of the generators. -/
theorem wedgeMap_apply (z : S.Point) (v : Finset ι → ℂ) (B : Finset ι) :
    wedgeMap col z v B = ∑ a, col a z * Forms.ext a (fun C (_ : S.Point) => v C) B z := by
  simp only [wedgeMap, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, Forms.ext_apply]
  rw [← Finset.sum_subset (Finset.subset_univ B) fun a _ ha => by simp [ha]]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [if_pos ha, mul_assoc]

omit [Fintype ι] in
/-- The entries of the multiplication are those of the contraction, transposed. -/
theorem wedgeMap_single (z : S.Point) (A B : Finset ι) :
    wedgeMap col z (Pi.single A 1) B = koszulCoeff col z B A := by
  simp only [wedgeMap, koszulCoeff, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : A = B.erase a
  · subst h
    simp [mul_comm]
  · simp [h, Ne.symm h]

/-- The Koszul differential and the multiplication anticommute to `∑ a b`. -/
theorem koszulMap_wedgeMap_add (z : S.Point) (v : Finset ι → ℂ) (B : Finset ι) :
    K.koszulMap z (wedgeMap col z v) B + wedgeMap col z (K.koszulMap z v) B =
      (∑ a, K.row a z * col a z) * v B := by
  let m : Finset ι → S.Point → ℂ := fun C _ => v C
  have h1 : ∀ a, Forms.int a (fun C (_ : S.Point) => wedgeMap col z v C) B z =
      ∑ c, col c z * Forms.int a (Forms.ext c m) B z := fun a => by
    by_cases ha : a ∈ B
    · simp [Forms.int, ha]
    · simp only [Forms.int, if_neg ha, smul_eq_mul, wedgeMap_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  have h2 : ∀ c, Forms.ext c (fun C (_ : S.Point) => K.koszulMap z v C) B z =
      ∑ a, K.row a z * Forms.ext c (Forms.int a m) B z := fun c => by
    simp only [Forms.ext_apply]
    split_ifs with hc
    · rw [← contract_eq_koszulMap K m, Forms.contract_apply]
      simp only [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp
  have hl : K.koszulMap z (wedgeMap col z v) B =
      ∑ a, K.row a z * Forms.int a (fun C (_ : S.Point) => wedgeMap col z v C) B z := by
    rw [← Forms.contract_apply]
    exact (contract_eq_koszulMap K (fun C (_ : S.Point) => wedgeMap col z v C) B z).symm
  rw [hl, wedgeMap_apply]
  simp only [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun c a => col c z * (K.row a z * Forms.ext c (Forms.int a m) B z)),
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single a]
  · simp only [Forms.int_ext, if_true, Pi.sub_apply]
    ring
  · intro c _ hc
    simp only [Forms.int_ext, if_neg hc.symm, Pi.sub_apply, Pi.zero_apply]
    ring
  · exact fun h => absurd (Finset.mem_univ a) h

/-- The multiplication squares to zero. -/
theorem wedgeMap_wedgeMap (z : S.Point) (v : Finset ι → ℂ) :
    wedgeMap col z (wedgeMap col z v) = 0 := by
  refine funext fun B => ?_
  let m : Finset ι → S.Point → ℂ := fun C _ => v C
  have h : ∀ c, Forms.ext c (fun C (_ : S.Point) => wedgeMap col z v C) B z =
      ∑ a, col a z * Forms.ext c (Forms.ext a m) B z := fun c => by
    simp only [Forms.ext_apply (a := c)]
    split_ifs with hc
    · simp only [wedgeMap_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
    · simp
  have anti : ∀ a c, Forms.ext c (Forms.ext a m) B z + Forms.ext a (Forms.ext c m) B z = 0 := by
    intro a c
    simp only [Forms.ext_apply, smul_eq_mul]
    rcases eq_or_ne a c with rfl | hac
    · simp
    by_cases ha : a ∈ B
    · by_cases hc : c ∈ B
      · rw [if_pos hc, if_pos (Finset.mem_erase.2 ⟨hac, ha⟩), if_pos ha,
          if_pos (Finset.mem_erase.2 ⟨hac.symm, hc⟩), Finset.erase_right_comm (a := a) (b := c)]
        set E := (B.erase c).erase a
        have hE : B.erase c = insert a E :=
          (Finset.insert_erase (Finset.mem_erase.2 ⟨hac, ha⟩)).symm
        have hE' : B.erase a = insert c E := by
          rw [show E = (B.erase a).erase c from Finset.erase_right_comm]
          exact (Finset.insert_erase (Finset.mem_erase.2 ⟨hac.symm, hc⟩)).symm
        have haE : a ∉ E := Finset.notMem_erase _ _
        have hcE : c ∉ E := fun h => Finset.notMem_erase c B (Finset.mem_of_mem_erase h)
        have hsplit : ∀ {x y}, y ∉ E →
            Forms.shuffle ({x} : Finset ι) (insert y E) =
              Forms.shuffle {x} {y} * Forms.shuffle {x} E := fun {x y} hy => by
          rw [Finset.insert_eq, Forms.shuffle_union_right _
            (Finset.disjoint_singleton_left.2 hy)]
        rw [hE, hE', hsplit haE, hsplit hcE,
          Forms.shuffle_comm (A := {a}) (B := {c}) (Finset.disjoint_singleton.2 hac)]
        simp only [Finset.card_singleton, mul_one, pow_one]
        ring
      · simp [hc, show c ∉ B.erase a from fun h => hc (Finset.mem_of_mem_erase h)]
    · simp [ha, show a ∉ B.erase c from fun h => ha (Finset.mem_of_mem_erase h)]
  have hdef : wedgeMap col z (wedgeMap col z v) B =
      ∑ c, ∑ a, col c z * col a z * Forms.ext c (Forms.ext a m) B z := by
    rw [wedgeMap_apply]
    simp only [h, Finset.mul_sum, mul_assoc]
  have hneg : wedgeMap col z (wedgeMap col z v) B = -wedgeMap col z (wedgeMap col z v) B := by
    conv_lhs => rw [hdef, Finset.sum_comm]
    rw [hdef, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    linear_combination col c z * col a z * anti a c
  exact self_eq_neg.1 hneg

variable {K col} {k : ℕ} {d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)}

/-- The part without forms of a field is that of the Koszul matrix. -/
def IsExact (K : KoszulData S F ι) (col : ι → S.Point → ℂ)
    (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) : Prop :=
  ∀ z, d ∅ z = K.koszulMap z + wedgeMap col z

/-- With the differential of a Koszul matrix the square has no defect without forms. -/
theorem obstruction_empty (hsum : ∀ z, ∑ a, K.row a z * col a z = F z) (hd : IsExact K col d)
    (A B : Finset ι) (z : S.Point) : K.obstruction d A ∅ z B = 0 := by
  have h0 : ∀ m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ,
      K.total d m ∅ z = d ∅ z (m ∅ z) := fun m => by
    simp [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn, BorelSpace.act, Forms.mul,
      BorelSpace.bracketForm, Forms.ext_apply, Finset.sum_apply]
  simp only [obstruction, Pi.sub_apply, h0, BorelSpace.potentialMul, Pi.smul_apply,
    Forms.single_apply_self, hd z, LinearMap.add_apply, map_add, Pi.add_apply, smul_eq_mul,
    K.koszulMap_koszulMap, wedgeMap_wedgeMap, Pi.zero_apply]
  rw [← hsum z, ← K.koszulMap_wedgeMap_add col z (Pi.single A 1) B]
  ring

/-- Adding corrections that raise the degree by more than `k` to a stage of order `k` gives a
stage of order `j ≤ k + 1`, if for `j = k + 1` they remove the lowest defect. -/
theorem isStage_add_correction (hd : K.IsStage k d)
    {y : Finset (Root n ℓ) → Finset ι → Finset ι → S.Point → ℂ}
    (hy : ∀ T A B, y T A B ∈ S.leftInvariants)
    (hyw : ∀ T A B, S.HasWeight (K.entryChar T A B) (y T A B))
    (hy0 : ∀ T A B, ¬(A.card + (k + 1) ≤ B.card ∧ Odd (T.card + A.card + B.card)) →
      y T A B = 0)
    {j : ℕ} (hj : j ≤ k + 1)
    (heq : k < j → ∀ A : Finset ι, ∀ T z B, B.card = A.card + k →
        K.koszulMap z (fun C => y T A C z) B = (-1 : ℂ) ^ (T.card + 1) *
          (K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z)) :
    K.IsStage j (d + BorelSpace.fieldOfEntries y) := by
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
      have e : (-1 : ℂ) ^ (T.card + A.card + B.card) = -1 := hc.2.neg_one_pow
      have hA : ((-1 : ℂ) ^ A.card) * (-1) ^ A.card = 1 := by rw [← mul_pow]; simp
      have hT : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
      simp only [pow_add] at e
      rw [degree, degree, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one, zpow_natCast]
      simp only [pow_add]
      linear_combination ((-1 : ℂ) ^ K.p₀ * (-1) ^ A.card * (-1) ^ T.card) * e -
        ((-1 : ℂ) ^ K.p₀ * (-1) ^ B.card * ((-1) ^ A.card * (-1) ^ A.card)) * hT -
        ((-1 : ℂ) ^ K.p₀ * (-1) ^ B.card) * hA
  have hraise : S.RaisesBy Finset.card (k + 1) f := fun T A B hB => by
    rw [hf]
    exact hy0 T A B fun h => by omega
  refine ⟨hd.homogeneous.add hhom, fun z A B hB => ?_, fun T hT A B hR => ?_,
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
  have hB' : B.card < A.card + (k + 1) := by omega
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
      (atLeast_restCol hd.homogeneous (raisesBy_restField hd) A).act hraise hhom.parity T z B hB',
      add_zero, BorelSpace.act, Forms.mul_single_empty]
    simp only [LinearMap.id_coe, id_eq]
    rw [BorelSpace.apply_eq_sum_entry]
    simp [koszulMap_single, hf]
  have hdf : K.total d (S.act K.sign K.sign f u) T z B =
      (-1 : ℂ) ^ T.card * K.koszulMap z (fun C => y T A C z) B := by
    rw [total_apply_of_atLeast hd.homogeneous (raisesBy_restField hd) hfu hfu1 T z hB']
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
  · rw [heq (by omega) A T z B heqB, pow_succ]
    have hsq : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
    linear_combination
      -(K.obstruction d A T z B + ∑ C, koszulCoeff K.row z A C * y T C B z) * hsq

/-- A stage with the differential of the Koszul matrix exists in every order, with no other part
with forms that keeps or lowers the exterior degree than the linear changes of the generators. -/
theorem exists_isStage_isExact (hcol : ∀ a, col a ∈ S.leftInvariants)
    (hcolw : ∀ a, S.HasWeight (muCharacter G n ℓ * K.char a) (col a))
    (hsum : ∀ z, ∑ a, K.row a z * col a z = F z) (k : ℕ) :
    ∃ d, K.IsStage k d ∧ IsExact K col d ∧ ∀ T, T ≠ ∅ → ∀ A B, B.card ≤ A.card →
      BorelSpace.entry d T A B = BorelSpace.entry K.changeField T A B := by
  have hempty : ∀ (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ))
      (y : Finset (Root n ℓ) → Finset ι → Finset ι → S.Point → ℂ) z v B,
      (d + BorelSpace.fieldOfEntries y : S.Field _ _) ∅ z v B =
        d ∅ z v B + ∑ A, v A * y ∅ A B z := fun d y z v B => by
    simp [BorelSpace.fieldOfEntries, Finset.sum_apply, mul_comm]
  induction k with
  | zero =>
    have hd := K.isStage_zero_changeField
    set d := K.koszulField + K.changeField with hdd
    let y : Finset (Root n ℓ) → Finset ι → Finset ι → S.Point → ℂ := fun T A B =>
      if T = ∅ ∧ A.card < B.card then
        (fun z => koszulCoeff col z B A) - BorelSpace.entry d ∅ A B else 0
    have hcw : ∀ A B : Finset ι, S.HasWeight (K.entryChar ∅ A B) fun z => koszulCoeff col z B A :=
      fun A B s z => by
        simp only [koszulCoeff, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        by_cases hA : A = B.erase a
        · rw [if_pos hA, if_pos hA, hcolw a s z]
          have hB : K.monomialChar B = K.char a * K.monomialChar A := by
            rw [hA, ← K.monomialChar_insert (Finset.notMem_erase a B), Finset.insert_erase ha]
          simp [entryChar, monomialWeight, hB, Units.val_inv_eq_inv_val]
          field_simp
        · simp [if_neg hA]
    have hcm : ∀ A B : Finset ι, (fun z => koszulCoeff col z B A) ∈ S.leftInvariants :=
      fun A B => by
        have e : (fun z => koszulCoeff col z B A) =
            ∑ a ∈ B, (if A = B.erase a then Forms.shuffle {a} A • col a else 0) := by
          funext z
          simp only [koszulCoeff, Finset.sum_apply]
          exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
        rw [e]
        refine Subalgebra.sum_mem _ fun a _ => ?_
        split_ifs
        · exact Subalgebra.smul_mem _ (hcol a) _
        · exact zero_mem _
    have hdm : ∀ A B, BorelSpace.entry d ∅ A B ∈ S.leftInvariants := fun A B => by
      refine BorelSpace.mem_leftInvariants.2 ⟨hd.homogeneous.entry_mem ∅ A B, fun g z => ?_⟩
      have h := hd.homogeneous.entry_smul ∅ A B (g, 1, 1) z
      rw [BorelSpace.strongIncl_left, BorelSpace.monomialWeight_left, K.monomialChar_left,
        K.monomialChar_left] at h
      simpa using h
    have hdw : ∀ A B, S.HasWeight (K.entryChar ∅ A B) (BorelSpace.entry d ∅ A B) :=
      fun A B s z => by
        have h := hd.homogeneous.entry_smul ∅ A B s z
        have h0 : (K.monomialChar A s : ℂ) ≠ 0 := Units.ne_zero _
        simp only [entryChar, monomialWeight, Finset.prod_empty, one_mul, MonoidHom.mul_apply,
          MonoidHom.inv_apply, Units.val_mul, muCharacter_apply, Units.val_inv_eq_inv_val]
        field_simp
        simpa [monomialWeight, mul_comm, mul_left_comm, mul_assoc] using h
    have hpar : ∀ A B : Finset ι, ¬Odd (A.card + B.card) →
        BorelSpace.entry d ∅ A B = 0 := fun A B h => by
      refine hd.homogeneous.entry_eq_zero ∅ A B fun e => ?_
      have h1 : (-1 : ℂ) ^ (A.card + B.card) = 1 := (Nat.not_odd_iff_even.1 h).neg_one_pow
      have hA : ((-1 : ℂ) ^ A.card) * (-1) ^ A.card = 1 := by rw [← mul_pow]; simp
      have hp : ((-1 : ℂ) ^ K.p₀) ≠ 0 := pow_ne_zero _ (by norm_num)
      simp only [degree, Finset.card_empty, Nat.cast_zero, add_zero, zpow_one, pow_add] at e h1
      have h2 : (-1 : ℂ) ^ B.card = (-1) ^ A.card := by
        linear_combination (-1 : ℂ) ^ A.card * h1 - (-1 : ℂ) ^ B.card * hA
      rw [h2] at e
      have h3 : (2 : ℂ) * ((-1) ^ K.p₀ * (-1) ^ A.card) = 0 := by linear_combination e
      simp at h3
    refine ⟨_, isStage_add_correction (j := 0) hd (y := y) (fun T A B => ?_) (fun T A B => ?_)
      (fun T A B h => ?_) (Nat.zero_le _) fun h => absurd h (lt_irrefl 0), fun z => ?_,
      fun T hT A B _ => funext fun z => ?_⟩
    · simp only [y]
      split_ifs
      · exact sub_mem (hcm A B) (hdm A B)
      · exact zero_mem _
    · simp only [y]
      split_ifs with h
      · obtain ⟨rfl, -⟩ := h
        intro s z
        simp only [Pi.sub_apply, hcw A B s z, hdw A B s z]
        ring
      · exact BorelSpace.hasWeight_zero
    · simp only [y]
      split_ifs with hT
      · obtain ⟨rfl, hAB⟩ := hT
        funext z
        have hodd : ¬Odd (A.card + B.card) := fun ho => h ⟨by omega, by simpa using ho⟩
        have hc : koszulCoeff col z B A = 0 := Finset.sum_eq_zero fun a ha => if_neg fun e =>
          hodd ⟨A.card, by have := Finset.card_erase_add_one ha; rw [← e] at this; omega⟩
        simp [hc, congrFun (hpar A B hodd) z]
      · rfl
    · refine LinearMap.ext fun v => funext fun B => ?_
      rw [hempty, LinearMap.add_apply, Pi.add_apply, BorelSpace.apply_eq_sum_entry,
        map_eq_sum_apply (K.koszulMap z), map_eq_sum_apply (wedgeMap col z), Finset.sum_apply,
        Finset.sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun A _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, koszulMap_single, wedgeMap_single, ← mul_add]
      congr 1
      simp only [y, true_and]
      rcases lt_trichotomy B.card A.card with hlt | heq | hgt
      · rw [hd.lowering z A B hlt, if_neg (by omega), Pi.zero_apply]
        have hc : koszulCoeff col z B A = 0 := Finset.sum_eq_zero fun a ha => if_neg fun e => by
          have := Finset.card_erase_add_one ha; rw [← e] at this; omega
        rw [hc]
      · rw [if_neg (by omega), Pi.zero_apply, congrFun (hpar A B fun ⟨r, hr⟩ => by omega) z,
          K.koszulCoeff_eq_zero z (by omega)]
        have hc : koszulCoeff col z B A = 0 := Finset.sum_eq_zero fun a ha => if_neg fun e => by
          have := Finset.card_erase_add_one ha; rw [← e] at this; omega
        simp [hc]
      · rw [if_pos hgt, K.koszulCoeff_eq_zero z (by omega)]
        simp
    · have hy : y T A B = 0 := if_neg fun h => hT h.1
      have hK := congrFun (K.entry_koszulField_of_ne hT A B) z
      have hf := congrFun (BorelSpace.entry_fieldOfEntries y T A B) z
      simp only [BorelSpace.entry, hdd, hy, Pi.add_apply, LinearMap.add_apply] at hK hf ⊢
      rw [hK, hf]
      simp
  | succ k ih =>
    obtain ⟨d, hd, hE, hkeep⟩ := ih
    obtain ⟨y, hy, hyw, hy0, heq⟩ := exists_correction hd (Fintype.card ι + 1)
    refine ⟨_, isStage_add_correction hd (y := fun T A B => if T = ∅ then 0 else y T A B)
      (fun T A B => ?_) (fun T A B => ?_) (fun T A B h => ?_) le_rfl
      (fun _ A T z B hB => ?_), fun z => ?_, fun T hT A B hAB => ?_⟩
    · split_ifs
      exacts [zero_mem _, hy T A B]
    · split_ifs
      exacts [BorelSpace.hasWeight_zero, hyw T A B]
    · split_ifs
      · rfl
      · refine hy0 T A B fun ⟨hc, hp⟩ => h ⟨by omega, ?_⟩
        obtain ⟨r, hr⟩ := hp
        exact ⟨A.card + r, by omega⟩
    · by_cases hT : T = ∅
      · subst hT
        simp [obstruction_empty hsum hE, show (fun _ : Finset ι => (0 : ℂ)) = 0 from rfl]
      · simp only [if_neg hT]
        exact heq A (by have := A.card_le_univ; omega) T z B hB
    · rw [← hE z]
      refine LinearMap.ext fun v => funext fun B => ?_
      simp [BorelSpace.fieldOfEntries]
    · rw [← hkeep T hT A B hAB]
      funext z
      have hf := congrFun (BorelSpace.entry_fieldOfEntries
        (fun T A B => if T = ∅ then 0 else y T A B) T A B) z
      simp only [BorelSpace.entry, if_neg hT, hy0 T A B fun h => by omega, Pi.add_apply,
        LinearMap.add_apply] at hf ⊢
      rw [hf]
      simp

variable (K col) in
/-- Semi-invariant equations that form a regular sequence, and a semi-invariant second column
with `∑ a b = F`, have a stabilisation whose differential without forms is that of the Koszul
matrix, in which the unipotent radicals fix the generators of the carrier and act on them through
linear changes with functions as coefficients. -/
theorem exists_isKoszulStabilisation_wedge (hcol : ∀ a, col a ∈ S.leftInvariants)
    (hcolw : ∀ a, S.HasWeight (muCharacter G n ℓ * K.char a) (col a))
    (hsum : ∀ z, ∑ a, K.row a z * col a z = F z) :
    ∃ X : MixedFactorization S F, ∃ e : Module.Basis (Finset ι) ℂ X.carrier,
      (∀ h A, X.rep h (e A) = ((K.bottom (strongProj G n ℓ h) *
        ∏ a ∈ A, K.char a (strongProj G n ℓ h) : ℂˣ) : ℂ) • e A) ∧
      (∀ A, X.sign (e A) = (-1 : ℂ) ^ (K.p₀ + A.card) • e A) ∧
      (∀ z A A', e.repr (X.diff ∅ z (e A)) A' =
        koszulCoeff K.row z A A' + koszulCoeff col z A' A) ∧
      ∃ c : Root n ℓ → ι → ι → S.Point → ℂ,
        (∀ r z A A', A'.card ≤ A.card → e.repr (X.diff {r} z (e A)) A' =
          Forms.extInt (c r) (fun C _ => (Pi.single A 1 : Finset ι → ℂ) C) A' z) ∧
        ∀ T, 1 < T.card → ∀ z A A', A'.card ≤ A.card → e.repr (X.diff T z (e A)) A' = 0 := by
  classical
  obtain ⟨d, hd, hex, hkeep⟩ := exists_isStage_isExact hcol hcolw hsum (Fintype.card ι + 1)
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
  · intro h A
    rw [Pi.basisFun_apply]
    show K.rep h (Pi.single A 1) = _
    rw [diagRep_single]
    simp [monomialChar, MonoidHom.finsetProd_apply]
  · intro A
    rw [Pi.basisFun_apply]
    exact diagSign_single A
  · intro z A A'
    rw [Pi.basisFun_apply, Pi.basisFun_repr]
    show (d ∅ z) (Pi.single A 1) A' = _
    rw [hex z, LinearMap.add_apply, Pi.add_apply, koszulMap_single, wedgeMap_single]
  · refine ⟨K.lieCoeff, fun r z A A' hA => ?_, fun T hT z A A' hA => ?_⟩
    · rw [Pi.basisFun_apply, Pi.basisFun_repr]
      exact (congrFun (hkeep {r} (Finset.singleton_ne_empty r) A A' hA) z).trans
        (K.entry_changeField_singleton r A A' z)
    · rw [Pi.basisFun_apply, Pi.basisFun_repr]
      refine (congrFun (hkeep T (fun h => by simp [h] at hT) A A' hA) z).trans ?_
      rw [K.entry_changeField_eq_zero fun h => by omega]
      rfl

end KoszulData

end OblomkovRozansky
