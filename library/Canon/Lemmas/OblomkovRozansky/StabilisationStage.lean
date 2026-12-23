/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.StabilisationOperators
import Canon.OblomkovRozansky.Generators

/-!
# Partial stabilisations of a Koszul complex

Semi-invariant equations, the characters of their generators and a potential in their ideal give
the Koszul complex on `Finset ι → ℂ`.  A stage of order `k` of its stabilisation is a homogeneous
field of degree one whose lowering part is the contraction, whose corrections raise a filtration,
and whose square differs from the potential only in Koszul degrees raised by at least `k`.

## Main definitions

* `OblomkovRozansky.KoszulData`: the input.
* `OblomkovRozansky.KoszulData.obstruction`, `OblomkovRozansky.KoszulData.IsStage`.

## Main results

* `OblomkovRozansky.KoszulData.totalOp_obstruction`: the square commutes with the total operator.
-/

noncomputable section

open MatrixFactorization

namespace OblomkovRozansky

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- The character `μ` of `G × T^ℓ × T_sc`. -/
def muCharacter (G : Type) [Group G] (n ℓ : ℕ) : StrongGroup G n ℓ →* ℂˣ :=
  (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))

@[simp] theorem muCharacter_apply (s : StrongGroup G n ℓ) : muCharacter G n ℓ s = s.2.2.2 :=
  rfl

/-- Semi-invariant equations with the characters of their generators, and a potential in their
ideal, from which a stabilisation of their Koszul complex is built. -/
structure KoszulData (S : BorelSpace G R₀ n ℓ) (F : S.Point → ℂ) (ι : Type) [Fintype ι]
    [LinearOrder ι] where
  /-- The equations. -/
  row : ι → S.Point → ℂ
  /-- The characters of the generators. -/
  char : ι → StrongGroup G n ℓ →* ℂˣ
  /-- The character of the bottom generator. -/
  bottom : StrongGroup G n ℓ →* ℂˣ
  /-- The parity of the bottom generator. -/
  p₀ : ℕ
  row_mem : ∀ a, row a ∈ S.leftInvariants
  row_weight : ∀ a, S.HasWeight (muCharacter G n ℓ * (char a)⁻¹) (row a)
  char_left : ∀ a (g : G), char a (g, 1, 1) = 1
  bottom_left : ∀ g : G, bottom (g, 1, 1) = 1
  char_regular : ∀ a, (fun h => (char a (strongProj G n ℓ h) : ℂ)) ∈ equivGroupRing R₀ n ℓ
  bottom_regular : (fun h => (bottom (strongProj G n ℓ h) : ℂ)) ∈ equivGroupRing R₀ n ℓ
  /-- An order of the equations. -/
  order : List ι
  order_nodup : order.Nodup
  mem_order : ∀ a, a ∈ order
  regular : RingTheory.Sequence.IsWeaklyRegular S.leftInvariants
    (order.map fun a => (⟨row a, row_mem a⟩ : S.leftInvariants))
  potential_mem : F ∈ S.leftInvariants
  potential_mem_ideal : (⟨F, potential_mem⟩ : S.leftInvariants) ∈
    Ideal.span (Set.range fun a => (⟨row a, row_mem a⟩ : S.leftInvariants))
  potential_weight : S.HasWeight (muCharacter G n ℓ ^ 2) F
  lie_potential : ∀ a, S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) a F = 0
  /-- The degrees by which the linear parts are triangular. -/
  level : ι → ℕ
  lie_row : ∀ r b, ∃ C : ι → S.Point → ℂ, (∀ c, C c ∈ S.leftInvariants) ∧
    (∀ c, ¬level b < level c → C c = 0) ∧
    S.lie (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) r (row b) = ∑ c, C c * row c

namespace KoszulData

variable {S : BorelSpace G R₀ n ℓ} {F : S.Point → ℂ} {ι : Type} [Fintype ι] [LinearOrder ι]
  (K : KoszulData S F ι)

/-- The character of the monomial `θ^A`. -/
def monomialChar (A : Finset ι) : StrongGroup G n ℓ →* ℂˣ :=
  K.bottom * ∏ a ∈ A, K.char a

theorem monomialChar_left (A : Finset ι) (g : G) : K.monomialChar A (g, 1, 1) = 1 := by
  simp [monomialChar, MonoidHom.finsetProd_apply, K.bottom_left, K.char_left]

theorem monomialChar_insert {a : ι} {A : Finset ι} (h : a ∉ A) :
    K.monomialChar (insert a A) = K.char a * K.monomialChar A := by
  rw [monomialChar, monomialChar, Finset.prod_insert h]
  refine MonoidHom.ext fun s => ?_
  exact mul_left_comm (K.bottom s) (K.char a s) _

/-- The parity of the monomial `θ^A`. -/
def degree (A : Finset ι) : ℕ :=
  K.p₀ + A.card

/-- The representation on the monomials. -/
abbrev rep : Representation ℂ (EquivGroup G n ℓ) (Finset ι → ℂ) :=
  diagRep K.monomialChar

/-- The parity on the monomials. -/
abbrev sign : (Finset ι → ℂ) →ₗ[ℂ] Finset ι → ℂ :=
  diagSign K.degree

theorem isRationalRep : IsRationalRep R₀ K.rep := by
  refine isRationalRep_diagRep fun A => ?_
  convert (equivGroupRing R₀ n ℓ).mul_mem K.bottom_regular
    ((equivGroupRing R₀ n ℓ).prod_mem (t := A) fun a _ => K.char_regular a) using 1
  funext h
  simp [monomialChar, MonoidHom.finsetProd_apply, Finset.prod_apply]

/-- The constant cochain of a vector. -/
abbrev const (v : Finset ι → ℂ) : Finset (Root n ℓ) → S.Point → Finset ι → ℂ :=
  Forms.single ∅ fun _ => v

/-- The total operator of a field. -/
abbrev total (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) :
    (Finset (Root n ℓ) → S.Point → Finset ι → ℂ) →
      Finset (Root n ℓ) → S.Point → Finset ι → ℂ :=
  S.totalOp K.rep K.sign d

/-- The Koszul differential at a point. -/
def koszulMap (z : S.Point) : (Finset ι → ℂ) →ₗ[ℂ] Finset ι → ℂ where
  toFun v B := Forms.contract K.row (fun C _ => v C) B z
  map_add' v w := by
    funext B
    simp only [Forms.contract_apply, Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    by_cases h : a ∈ B <;> simp [Forms.int, h, mul_add]
  map_smul' c v := by
    funext B
    simp only [Forms.contract_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a ∈ B <;> simp [Forms.int, h, mul_left_comm]

theorem koszulMap_apply (z : S.Point) (v : Finset ι → ℂ) (B : Finset ι) :
    K.koszulMap z v B = ∑ a, K.row a z * if a ∈ B then 0 else
      Forms.shuffle {a} B * v (insert a B) := by
  show Forms.contract K.row (fun C _ => v C) B z = _
  simp [Forms.contract_apply, Forms.int]

theorem contract_eq_koszulMap (m : Finset ι → S.Point → ℂ) (B : Finset ι) (z : S.Point) :
    Forms.contract K.row m B z = K.koszulMap z (fun C => m C z) B := by
  simp [koszulMap_apply, Forms.contract_apply, Forms.int]

theorem koszulMap_koszulMap (z : S.Point) (v : Finset ι → ℂ) :
    K.koszulMap z (K.koszulMap z v) = 0 := by
  funext B
  have h := congrFun (congrFun (Forms.contract_contract K.row fun C (_ : S.Point) => v C) B) z
  rwa [contract_eq_koszulMap] at h

theorem koszulMap_single (z : S.Point) (A B : Finset ι) :
    K.koszulMap z (Pi.single A 1) B = koszulCoeff K.row z A B := by
  rw [koszulMap_apply, koszulCoeff, ← Finset.sum_subset (Finset.subset_univ A) fun a _ ha => ?_]
  · refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hB : B = A.erase a
    · subst hB
      simp [Finset.insert_erase ha, mul_comm]
    · rw [if_neg hB]
      by_cases haB : a ∈ B
      · simp [haB]
      · have hne : insert a B ≠ A := fun e => hB (e ▸ (Finset.erase_insert haB).symm)
        simp [haB, hne]
  · by_cases haB : a ∈ B
    · simp [haB]
    · have hne : insert a B ≠ A := fun e => ha (e ▸ Finset.mem_insert_self a B)
      simp [haB, hne]

/-- The Koszul differential lowers the number of generators by one. -/
theorem koszulCoeff_eq_zero (z : S.Point) {A B : Finset ι} (h : B.card + 1 ≠ A.card) :
    koszulCoeff K.row z A B = 0 :=
  Finset.sum_eq_zero fun a ha => if_neg fun e => h (by
    rw [e, Finset.card_erase_add_one ha])

/-- The field of the Koszul differential. -/
def koszulField : S.Field (Finset ι → ℂ) (Finset ι → ℂ) :=
  Forms.single ∅ K.koszulMap

theorem entry_koszulField_empty (A B : Finset ι) :
    BorelSpace.entry K.koszulField ∅ A B = fun z => koszulCoeff K.row z A B :=
  funext fun z => by
    simp [BorelSpace.entry, koszulField, Forms.single_apply_self, koszulMap_single]

theorem entry_koszulField_of_ne {T : Finset (Root n ℓ)} (hT : T ≠ ∅) (A B : Finset ι) :
    BorelSpace.entry K.koszulField T A B = 0 :=
  funext fun z => by simp [BorelSpace.entry, koszulField, Forms.single_apply_ne hT]

theorem koszulCoeff_mem (A B : Finset ι) :
    (fun z => koszulCoeff K.row z A B) ∈ S.leftInvariants := by
  have e : (fun z => koszulCoeff K.row z A B) =
      ∑ a ∈ A, (if B = A.erase a then Forms.shuffle {a} B • K.row a else 0) := by
    funext z
    simp only [koszulCoeff, Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
  rw [e]
  refine Subalgebra.sum_mem _ fun a _ => ?_
  split_ifs
  · exact Subalgebra.smul_mem _ (K.row_mem a) _
  · exact zero_mem _

theorem hasWeight_koszulCoeff (A B : Finset ι) :
    S.HasWeight (muCharacter G n ℓ * K.monomialChar B * (K.monomialChar A)⁻¹)
      fun z => koszulCoeff K.row z A B := by
  intro s z
  simp only [koszulCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases hB : B = A.erase a
  · rw [if_pos hB, if_pos hB, K.row_weight a s z]
    have hA : K.monomialChar A = K.char a * K.monomialChar B := by
      rw [hB, ← K.monomialChar_insert (Finset.notMem_erase a A), Finset.insert_erase ha]
    simp [hA, Units.val_inv_eq_inv_val]
    field_simp
  · simp [if_neg hB]

theorem isHomogeneous_koszulField :
    S.IsHomogeneous K.rep K.sign K.rep K.sign 1 K.koszulField := by
  refine BorelSpace.isHomogeneous_of_entry (fun T A B => ?_) (fun T A B s z => ?_)
    fun T A B h => ?_
  · by_cases hT : T = ∅
    · subst hT
      rw [entry_koszulField_empty]
      exact (BorelSpace.mem_leftInvariants.1 (K.koszulCoeff_mem A B)).1
    · rw [K.entry_koszulField_of_ne hT]
      exact zero_mem _
  · by_cases hT : T = ∅
    · subst hT
      rw [entry_koszulField_empty]
      simp [K.hasWeight_koszulCoeff A B s z, Units.val_inv_eq_inv_val]
      field_simp
    · simp [K.entry_koszulField_of_ne hT]
  · by_cases hT : T = ∅
    · subst hT
      rw [entry_koszulField_empty]
      funext z
      refine K.koszulCoeff_eq_zero z fun e => h ?_
      simp [degree, ← e]
      ring
    · exact K.entry_koszulField_of_ne hT A B

/-- A monomial `B` that a correction can reach from `A`. -/
def Raises (A B : Finset ι) : Prop :=
  A.card < B.card ∨ (A.card = B.card ∧ ∑ a ∈ A, K.level a < ∑ a ∈ B, K.level a)

/-- The difference of the square and the potential on a coordinate vector. -/
def obstruction (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) (A : Finset ι) :
    Finset (Root n ℓ) → S.Point → Finset ι → ℂ :=
  K.total d (K.total d (const (Pi.single A 1))) - S.potentialMul F (const (Pi.single A 1))

/-- A partial stabilisation: the square is correct below the degrees raised by `k`. -/
structure IsStage (k : ℕ) (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) : Prop where
  homogeneous : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d
  lowering : ∀ z A B, B.card < A.card →
    BorelSpace.entry d ∅ A B z = koszulCoeff K.row z A B
  correction : ∀ T, T ≠ ∅ → ∀ A B, ¬K.Raises A B → BorelSpace.entry d T A B = 0
  square : ∀ T z A B, B.card < A.card + k → K.obstruction d A T z B = 0

variable {K} {k : ℕ} {d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)}

omit [Fintype ι] [LinearOrder ι] in
theorem const_mem (v : Finset ι → ℂ) :
    (const v : Finset (Root n ℓ) → S.Point → Finset ι → ℂ) ∈ S.cochains (Finset ι → ℂ) :=
  BorelSpace.const_mem_cochains v

theorem total_mem (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ} (hm : m ∈ S.cochains (Finset ι → ℂ)) :
    K.total d m ∈ S.cochains (Finset ι → ℂ) :=
  add_mem (BorelSpace.ceOn_mem_cochains K.isRationalRep hm)
    (BorelSpace.act_mem_cochains hd.regular hm)

theorem total_add {m m' : Finset (Root n ℓ) → S.Point → Finset ι → ℂ}
    (hm : m ∈ S.cochains (Finset ι → ℂ)) (hm' : m' ∈ S.cochains (Finset ι → ℂ)) :
    K.total d (m + m') = K.total d m + K.total d m' := by
  simp only [total, BorelSpace.totalOp, BorelSpace.ce,
    BorelSpace.ceOn_add K.isRationalRep hm hm', BorelSpace.act_add]
  abel

theorem total_smul (c : ℂ) {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ}
    (hm : m ∈ S.cochains (Finset ι → ℂ)) : K.total d (c • m) = c • K.total d m := by
  simp only [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_smul K.isRationalRep c hm,
    BorelSpace.act_smul, smul_add]

theorem total_sub {m m' : Finset (Root n ℓ) → S.Point → Finset ι → ℂ}
    (hm : m ∈ S.cochains (Finset ι → ℂ)) (hm' : m' ∈ S.cochains (Finset ι → ℂ)) :
    K.total d (m - m') = K.total d m - K.total d m' := by
  simp only [total, BorelSpace.totalOp, BorelSpace.ce,
    BorelSpace.ceOn_sub K.isRationalRep hm hm', BorelSpace.act_sub]
  abel

variable (K) in
theorem ce_const (v : Finset ι → ℂ) : S.ce K.rep (const v) = 0 := by
  rw [BorelSpace.ce, BorelSpace.ceOn_single_empty]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : S.lie K.rep a (fun _ : S.Point => v) = 0 := by
    funext z B
    rw [BorelSpace.lie_diagRep a (const_mem_regularMaps v) z B, BorelSpace.lie]
    simp only [Pi.zero_apply]
    rw [show (fun t => S.mapRep (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
        (rootSubgroup (G := G) a t) fun _ : S.Point => v B) =
        fun _ => (fun _ : S.Point => v B) from funext fun t => funext fun y => by simp,
      curveDeriv_const]
    rfl
  rw [h]
  funext T z
  simp [Forms.ext_apply, Forms.single]

theorem total_const (v : Finset ι → ℂ) (T : Finset (Root n ℓ)) (z : S.Point) :
    K.total d (const v) T z = d T z v := by
  rw [total, BorelSpace.totalOp, K.ce_const, zero_add, BorelSpace.act_single_const]

omit [Fintype ι] [LinearOrder ι] in
theorem potentialMul_eq (m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ) :
    S.potentialMul F m = Forms.scalarMul (Forms.single ∅ F) m := by
  rw [Forms.single_empty_scalarMul]
  rfl

theorem potential_cochain (K : KoszulData S F ι) : Forms.single ∅ F ∈ S.cochains ℂ :=
  BorelSpace.single_mem_cochains ∅
    (regularMaps_complex.2 (BorelSpace.mem_leftInvariants.1 K.potential_mem).1)

theorem potentialMul_mem {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ}
    (hm : m ∈ S.cochains (Finset ι → ℂ)) (K : KoszulData S F ι) :
    S.potentialMul F m ∈ S.cochains (Finset ι → ℂ) := by
  rw [potentialMul_eq]
  exact BorelSpace.scalarMul_mem_cochains K.potential_cochain hm

theorem obstruction_mem (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d) (A : Finset ι) :
    K.obstruction d A ∈ S.cochains (Finset ι → ℂ) :=
  sub_mem (total_mem hd (total_mem hd (const_mem _))) (potentialMul_mem (const_mem _) K)

/-- The total operator commutes with the potential. -/
theorem total_potentialMul (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ} (hm : m ∈ S.cochains (Finset ι → ℂ)) :
    K.total d (S.potentialMul F m) = S.potentialMul F (K.total d m) := by
  have hce : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.single ∅ F) = 0 := by
    rw [BorelSpace.ce, BorelSpace.ceOn_single_empty]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [K.lie_potential a]
    funext T z
    simp [Forms.ext_apply, Forms.single]
  have hts : Forms.totalSign (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (Forms.single (∅ : Finset (Root n ℓ)) F) = Forms.single ∅ F := by
    funext T z
    by_cases hT : T = ∅
    · simp [Forms.totalSign, hT]
    · simp [Forms.totalSign, Forms.single_apply_ne hT]
  rw [potentialMul_eq, total, EquivariantFactorization.totalOp_scalarMul K.isRationalRep
    diagSign_diagSign hd.parity K.potential_cochain hm, hce, hts, potentialMul_eq]
  simp [Forms.scalarMul]

/-- The field of the obstructions. -/
def obstructionField (K : KoszulData S F ι) (d : S.Field (Finset ι → ℂ) (Finset ι → ℂ)) :
    S.Field (Finset ι → ℂ) (Finset ι → ℂ) :=
  BorelSpace.fieldOfEntries fun T A B z => K.obstruction d A T z B

theorem entry_obstructionField (T : Finset (Root n ℓ)) (A B : Finset ι) :
    BorelSpace.entry (K.obstructionField d) T A B = fun z => K.obstruction d A T z B :=
  BorelSpace.entry_fieldOfEntries _ _ _ _

variable (K) in
theorem totalSign_total (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ} (hm : m ∈ S.cochains (Finset ι → ℂ)) :
    Forms.totalSign K.sign (K.total d m) = -K.total d (Forms.totalSign K.sign m) := by
  simp only [total, BorelSpace.totalOp]
  rw [Forms.totalSign_add, BorelSpace.ce, BorelSpace.totalSign_ceOn K.isRationalRep
    (fun h v => diagSign_diagRep h v) hm, BorelSpace.totalSign_act diagSign_diagSign hd.parity]
  simp [BorelSpace.ce]
  abel

theorem obstruction_eq_zero_of_parity (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    (T : Finset (Root n ℓ)) (A B : Finset ι) (z : S.Point)
    (h : (-1 : ℂ) ^ K.degree B ≠ (-1 : ℂ) ^ T.card * (-1) ^ K.degree A) :
    K.obstruction d A T z B = 0 := by
  have hc : Forms.totalSign K.sign (const (Pi.single A 1)) =
      (-1 : ℂ) ^ K.degree A • (const (Pi.single A 1) :
        Finset (Root n ℓ) → S.Point → Finset ι → ℂ) := by
    funext U y
    by_cases hU : U = ∅
    · simp [Forms.totalSign, hU, Forms.single_apply_self, diagSign_single]
    · simp [Forms.totalSign, Forms.single_apply_ne hU]
  have h1 : Forms.totalSign K.sign (K.total d (K.total d (const (Pi.single A 1)))) =
      (-1 : ℂ) ^ K.degree A • K.total d (K.total d (const (Pi.single A 1))) := by
    rw [K.totalSign_total hd (total_mem hd (const_mem _)), K.totalSign_total hd (const_mem _), hc,
      total_smul _ (const_mem _), ← neg_smul, total_smul _ (total_mem hd (const_mem _)), neg_smul,
      neg_neg]
  have h2 : Forms.totalSign K.sign (K.obstruction d A) =
      (-1 : ℂ) ^ K.degree A • K.obstruction d A := by
    have hF : Forms.totalSign K.sign (S.potentialMul F (const (Pi.single A 1))) =
        (-1 : ℂ) ^ K.degree A • S.potentialMul F (const (Pi.single A 1)) := by
      funext U y
      have := congrFun (congrFun hc U) y
      simp only [Forms.totalSign, BorelSpace.potentialMul, Pi.smul_apply, map_smul] at this ⊢
      rw [smul_comm, this, smul_comm]
    rw [obstruction, smul_sub, ← h1, ← hF]
    funext U y
    simp [Forms.totalSign, smul_sub]
  have e := congrFun (congrFun (congrFun h2 T) z) B
  simp only [Forms.totalSign, Pi.smul_apply, smul_eq_mul, diagSign_apply] at e
  refine (mul_eq_zero.1 (?_ : ((-1 : ℂ) ^ K.degree B - (-1 : ℂ) ^ T.card * (-1) ^ K.degree A) *
    K.obstruction d A T z B = 0)).resolve_left (sub_ne_zero.2 h)
  have hT : ((-1 : ℂ) ^ T.card) * (-1) ^ T.card = 1 := by rw [← mul_pow]; simp
  linear_combination (-1 : ℂ) ^ T.card * e -
    (-1 : ℂ) ^ K.degree B * K.obstruction d A T z B * hT

theorem obstruction_smul (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    (T : Finset (Root n ℓ)) (A B : Finset ι) (s : StrongGroup G n ℓ) (z : S.Point) :
    K.obstruction d A T (strongIncl G n ℓ s • z) B * (K.monomialChar A s : ℂ) =
      (monomialWeight G T s : ℂ) * (s.2.2.2 : ℂ) ^ 2 * (K.monomialChar B s : ℂ) *
        K.obstruction d A T z B := by
  have hμ : (s.2.2.2 : ℂ) ≠ 0 := Units.ne_zero _
  have hformTotal : ∀ {m}, m ∈ S.cochains (Finset ι → ℂ) →
      K.total d (S.formRep K.rep s m) = (s.2.2.2 : ℂ) • S.formRep K.rep s (K.total d m) :=
    fun {m} hm => by
      simp only [total, BorelSpace.totalOp, BorelSpace.ce,
        BorelSpace.ceOn_formRep s K.isRationalRep _ hm,
        BorelSpace.act_formRep s diagSign_diagSign hd m, zpow_one, BorelSpace.formRep_add,
        smul_add]
  have hc : S.formRep K.rep s (const (Pi.single A 1)) =
      (K.monomialChar A s : ℂ) • (const (Pi.single A 1) :
        Finset (Root n ℓ) → S.Point → Finset ι → ℂ) := by
    funext U y
    by_cases hU : U = ∅
    · subst hU
      simp [BorelSpace.formRep, Forms.single_apply_self, diagRep_single, strongProj_strongIncl]
    · simp [BorelSpace.formRep, Forms.single_apply_ne hU]
  have h2 : (s.2.2.2 : ℂ) ^ 2 • S.formRep K.rep s (K.obstruction d A) =
      (K.monomialChar A s : ℂ) • K.obstruction d A := by
    have h1 := hformTotal (total_mem hd (const_mem (S := S) (Pi.single A 1)))
    have h0 := hformTotal (const_mem (S := S) (Pi.single A 1))
    rw [hc, total_smul _ (const_mem _)] at h0
    have hF : (s.2.2.2 : ℂ) ^ 2 • S.formRep K.rep s (S.potentialMul F (const (Pi.single A 1))) =
        (K.monomialChar A s : ℂ) • S.potentialMul F (const (Pi.single A 1)) := by
      funext U y
      have hy := congrFun (congrFun hc U) y
      simp only [BorelSpace.formRep, BorelSpace.potentialMul, Pi.smul_apply,
        BorelSpace.mapRep_apply, map_smul] at hy ⊢
      have hFy := K.potential_weight s ((strongIncl G n ℓ s)⁻¹ • y)
      rw [smul_inv_smul] at hFy
      rw [smul_comm (monomialWeight G U s : ℂ), hy, hFy, smul_smul, smul_smul, smul_smul]
      congr 1
      simp
      ring
    have h3 : (s.2.2.2 : ℂ) • (s.2.2.2 : ℂ) • S.formRep K.rep s
        (K.total d (K.total d (const (Pi.single A 1)))) =
        (K.monomialChar A s : ℂ) • K.total d (K.total d (const (Pi.single A 1))) := by
      rw [← h1, ← total_smul _ (BorelSpace.formRep_mem_cochains s (total_mem hd (const_mem _))),
        ← h0, total_smul _ (total_mem hd (const_mem _))]
    rw [smul_smul, ← sq] at h3
    rw [obstruction, BorelSpace.formRep_sub, smul_sub, smul_sub, hF, h3]
  have e := congrFun (congrFun (congrFun h2 T) (strongIncl G n ℓ s • z)) B
  simp only [Pi.smul_apply, BorelSpace.formRep, BorelSpace.mapRep_apply, inv_smul_smul,
    smul_eq_mul, diagRep_apply, strongProj_strongIncl] at e
  linear_combination -e

theorem isHomogeneous_obstructionField (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d) :
    S.IsHomogeneous K.rep K.sign K.rep K.sign 2 (K.obstructionField d) := by
  refine BorelSpace.isHomogeneous_of_entry (fun T A B => ?_) (fun T A B s z => ?_)
    fun T A B h => ?_
  · rw [entry_obstructionField]
    exact regularMaps_complex.1
      (linearMap_comp_mem_regularMaps (LinearMap.proj B) (obstruction_mem hd A T))
  · rw [entry_obstructionField]
    exact_mod_cast obstruction_smul hd T A B s z
  · rw [entry_obstructionField]
    funext z
    refine obstruction_eq_zero_of_parity hd T A B z fun e => h ?_
    rw [e, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast]
    norm_num

theorem obstruction_mem_leftInvariants (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    (T : Finset (Root n ℓ)) (A B : Finset ι) :
    (fun z => K.obstruction d A T z B) ∈ S.leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => ?_⟩
  · exact regularMaps_complex.1
      (linearMap_comp_mem_regularMaps (LinearMap.proj B) (obstruction_mem hd A T))
  · have h := obstruction_smul hd T A B (g, 1, 1) z
    rw [BorelSpace.strongIncl_left, BorelSpace.monomialWeight_left, K.monomialChar_left,
      K.monomialChar_left] at h
    simpa using h

/-- The square less the potential is the action of the field of obstructions. -/
theorem total_total_sub (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d)
    {m : Finset (Root n ℓ) → S.Point → Finset ι → ℂ} (hm : m ∈ S.cochains (Finset ι → ℂ)) :
    K.total d (K.total d m) - S.potentialMul F m =
      S.act K.sign K.sign (K.obstructionField d) m := by
  have hconst : ∀ v : Finset ι → ℂ, K.total d (K.total d (const v)) - S.potentialMul F (const v) =
      S.act K.sign K.sign (K.obstructionField d) (const v) := by
    intro v
    have hv : (const v : Finset (Root n ℓ) → S.Point → Finset ι → ℂ) =
        ∑ A, v A • const (Pi.single A 1) := by
      funext U y B
      by_cases hU : U = ∅
      · simp [hU, Forms.single_apply_self, Finset.sum_apply, Pi.single_apply]
      · simp [Forms.single_apply_ne hU, Finset.sum_apply]
    have hmem : ∀ A, v A • (const (Pi.single A 1) :
        Finset (Root n ℓ) → S.Point → Finset ι → ℂ) ∈ S.cochains (Finset ι → ℂ) := fun A =>
      Submodule.smul_mem _ _ (const_mem _)
    have hsum : ∀ s : Finset (Finset ι), K.total d (∑ A ∈ s, v A • const (Pi.single A 1)) =
        ∑ A ∈ s, v A • K.total d (const (Pi.single A 1)) := fun s => by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (congrArg _ (zero_smul ℂ (const 0)).symm).trans
          ((total_smul 0 (const_mem 0)).trans (zero_smul _ _))
      | insert A s hA ih =>
        rw [Finset.sum_insert hA, Finset.sum_insert hA,
          total_add (hmem A) (Submodule.sum_mem _ fun B _ => hmem B),
          total_smul _ (const_mem _), ih]
    have hsum2 : ∀ s : Finset (Finset ι),
        K.total d (∑ A ∈ s, v A • K.total d (const (Pi.single A 1))) =
          ∑ A ∈ s, v A • K.total d (K.total d (const (Pi.single A 1))) := fun s => by
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact (congrArg _ (zero_smul ℂ (const 0)).symm).trans
          ((total_smul 0 (const_mem 0)).trans (zero_smul _ _))
      | insert A s hA ih =>
        rw [Finset.sum_insert hA, Finset.sum_insert hA,
          total_add (Submodule.smul_mem _ _ (total_mem hd (const_mem _)))
            (Submodule.sum_mem _ fun B _ => Submodule.smul_mem _ _ (total_mem hd (const_mem _))),
          total_smul _ (total_mem hd (const_mem _)), ih]
    funext T z B
    rw [hv, hsum, hsum2, ← hv, BorelSpace.act_single_const, BorelSpace.apply_eq_sum_entry]
    simp only [entry_obstructionField, obstruction, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, BorelSpace.potentialMul, mul_sub, Finset.sum_sub_distrib]
    congr 1
    by_cases hT : T = ∅
    · subst hT
      simp [Forms.single_apply_self, Pi.single_apply, mul_comm]
    · simp [Forms.single_apply_ne hT]
  refine BorelSpace.cochains_induction (P := fun m => K.total d (K.total d m) -
    S.potentialMul F m = S.act K.sign K.sign (K.obstructionField d) m) hm ?_
    (fun x y hx hy ex ey => ?_) fun α hα v => ?_
  · have h0 : K.total d 0 = 0 := by
      simp [total, BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ceOn_zero K.isRationalRep]
    rw [h0, h0, BorelSpace.act_zero]
    funext T z
    simp [BorelSpace.potentialMul]
  · rw [total_add hx hy, total_add (total_mem hd hx) (total_mem hd hy), BorelSpace.act_add,
      ← ex, ← ey]
    funext T z
    simp [BorelSpace.potentialMul]
    abel
  · have hv := BorelSpace.const_mem_cochains (S := S) v
    have hts := BorelSpace.totalSign_mem_cochains (LinearMap.id : ℂ →ₗ[ℂ] ℂ) hα
    have hce : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α ∈ S.cochains ℂ :=
      BorelSpace.ceOn_mem_cochains isRationalRep_trivial hα
    rw [BorelSpace.act_scalarMul diagSign_diagSign (isHomogeneous_obstructionField hd).parity,
      ← hconst v]
    rw [total, EquivariantFactorization.totalOp_scalarMul K.isRationalRep diagSign_diagSign
      hd.parity hα hv]
    show K.total d _ - _ = _
    rw [total_add (BorelSpace.scalarMul_mem_cochains hce hv)
      (BorelSpace.scalarMul_mem_cochains hts (total_mem hd hv))]
    simp only [total]
    rw [EquivariantFactorization.totalOp_scalarMul K.isRationalRep diagSign_diagSign hd.parity
        hce hv, EquivariantFactorization.totalOp_scalarMul K.isRationalRep diagSign_diagSign
        hd.parity hts (total_mem hd hv)]
    have e₁ : S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ)
        (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) = 0 :=
      BorelSpace.ceOn_ceOn isRationalRep_trivial hα
    have e₂ : Forms.totalSign LinearMap.id (S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) α) =
        -S.ce (1 : Representation ℂ (EquivGroup G n ℓ) ℂ) (Forms.totalSign LinearMap.id α) :=
      BorelSpace.totalSign_ceOn isRationalRep_trivial (fun _ _ => rfl) hα
    have e₃ : Forms.totalSign LinearMap.id (Forms.totalSign LinearMap.id α) = α := by
      rw [← Forms.parityTwist_one, ← Forms.parityTwist_one, Forms.parityTwist_parityTwist]
    have e₄ : Forms.parityTwist 2 α = α := by
      funext U y
      simp [Forms.parityTwist]
    have e₅ : Forms.scalarMul α (S.potentialMul F (const v)) =
        S.potentialMul F (Forms.scalarMul α (const v)) := Forms.scalarMul_smul α F _
    rw [e₁, e₂, e₃, e₄]
    simp only [Forms.scalarMul, Forms.zero_mul, Forms.neg_mul, Forms.mul_sub] at e₅ ⊢
    rw [e₅]
    abel

/-- The total operator carries the obstruction to the obstruction field of the differential. -/
theorem totalOp_obstruction (hd : S.IsHomogeneous K.rep K.sign K.rep K.sign 1 d) (A : Finset ι) :
    K.total d (K.obstruction d A) =
      S.act K.sign K.sign (K.obstructionField d) (K.total d (const (Pi.single A 1))) := by
  rw [← total_total_sub hd (total_mem hd (const_mem _)), obstruction,
    total_sub (total_mem hd (total_mem hd (const_mem _))) (potentialMul_mem (const_mem _) K),
    total_potentialMul hd (const_mem _)]

end KoszulData

end OblomkovRozansky
