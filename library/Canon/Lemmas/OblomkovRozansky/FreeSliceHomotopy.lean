/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.FilteredBijective
import Canon.Lemmas.OblomkovRozansky.FormsContraction
import Canon.Lemmas.OblomkovRozansky.FreeSliceRestriction

/-!
# The contraction of a free slice on the forms of a factorisation

The total operator of a factorisation and the contraction of a free slice have as anticommutator
the Euler operator plus the number of generators of the first copy with positive weights, up to
operators that raise a finite filtration: that of the factorisation lowered by the number of
generators of the second copy.  So on the weight forms that restrict to zero on the section this
anticommutator is bijective, and a cycle there is a boundary.

## Main definitions

* `MatrixFactorization.BorelSpace.FreeSlice.contract`: the contraction.

## Main results

* `MatrixFactorization.BorelSpace.FreeSlice.IsSection.exists_total_eq`: cycles that restrict to
  zero are boundaries.
-/

noncomputable section

open Matrix OblomkovRozansky

namespace MatrixFactorization.BorelSpace

variable {n ℓ : ℕ} {G G' : Type} [Group G] [Group G'] {R₀ : Subalgebra ℂ (G → ℂ)}
  {R₀' : Subalgebra ℂ (G' → ℂ)}

section Values

variable {S : BorelSpace G R₀ n ℓ} {W : Type} [AddCommGroup W] [Module ℂ W]

variable (S W) in
/-- Forms with regular values, as forms. -/
def valueForm :
    (Finset (Root n ℓ) → S.regularModule W) →ₗ[ℂ] Finset (Root n ℓ) → S.Point → W where
  toFun x T := (x T).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem valueForm_mem_cochains (x : Finset (Root n ℓ) → S.regularModule W) :
    valueForm S W x ∈ S.cochains W :=
  fun T => (x T).2

theorem valueForm_injective : Function.Injective (valueForm S W) :=
  fun _ _ h => funext fun T => Subtype.ext (congrFun h T)

/-- A function times the value of a field commutes with the action of the field. -/
theorem act_potentialMul_right {σ : W →ₗ[ℂ] W} (f : S.Field W W) (a : S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ f (S.potentialMul a m) = S.potentialMul a (S.act σ σ f m) := by
  funext T z
  simp only [act, Forms.mul, potentialMul, map_smul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun U _ => smul_comm _ _ _

/-- A function times a field acts as the function times the action. -/
theorem act_smul_field {σ : W →ₗ[ℂ] W} (f : S.Field W W) (a : S.Point → ℂ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    S.act σ σ (fun U z => a z • f U z) m = S.potentialMul a (S.act σ σ f m) := by
  funext T z
  simp only [act, Forms.mul, potentialMul, map_smul, LinearMap.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun U _ => smul_comm _ _ _

/-- A field of parity one passes the derivation of a generator with a sign. -/
theorem act_int_anticommutator {σ : W →ₗ[ℂ] W} (hσ : ∀ w, σ (σ w) = w) (f : S.Field W W)
    (hf : ∀ T z w, σ (f T z w) = (-1 : ℂ) ^ ((1 : ℤ) + T.card) • f T z (σ w)) (a : Root n ℓ)
    (m : Finset (Root n ℓ) → S.Point → W) :
    Forms.int a (S.act σ σ f m) =
      S.act σ σ (Forms.int a f) m - S.act σ σ f (Forms.int a m) := by
  have hts : Forms.totalSign (conjParity σ σ) f = -f := by
    funext T z
    refine LinearMap.ext fun w => ?_
    show ((-1 : ℂ) ^ T.card • conjParity σ σ (f T z)) w = -(f T z w)
    rw [LinearMap.smul_apply, conjParity_apply, hf, hσ, smul_smul,
      show ((1 : ℤ) + T.card) = ((1 + T.card : ℕ) : ℤ) by push_cast; ring, zpow_natCast, ← pow_add,
      show T.card + (1 + T.card) = 2 * T.card + 1 by ring, pow_succ, pow_mul, neg_one_sq, one_pow,
      one_mul, neg_one_smul]
  rw [act, Forms.int_mul, hts, Forms.neg_mul, ← sub_eq_add_neg]
  rfl

/-- A field whose components raise a filtration stable under the parity still does so after
conjugation by the parity. -/
theorem conjParity_pow_apply_mem {σ : W →ₗ[ℂ] W} {U V : Submodule ℂ W}
    (hU : ∀ w ∈ U, σ w ∈ U) (hV : ∀ w ∈ V, σ w ∈ V) {f : W →ₗ[ℂ] W}
    (hf : ∀ w ∈ U, f w ∈ V) (k : ℕ) : ∀ w ∈ U, ((conjParity σ σ ^ k) f) w ∈ V := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro w hw
    rw [pow_succ', Module.End.mul_apply, conjParity_apply]
    exact hV _ (ih _ (hU w hw))

end Values

namespace FreeSlice

variable {S : BorelSpace G R₀ n 2} (γ : FreeSlice S)

/-- The weight of a root. -/
def rootLength (a : Root n 1) : ℕ :=
  (a.col : ℕ) - a.row

/-- The total weight of the generators of the first copy in a monomial. -/
def firstWeight (T : Finset (Root n 2)) : ℕ :=
  ∑ a : Root n 1, if a.moveTo (0 : Fin 2) ∈ T then rootLength a else 0

/-- The number of generators of the second copy in a monomial. -/
def secondCount (T : Finset (Root n 2)) : ℕ :=
  (T.filter fun a => a.copy = 1).card

omit γ in
theorem firstWeight_ne_zero {T : Finset (Root n 2)} (h : ¬∀ a ∈ T, a.copy = 1) :
    firstWeight T ≠ 0 := by
  push Not at h
  obtain ⟨b, hb, hb1⟩ := h
  have hb0 : b.copy = 0 := Fin.ext (by omega)
  have hmem : (b.moveTo (0 : Fin 1)).moveTo (0 : Fin 2) ∈ T := by
    rwa [show (b.moveTo (0 : Fin 1)).moveTo (0 : Fin 2) = b from Root.ext hb0.symm rfl rfl]
  intro h0
  have h1 := (Finset.sum_eq_zero_iff.1 h0) (b.moveTo 0) (Finset.mem_univ _)
  rw [if_pos hmem, rootLength] at h1
  exact Nat.sub_ne_zero_of_lt (Fin.lt_def.1 b.row_lt_col) h1

omit γ in
theorem firstWeight_eq_zero {T : Finset (Root n 2)} (h : ∀ a ∈ T, a.copy = 1) :
    firstWeight T = 0 :=
  Finset.sum_eq_zero fun a _ => if_neg fun ha => absurd (h _ ha) (show (0 : Fin 2) ≠ 1 by decide)

theorem contraction_moveTo (a : Root n 1) :
    γ.contraction ((a.moveTo (0 : Fin 2)).moveTo 0) = γ.contraction a :=
  rfl

theorem rootDerivation_contraction (b c : Root n 1) :
    S.rootDerivation (b.moveTo 0) (γ.contraction c) =
      (if c = b then ((rootLength b : ℕ) : S.ring) else 0) +
        (if c.row < b.row ∧ c.col = b.col then contractionMatrix γ.backMatrix c.row b.row else 0) -
        if c.row = b.row ∧ b.col < c.col then contractionMatrix γ.backMatrix b.col c.col else 0 :=
  derivation_contractionMatrix_apply γ.isUnit_det_backMatrix γ.blockTriangular_backMatrix
    γ.map_firstDerivation_backMatrix b c

/-- The torus changes the contraction by the character of the root. -/
theorem contraction_strongIncl_inv_smul (s : StrongGroup G n 2) (a : Root n 1) (z : S.Point) :
    (γ.contraction a : S.Point → ℂ) ((strongIncl G n 2 s)⁻¹ • z) =
      ((s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹ : ℂˣ) : ℂ) * (γ.contraction a : S.Point → ℂ) z := by
  have hb : γ.back ((strongIncl G n 2 s)⁻¹ • z) =
      borelDiag (s.2.1 1)⁻¹ * γ.back z * borelDiag (s.2.1 0) := by
    rw [← map_inv (strongIncl G n 2), γ.back_smul]
    show borelDiag (s⁻¹.2.1 1) * γ.back z * (borelDiag (s⁻¹.2.1 0))⁻¹ = _
    rw [← map_inv borelDiag (s⁻¹.2.1 0)]
    simp
  set H := Matrix.diagonal fun i : Fin n => ((n - (i : ℕ) : ℕ) : ℂ) with hH
  set U := (γ.back z : GL (Fin n) ℂ).val
  set V := ((γ.back z : GL (Fin n) ℂ)⁻¹).val
  have hval : (γ.back ((strongIncl G n 2 s)⁻¹ • z) : GL (Fin n) ℂ).val =
      Matrix.diagonal (fun i => ((s.2.1 1 i)⁻¹ : ℂˣ) : Fin n → ℂ) * U *
        Matrix.diagonal (fun i => (s.2.1 0 i : ℂ)) := by
    rw [hb, Subgroup.coe_mul, Subgroup.coe_mul, Units.val_mul, Units.val_mul]
    rfl
  have hinv : ((γ.back ((strongIncl G n 2 s)⁻¹ • z) : GL (Fin n) ℂ)⁻¹).val =
      Matrix.diagonal (fun i => ((s.2.1 0 i)⁻¹ : ℂˣ) : Fin n → ℂ) * V *
        Matrix.diagonal (fun i => (s.2.1 1 i : ℂ)) := by
    rw [hb, Subgroup.coe_mul, Subgroup.coe_mul, _root_.mul_inv_rev, _root_.mul_inv_rev,
      ← Subgroup.coe_inv, ← map_inv borelDiag, ← Subgroup.coe_inv (borelSubgroup n) (borelDiag _),
      ← map_inv borelDiag, inv_inv, Units.val_mul, Units.val_mul, mul_assoc]
    rfl
  have hcomm : Matrix.diagonal (fun i => (s.2.1 1 i : ℂ)) * H *
      Matrix.diagonal (fun i => ((s.2.1 1 i)⁻¹ : ℂˣ) : Fin n → ℂ) = H := by
    rw [hH, diagonal_mul_diagonal, diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_right_comm, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have e : ∀ D₀ D₁ E₀ E₁ : Matrix (Fin n) (Fin n) ℂ,
      E₀ * V * D₁ * H * (E₁ * U * D₀) = E₀ * (V * (D₁ * H * E₁) * U) * D₀ := fun _ _ _ _ => by
    simp only [Matrix.mul_assoc]
  rw [contraction, γ.contractionMatrix_eval, γ.contractionMatrix_eval, hval, hinv, e, hcomm,
    Matrix.sub_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul,
    diagonal_apply_ne _ a.row_lt_col.ne]
  simp only [Units.val_mul, ← hH, sub_zero]
  ring

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- The contraction on forms. -/
def contract (m : Finset (Root n 2) → S.Point → W) : Finset (Root n 2) → S.Point → W :=
  ∑ a : Root n 1, S.potentialMul (γ.contraction a : S.Point → ℂ) (Forms.int (a.moveTo 0) m)

/-- The operators of the contraction on regular maps. -/
def contractionOp (b : Root n 2) : Module.End ℂ (S.regularModule W) :=
  if b.copy = 0 then DistribSMul.toLinearMap ℂ (S.regularModule W) (γ.contraction (b.moveTo 0))
  else 0

theorem contractionOp_moveTo (a : Root n 1) (f : S.regularModule W) :
    γ.contractionOp (a.moveTo 0) f = γ.contraction a • f := by
  rw [contractionOp, if_pos rfl, DistribSMul.toLinearMap_apply, γ.contraction_moveTo]

theorem valueForm_contractForms (x : Finset (Root n 2) → S.regularModule W) :
    valueForm S W (contractForms γ.contractionOp x) = γ.contract (valueForm S W x) := by
  have hinj : Function.Injective fun a : Root n 1 => (a.moveTo 0 : Root n 2) := fun a b e =>
    Root.ext (Subsingleton.elim _ _) (congrArg Root.row e :) (congrArg Root.col e :)
  rw [contractForms, LinearMap.sum_apply, map_sum, contract]
  refine (Fintype.sum_of_injective _ hinj _ _ (fun b hb => ?_) fun a => ?_).symm
  · rw [Module.End.mul_apply, show γ.contractionOp b = 0 from if_neg fun h =>
      hb ⟨b.moveTo 0, Root.ext h.symm rfl rfl⟩, map_zero, LinearMap.zero_apply, map_zero]
  · funext T z
    show (γ.contraction a : S.Point → ℂ) z • Forms.int (a.moveTo 0) (valueForm S W x) T z =
      (γ.contractionOp (a.moveTo 0) (formsInt (a.moveTo 0) x T)).1 z
    rw [γ.contractionOp_moveTo, coe_smul_regularModule]
    congr 1
    show Forms.int (a.moveTo 0) (valueForm S W x) T z =
      (if a.moveTo 0 ∈ T then (0 : S.regularModule W)
        else Forms.shuffle {a.moveTo 0} T • x (insert (a.moveTo 0) T)).1 z
    by_cases h : a.moveTo (0 : Fin 2) ∈ T <;> simp [Forms.int, h, valueForm]

/-- The contraction of a form with regular values has regular values. -/
theorem contract_mem_cochains {m : Finset (Root n 2) → S.Point → W} (hm : m ∈ S.cochains W) :
    γ.contract m ∈ S.cochains W := by
  rw [show m = valueForm S W fun T => ⟨m T, hm T⟩ from rfl, ← γ.valueForm_contractForms]
  exact valueForm_mem_cochains _

variable {σ : W →ₗ[ℂ] W} {ρ : Representation ℂ (EquivGroup G n 2) W}

/-- The contraction raises weights by that of the differential. -/
theorem isWeightForm_contract {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    {m : Finset (Root n 2) → S.Point → W} (hm : IsWeightForm ρ σ χ m) :
    IsWeightForm ρ σ (χ * degreeCharacter n 2 (-1)) (γ.contract m) := by
  refine ⟨fun s => ?_, ?_⟩
  · rw [contract, formRep_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => funext fun T => funext fun z => ?_
    have h := congrFun (congrFun (formRep_int (ρ := ρ) s (a.moveTo 0) m) T) z
    rw [hm.1 s] at h
    simp only [formRep, Pi.smul_apply, mapRep_apply, potentialMul, map_smul] at h ⊢
    rw [γ.contraction_strongIncl_inv_smul, smul_comm, h, Forms.int_smul, Pi.smul_apply,
      Pi.smul_apply, smul_smul, smul_smul, smul_smul]
    congr 1
    simp [degreeCharacter, rootWeight, Units.val_inv_eq_inv_val]
    field_simp
  · funext T z
    simp only [contract, Finset.sum_apply, Forms.totalSign, potentialMul, map_sum, map_smul,
      Finset.smul_sum, Pi.smul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Forms.int]
    split_ifs with h
    · simp
    · have h1 := congrFun (congrFun hm.2 (insert (a.moveTo 0) T)) z
      simp only [Forms.totalSign, Finset.card_insert_of_notMem h, pow_succ, mul_neg_one, neg_smul,
        Pi.smul_apply, neg_eq_iff_eq_neg] at h1
      rw [map_smul, smul_comm ((-1 : ℂ) ^ T.card), smul_comm ((-1 : ℂ) ^ T.card), h1]
      simp [degreeCharacter, smul_smul]
      congr 1
      ring

/-! ### The strong group on regular maps -/

variable (S) in
/-- Translation by the strongly acting group, on regular maps. -/
def strongMap (ρ : Representation ℂ (EquivGroup G n 2) W) (s : StrongGroup G n 2) :
    Module.End ℂ (S.regularModule W) where
  toFun f := ⟨S.mapRep ρ (strongIncl G n 2 s) f.1, mapRep_mem_regularMaps _ f.2⟩
  map_add' f g := Subtype.ext (map_add (S.mapRep ρ (strongIncl G n 2 s)) f.1 g.1)
  map_smul' c f := Subtype.ext (LinearMap.map_smul (S.mapRep ρ (strongIncl G n 2 s)) c f.1)

variable (S) in
/-- The parity, on regular maps. -/
def signMap (σ : W →ₗ[ℂ] W) : Module.End ℂ (S.regularModule W) where
  toFun f := ⟨fun z => σ (f.1 z), linearMap_comp_mem_regularMaps σ f.2⟩
  map_add' f g := Subtype.ext (funext fun z => map_add σ (f.1 z) (g.1 z))
  map_smul' c f := Subtype.ext (funext fun z => LinearMap.map_smul σ c (f.1 z))

theorem commute_strongMap_eulerMap (hρ : IsRationalRep R₀ ρ) (s : StrongGroup G n 2) :
    Commute (strongMap S ρ s) (γ.eulerMap hρ) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun z => ?_)
  show ρ (strongIncl G n 2 s) ((γ.eulerMap hρ f).1 ((strongIncl G n 2 s)⁻¹ • z)) =
    (γ.eulerMap hρ (strongMap S ρ s f)).1 z
  simp only [eulerMap_apply, Submodule.coe_sum, Finset.sum_apply, coe_smul_regularModule,
    coe_lieMap, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := congrFun (mapRep_lie (S := S) s hρ (a.moveTo 0) f.2) z
  rw [mapRep_apply, Pi.smul_apply] at h
  rw [h, γ.contraction_strongIncl_inv_smul, smul_smul]
  show _ = (γ.contraction a : S.Point → ℂ) z •
    S.lie ρ (a.moveTo 0) (S.mapRep ρ (strongIncl G n 2 s) f.1) z
  congr 1
  show ((s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹ : ℂˣ) : ℂ) * _ *
    ((s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹ : ℂˣ) : ℂ) = _
  rw [mul_right_comm, ← Units.val_mul,
    show s.2.1 0 a.col * (s.2.1 0 a.row)⁻¹ * (s.2.1 0 a.row * (s.2.1 0 a.col)⁻¹) = 1 by group,
    Units.val_one, one_mul]

theorem commute_signMap_eulerMap (hρ : IsRationalRep R₀ ρ)
    (hσ : ∀ h w, σ (ρ h w) = ρ h (σ w)) : Commute (signMap S σ) (γ.eulerMap hρ) := by
  refine LinearMap.ext fun f => Subtype.ext (funext fun z => ?_)
  show σ ((γ.eulerMap hρ f).1 z) = (γ.eulerMap hρ (signMap S σ f)).1 z
  simp only [eulerMap_apply, Submodule.coe_sum, Finset.sum_apply, coe_smul_regularModule,
    coe_lieMap, map_sum, map_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  exact (congrFun (lie_linearMap (S := S) hρ σ hσ (a.moveTo 0) f.2) z).symm

/-- Operators commuting with the strongly acting group and the parity keep weight forms, applied
monomial by monomial. -/
theorem isWeightForm_componentwise {χ : ScaledTorus n 2 × ℤˣ →* ℂˣ}
    {x : Finset (Root n 2) → S.regularModule W} (hx : IsWeightForm ρ σ χ (valueForm S W x))
    {A : Finset (Root n 2) → Module.End ℂ (S.regularModule W)}
    (hA : ∀ T s, Commute (strongMap S ρ s) (A T)) (hA' : ∀ T, Commute (signMap S σ) (A T)) :
    IsWeightForm ρ σ χ (valueForm S W fun T => A T (x T)) := by
  refine ⟨fun s => funext fun T => ?_, funext fun T => ?_⟩
  · have h : (monomialWeight G T s : ℂ) • strongMap S ρ s (x T) = (χ (s.2, 1) : ℂ) • x T :=
      Subtype.ext (congrFun (hx.1 s) T)
    have h1 := congrArg (A T) h
    rw [map_smul, map_smul, ← Module.End.mul_apply, ← (hA T s).eq] at h1
    exact congrArg Subtype.val h1
  · have h : (-1 : ℂ) ^ T.card • signMap S σ (x T) = (χ (1, -1) : ℂ) • x T :=
      Subtype.ext (congrFun hx.2 T)
    have h1 := congrArg (A T) h
    rw [map_smul, map_smul, ← Module.End.mul_apply, ← (hA' T).eq] at h1
    exact congrArg Subtype.val h1

/-- The Chevalley–Eilenberg differential is that of the operators of the roots. -/
theorem valueForm_rootDifferential (hρ : IsRationalRep R₀ ρ)
    (x : Finset (Root n 2) → S.regularModule W) :
    valueForm S W (rootDifferential (lieMap hρ) x) = S.ce ρ (valueForm S W x) := by
  funext T
  have h := (EquivariantFactorization.constantObj S ρ hρ).total_apply_eq x T
  have h0 : S.act LinearMap.id LinearMap.id (0 : S.Field W W) (valueForm S W x) = 0 := zero_act _
  rw [show (EquivariantFactorization.constantObj S ρ hρ).baseOp (x T) = 0 from
      Subtype.ext (funext fun z => rfl), smul_zero, zero_add,
    show (EquivariantFactorization.constantObj S ρ hρ).higherPart (fun U => (x U).1) T = 0 from
      funext fun z => Finset.sum_eq_zero fun U _ => by
        show Forms.shuffle U (T \ U) •
          ((conjParity (LinearMap.id : W →ₗ[ℂ] W) LinearMap.id ^ (T \ U).card) 0) _ = (0 : W)
        rw [map_zero, LinearMap.zero_apply, smul_zero],
    add_zero] at h
  refine h.symm.trans ?_
  show (S.ce ρ (valueForm S W x) + S.act (LinearMap.id : W →ₗ[ℂ] W) LinearMap.id (0 : S.Field W W)
    (valueForm S W x)) T = _
  rw [h0, add_zero]

/-- The commutators of the operators of the first copy with the contraction. -/
theorem lieMap_contractionOp (hρ : IsRationalRep R₀ ρ) (b c : Root n 1) :
    lieMap (W := W) hρ (b.moveTo 0) * γ.contractionOp (c.moveTo 0) -
        γ.contractionOp (c.moveTo 0) * lieMap hρ (b.moveTo 0) =
      (if c = b then (rootLength b : ℂ) • 1 else 0) +
        (if h : c.row < b.row ∧ c.col = b.col then γ.contractionOp ⟨0, c.row, b.row, h.1⟩ else 0) -
        if h : c.row = b.row ∧ b.col < c.col then γ.contractionOp ⟨0, b.col, c.col, h.2⟩ else 0 := by
  refine LinearMap.ext fun f => ?_
  simp only [LinearMap.sub_apply, Module.End.mul_apply, γ.contractionOp_moveTo, lieMap_smul,
    add_sub_cancel_right, rootDerivation_contraction, sub_smul, add_smul, LinearMap.add_apply]
  congr 1
  · congr 1
    · split_ifs with h
      · rw [LinearMap.smul_apply, Module.End.one_apply, Nat.cast_smul_eq_nsmul ℂ,
          Nat.cast_smul_eq_nsmul]
      · rw [zero_smul, LinearMap.zero_apply]
    · split_ifs with h
      · exact (γ.contractionOp_moveTo ⟨0, c.row, b.row, h.1⟩ f).symm
      · rw [zero_smul, LinearMap.zero_apply]
  · split_ifs with h
    · exact (γ.contractionOp_moveTo ⟨0, b.col, c.col, h.2⟩ f).symm
    · rw [zero_smul, LinearMap.zero_apply]

/-- The anticommutator of the differential with the contraction, on a monomial. -/
theorem rootDifferential_contractForms_apply (hρ : IsRationalRep R₀ ρ)
    (x : Finset (Root n 2) → S.regularModule W) (T : Finset (Root n 2)) :
    rootDifferential (lieMap hρ) (contractForms γ.contractionOp x) T +
        contractForms γ.contractionOp (rootDifferential (lieMap hρ) x) T =
      γ.eulerMap hρ (x T) + firstWeight T • x T +
        ∑ b : Root n 2, if b.copy = 0 then 0 else ∑ c : Root n 1,
          S.rootDerivation b (γ.contraction c) • formsExt b (formsInt (c.moveTo 0) x) T := by
  have h := forms_sliceCommutators_anticommutator (W := S.regularModule W) (lieMap hρ)
    γ.contractionOp 0 (fun a ha => if_neg ha) rootLength (γ.lieMap_contractionOp hρ)
  have h' := congrFun (LinearMap.congr_fun h x) T
  rw [rootDifferential, rootBracket, ← Finset.sum_sub_distrib]
  refine Eq.trans h' ?_
  simp only [LinearMap.add_apply, Pi.add_apply, LinearMap.sum_apply, Finset.sum_apply,
    Module.End.mul_apply, formsMap_apply, LinearMap.smul_apply, Pi.smul_apply]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) (Finset.sum_congr rfl fun b _ => ?_)
  · rw [eulerMap_apply]
    exact Finset.sum_congr rfl fun a _ => γ.contractionOp_moveTo a _
  · rw [firstWeight, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show formsExt (a.moveTo 0) (formsInt (a.moveTo 0) x) T =
      (formsExt (a.moveTo 0) * formsInt (a.moveTo 0) :
        Module.End ℂ (Finset (Root n 2) → S.regularModule W)) x T from rfl, formsExt_mul_formsInt]
    split_ifs with ha
    · exact Nat.cast_smul_eq_nsmul ℂ _ _
    · rw [smul_zero, zero_smul]
  · split_ifs with hb
    · rfl
    · simp only [LinearMap.sum_apply, Finset.sum_apply, Module.End.mul_apply, formsMap_apply,
        LinearMap.sub_apply, γ.contractionOp_moveTo, lieMap_smul, add_sub_cancel_right]

end FreeSlice

end MatrixFactorization.BorelSpace
