/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorDerivatives
import Canon.Lemmas.OblomkovRozansky.StabilisationExistence

/-!
# Existence of the unit and of the crossings

The equations of the unit and of a crossing, with the characters of their generators, satisfy the
hypotheses under which a Koszul complex has a stabilisation, so the unit and the crossings exist.

## Main results

* `OblomkovRozansky.exists_isUnitFactorization`.
* `OblomkovRozansky.exists_isNegativeCrossing`, `OblomkovRozansky.exists_isPositiveCrossing`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace OblomkovRozansky

section Characters

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ}

/-- The coordinate at `i` of the torus of the copy `k`. -/
def torusEntry (G : Type) [Group G] (k : Fin ℓ) (i : Fin n) : StrongGroup G n ℓ →* ℂˣ :=
  (copyEntry G k i).comp (strongIncl G n ℓ)

@[simp] theorem torusEntry_apply (k : Fin ℓ) (i : Fin n) (s : StrongGroup G n ℓ) :
    torusEntry G k i s = s.2.1 k i :=
  copyEntry_strongIncl k i s

/-- The character `λ`. -/
def scaleCharacter (G : Type) [Group G] (n ℓ : ℕ) : StrongGroup G n ℓ →* ℂˣ :=
  (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))

@[simp] theorem scaleCharacter_apply (s : StrongGroup G n ℓ) :
    scaleCharacter G n ℓ s = s.2.2.1 :=
  rfl

/-- The characters trivial on `G` that are regular on `G × B^ℓ × T_sc` through the diagonals,
with their inverses. -/
def regularCharacters (R₀ : Subalgebra ℂ (G → ℂ)) (n ℓ : ℕ) :
    Subgroup (StrongGroup G n ℓ →* ℂˣ) where
  carrier := {χ | (∀ g, χ (g, 1, 1) = 1) ∧
    (fun h => (χ (strongProj G n ℓ h) : ℂ)) ∈ equivGroupRing R₀ n ℓ ∧
    (fun h => (χ (strongProj G n ℓ h) : ℂ)⁻¹) ∈ equivGroupRing R₀ n ℓ}
  one_mem' := by
    refine ⟨fun _ => rfl, ?_, ?_⟩ <;>
    · convert one_mem (equivGroupRing R₀ n ℓ) using 1
      funext h
      simp
  mul_mem' := fun {χ ψ} hχ hψ => by
    refine ⟨fun g => by simp [hχ.1 g, hψ.1 g], ?_, ?_⟩
    · convert Subalgebra.mul_mem _ hχ.2.1 hψ.2.1 using 1
      funext h
      simp
    · convert Subalgebra.mul_mem _ hχ.2.2 hψ.2.2 using 1
      funext h
      simp [mul_comm]
  inv_mem' := fun {χ} hχ => by
    refine ⟨fun g => by simp [hχ.1 g], ?_, ?_⟩
    · convert hχ.2.2 using 1
      funext h
      simp
    · convert hχ.2.1 using 1
      funext h
      simp

theorem torusEntry_mem (k : Fin ℓ) (i : Fin n) :
    torusEntry G k i ∈ regularCharacters R₀ n ℓ := by
  refine ⟨fun g => torusEntry_apply k i _, ?_, ?_⟩
  · simp only [torusEntry_apply]
    exact copyEntry_mem k i
  · simp only [torusEntry_apply, ← Units.val_inv_eq_inv_val]
    exact copyEntry_inv_mem k i

theorem scaleCharacter_mem : scaleCharacter G n ℓ ∈ regularCharacters R₀ n ℓ :=
  ⟨fun _ => rfl, Algebra.subset_adjoin (Or.inr (Or.inl rfl)),
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))⟩

theorem muCharacter_mem : muCharacter G n ℓ ∈ regularCharacters R₀ n ℓ :=
  ⟨fun _ => rfl, Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

end Characters

variable {n : ℕ}

/-- `unitRowWeight` as a homomorphism. -/
def unitRowCharacter (a : Root n 2) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  if a.copy = 0 then muCharacter _ n 2 * scaleCharacter _ n 2 ^ 2 * torusEntry _ 0 a.row *
    (torusEntry _ 0 a.col)⁻¹
  else muCharacter _ n 2 * torusEntry _ 1 a.row * (torusEntry _ 0 a.col)⁻¹

theorem coe_unitRowCharacter (a : Root n 2) :
    (fun s => unitRowCharacter a s) = unitRowWeight a := by
  funext s
  unfold unitRowCharacter unitRowWeight
  split_ifs <;> simp

theorem unitRowCharacter_mem (a : Root n 2) :
    unitRowCharacter a ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := by
  unfold unitRowCharacter
  split_ifs
  · exact mul_mem (mul_mem (mul_mem muCharacter_mem (pow_mem scaleCharacter_mem 2))
      (torusEntry_mem _ _)) (inv_mem (torusEntry_mem _ _))
  · exact mul_mem (mul_mem muCharacter_mem (torusEntry_mem _ _)) (inv_mem (torusEntry_mem _ _))

/-- `crossingRowWeight` as a homomorphism. -/
def crossingRowCharacter (i : Fin (n - 1)) (a : Root n 2) :
    StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  if a = crossingRoot i then muCharacter _ n 2 * scaleCharacter _ n 2 ^ 2 *
    torusEntry _ 1 (leftStrand i) * (torusEntry _ 0 (leftStrand i))⁻¹
  else unitRowCharacter a

theorem coe_crossingRowCharacter (i : Fin (n - 1)) (a : Root n 2) :
    (fun s => crossingRowCharacter i a s) = crossingRowWeight i a := by
  funext s
  unfold crossingRowCharacter crossingRowWeight
  split_ifs
  · simp
  · exact congrFun (coe_unitRowCharacter a) s

theorem crossingRowCharacter_mem (i : Fin (n - 1)) (a : Root n 2) :
    crossingRowCharacter i a ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 := by
  unfold crossingRowCharacter
  split_ifs
  · exact mul_mem (mul_mem (mul_mem muCharacter_mem (pow_mem scaleCharacter_mem 2))
      (torusEntry_mem _ _)) (inv_mem (torusEntry_mem _ _))
  · exact unitRowCharacter_mem a

/-- `unitBottom` as a homomorphism. -/
def unitBottomCharacter (n : ℕ) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  (∏ a : Root n 1, torusEntry _ 0 a.col * (torusEntry _ 0 a.row)⁻¹) *
    ((scaleCharacter _ n 2)⁻¹ ^ (2 * lowerCount n) * (muCharacter _ n 2)⁻¹ ^ lowerCount n)

theorem coe_unitBottomCharacter : (fun s => unitBottomCharacter n s) = unitBottom := by
  funext s
  simp [unitBottomCharacter, unitBottom, MonoidHom.finsetProd_apply]

theorem unitBottomCharacter_mem :
    unitBottomCharacter n ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem (prod_mem fun _ _ => mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _)))
    (mul_mem (pow_mem (inv_mem scaleCharacter_mem) _) (pow_mem (inv_mem muCharacter_mem) _))

/-- `crossingBottom` as a homomorphism. -/
def crossingBottomCharacter (i : Fin (n - 1)) : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ :=
  unitBottomCharacter n * (torusEntry _ 0 (leftStrand i) * (torusEntry _ 1 (leftStrand i))⁻¹ *
    (scaleCharacter _ n 2)⁻¹)

theorem coe_crossingBottomCharacter (i : Fin (n - 1)) :
    (fun s => crossingBottomCharacter i s) = crossingBottom i := by
  funext s
  simp [crossingBottomCharacter, crossingBottom, ← coe_unitBottomCharacter]

theorem crossingBottomCharacter_mem (i : Fin (n - 1)) :
    crossingBottomCharacter i ∈
      regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2 :=
  mul_mem unitBottomCharacter_mem (mul_mem
    (mul_mem (torusEntry_mem _ _) (inv_mem (torusEntry_mem _ _))) (inv_mem scaleCharacter_mem))

/-- The torus of a copy in `GL_n`. -/
theorem coe_inv_borelDiag (t : Fin n → ℂˣ) :
    ((borelDiag t : GL (Fin n) ℂ)⁻¹).val = diagonal fun i => ((t i)⁻¹ : ℂˣ).val :=
  rfl

theorem framedX_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (k l : Fin n) :
    framedX (strongIncl _ n 2 s • z) k l =
      ((s.2.2.1⁻¹ ^ 2 * s.2.1 0 k * (s.2.1 0 l)⁻¹ : ℂˣ) : ℂ) * framedX z k l := by
  rw [framedX_smul]
  simp only [strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, coe_borelDiag, coe_inv_borelDiag,
    Matrix.smul_apply, mul_diagonal, diagonal_mul, smul_eq_mul, Units.val_mul]
  ring

theorem transition_strongIncl (s : StrongGroup (GL (Fin n) ℂ) n 2)
    (z : (configurationSpace n 2).Point) (k l : Fin n) :
    transition (strongIncl _ n 2 s • z) k l =
      ((s.2.1 0 k * (s.2.1 1 l)⁻¹ : ℂˣ) : ℂ) * transition z k l := by
  rw [transition_smul]
  simp only [strongIncl, MonoidHom.coe_mk, OneHom.coe_mk, coe_borelDiag, coe_inv_borelDiag,
    mul_diagonal, diagonal_mul, Units.val_mul]
  ring

theorem hasWeight_unitRow (a : Root n 2) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * (unitRowCharacter a)⁻¹) (unitRow a) := by
  intro s z
  unfold unitRowCharacter unitRow
  by_cases h : a.copy = 0
  · rw [if_pos h, if_pos h, if_pos h, framedX_strongIncl]
    congr 2
    simp [mul_comm, mul_left_comm, mul_assoc]
  · rw [if_neg h, if_neg h, if_neg h, transition_strongIncl]
    congr 2
    simp [mul_comm, mul_left_comm]

theorem hasWeight_crossingRow (i : Fin (n - 1)) (a : Root n 2) :
    (configurationSpace n 2).HasWeight
      (muCharacter _ n 2 * (crossingRowCharacter i a)⁻¹) (crossingRow i a) := by
  by_cases h : a = crossingRoot i
  · subst h
    intro s z
    rw [crossingRow_crossingRoot]
    simp only [crossingRowCharacter, if_true, transition_strongIncl, framedX_strongIncl,
      MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.pow_apply, muCharacter_apply,
      scaleCharacter_apply, torusEntry_apply, mul_inv, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    field_simp
  · rw [crossingRow_of_ne i h, show crossingRowCharacter i a = unitRowCharacter a from if_neg h]
    exact hasWeight_unitRow a

theorem hasWeight_potential :
    (configurationSpace n 2).HasWeight (muCharacter _ n 2 ^ 2) (potential n) := fun s z =>
  (potential_smul _ z).trans (by simp [strongIncl])

theorem lie_potential (r : Root n 2) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
      r (potential n) = 0 :=
  lie_eq_of_quadratic (f₂ := 0) fun t z => by
    rw [rootSubgroup_inv]
    refine (potential_smul _ z).trans ?_
    simp [rootSubgroup]

/-- The unit of convolution exists. -/
theorem exists_isUnitFactorization (n : ℕ) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsUnitFactorization X := by
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := unitRow
      char := unitRowCharacter
      bottom := unitBottomCharacter n
      p₀ := lowerCount n
      row_mem := unitRow_mem
      row_weight := hasWeight_unitRow
      char_left := fun a => (unitRowCharacter_mem a).1
      bottom_left := unitBottomCharacter_mem.1
      char_regular := fun a => (unitRowCharacter_mem a).2.1
      bottom_regular := unitBottomCharacter_mem.2.1
      order := (Finset.univ : Finset (Root n 2)).toList
      order_nodup := Finset.nodup_toList _
      mem_order := fun a => Finset.mem_toList.2 (Finset.mem_univ a)
      regular := isWeaklyRegular_unitRow n
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_unitRow n
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := rootLevel
      lie_row := exists_lie_unitRow }
  obtain ⟨X, hX⟩ := K.exists_isKoszulStabilisation
  refine ⟨X, ?_⟩
  simp only [K, coe_unitBottomCharacter] at hX
  rwa [show (fun a s => unitRowCharacter a s) = unitRowWeight from
    funext coe_unitRowCharacter] at hX

/-- The negative crossing exists. -/
theorem exists_isNegativeCrossing (i : Fin (n - 1)) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsNegativeCrossing i X := by
  obtain ⟨order, hnd, hmem, hreg⟩ := exists_isWeaklyRegular_crossingRow i
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := crossingRow i
      char := crossingRowCharacter i
      bottom := crossingBottomCharacter i
      p₀ := lowerCount n + 1
      row_mem := crossingRow_mem i
      row_weight := hasWeight_crossingRow i
      char_left := fun a => (crossingRowCharacter_mem i a).1
      bottom_left := (crossingBottomCharacter_mem i).1
      char_regular := fun a => (crossingRowCharacter_mem i a).2.1
      bottom_regular := (crossingBottomCharacter_mem i).2.1
      order := order
      order_nodup := hnd
      mem_order := hmem
      regular := hreg
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := potential_mem_span_crossingRow i
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := crossingLevel i
      lie_row := exists_lie_crossingRow i }
  obtain ⟨X, hX⟩ := K.exists_isKoszulStabilisation
  refine ⟨X, ?_⟩
  simp only [K, coe_crossingBottomCharacter] at hX
  rwa [show (fun a s => crossingRowCharacter i a s) = crossingRowWeight i from
    funext (coe_crossingRowCharacter i)] at hX

/-- The positive crossing exists. -/
theorem exists_isPositiveCrossing (i : Fin (n - 1)) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsPositiveCrossing i X :=
  (exists_isNegativeCrossing i).elim fun X hX =>
    ⟨X.twist (positiveCharacter i), hX.twist_positiveCharacter⟩

end OblomkovRozansky
