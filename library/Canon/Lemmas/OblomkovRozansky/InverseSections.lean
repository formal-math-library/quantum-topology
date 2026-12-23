/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingPairRelations
import Canon.Lemmas.OblomkovRozansky.ImageTransfer
import Canon.Lemmas.OblomkovRozansky.InverseGenerators
import Canon.Lemmas.OblomkovRozansky.ProductImage

/-!
# The sections of the two products of inverse crossings

On the fibre product of two crossings of the same strands the semi-invariant functions of the
twist of either inverse are the multiples, by functions on the zeros of the equations of the unit,
of one section: `minorSection` when the negative crossing comes second, and
`(u u')_ii` times the minor of `u` times `σ` when it comes first. So the forms on the zeros of the
equations of the unit map acyclically to the fixed forms on the fibre product.

## Main definitions

* `OblomkovRozansky.oppositeSection`: the second section.
* `OblomkovRozansky.minorWeight`, `OblomkovRozansky.oppositeWeight`: the weights of the two.

## Main results

* `OblomkovRozansky.exists_isAcyclicMap_minorSection`.
* `OblomkovRozansky.exists_isAcyclicMap_oppositeSection`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open MatrixFactorization.BorelSpace MatrixFactorization.EquivariantFactorization

namespace OblomkovRozansky

variable {n : ℕ} {i : Fin (n - 1)}

/-- An invariant function on a line in the coordinate `X` is a polynomial. -/
theorem exists_polynomial_line (D : Matrix (Fin n) (Fin n) ℂ) {ℓ : ℕ} {f : ConfigPoint n ℓ → ℂ}
    (hf : f ∈ configRing n ℓ) (z : ConfigPoint n ℓ) :
    ∃ P : Polynomial ℂ, ∀ t : ℂ,
      f (⟨z.X + t • D, z.g, z.Y, z.Y_strict⟩ : ConfigPoint n ℓ) = P.eval t := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap c => exact ⟨Polynomial.C c, fun t => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P + Q, fun t => by simp [hP, hQ]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    exact ⟨P * Q, fun t => by simp [hP, hQ]⟩
  | mem x hx =>
    rcases hx with ((⟨⟨p, q⟩, rfl⟩ | ⟨p, rfl⟩) | ⟨k, rfl⟩) | ⟨p, rfl⟩
    · exact ⟨Polynomial.C (z.X p q) + Polynomial.X * Polynomial.C (D p q), fun t => by simp; ring⟩
    · exact ⟨Polynomial.C ((z.g p.1).val p.2.1 p.2.2), fun t => by simp⟩
    · exact ⟨Polynomial.C (((z.g k).val.det)⁻¹), fun t => by simp⟩
    · exact ⟨Polynomial.C (z.Y p.1 p.2.1 p.2.2), fun t => by simp⟩

/-! ### The weights -/

/-- `λ⁻²`, as a character of the group of `𝒳_3`. -/
def scaleWeight (n : ℕ) : EquivGroup (GL (Fin n) ℂ) n 3 →* ℂˣ :=
  ((MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _)))⁻¹ ^ 2

theorem scaleWeight_apply (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    scaleWeight n s = s.2.2.1⁻¹ ^ 2 :=
  rfl

variable (i) in
/-- The weight of `minorSection`. -/
def minorWeight : EquivGroup (GL (Fin n) ℂ) n 3 →* ℂˣ :=
  scaleWeight n * (copyEntry _ 0 (leftStrand i) * copyEntry _ 1 (leftStrand i) *
    (copyEntry _ 2 (leftStrand i) * copyEntry _ 2 (rightStrand i))⁻¹)

variable (i) in
/-- The weight of `oppositeSection`. -/
def oppositeWeight : EquivGroup (GL (Fin n) ℂ) n 3 →* ℂˣ :=
  scaleWeight n * (copyEntry _ 0 (leftStrand i) ^ 2 *
    (copyEntry _ 1 (rightStrand i) * copyEntry _ 2 (leftStrand i))⁻¹)

theorem scaleWeight_rootSubgroup (r : Root n 3) (t : ℂ) :
    scaleWeight n (rootSubgroup r t) = 1 := by
  simp [scaleWeight_apply, rootSubgroup]

theorem coe_copyEntry (k : Fin 3) (p : Fin n) (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    (copyEntry (GL (Fin n) ℂ) k p s : ℂ) = (s.2.1 k : GL (Fin n) ℂ).val p p :=
  rfl

theorem minorWeight_rootSubgroup (r : Root n 3) (t : ℂ) :
    minorWeight i (rootSubgroup r t) = 1 := by
  simp [minorWeight, copyEntry_rootSubgroup, scaleWeight_rootSubgroup]

theorem oppositeWeight_rootSubgroup (r : Root n 3) (t : ℂ) :
    oppositeWeight i (rootSubgroup r t) = 1 := by
  simp [oppositeWeight, copyEntry_rootSubgroup, scaleWeight_rootSubgroup]

theorem borelCharacter_single (k : Fin n) (m : ℤ) (b : borelSubgroup n) :
    (borelCharacter (Pi.single k m) b : ℂ) = (b : GL (Fin n) ℂ).val k k ^ m := by
  rw [borelCharacter_apply, Finset.prod_eq_single k (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem minorWeight_middleBorel (b : borelSubgroup n) :
    (minorWeight i (middleBorel b) : ℂ) =
      borelCharacter (Pi.single (leftStrand i) 1) b := by
  rw [borelCharacter_single]
  simp [minorWeight, scaleWeight_apply, copyEntry, middleBorel]

theorem oppositeWeight_middleBorel (b : borelSubgroup n) :
    (oppositeWeight i (middleBorel b) : ℂ) =
      borelCharacter (Pi.single (rightStrand i) (-1)) b := by
  rw [borelCharacter_single]
  simp [oppositeWeight, scaleWeight_apply, copyEntry, middleBorel]

theorem borel_inv_apply_self (b : borelSubgroup n) (k : Fin n) :
    ((b : GL (Fin n) ℂ)⁻¹).val k k = ((b : GL (Fin n) ℂ).val k k)⁻¹ :=
  (inv_eq_of_mul_eq_one_right (borel_diag_mul_inv b k)).symm

theorem borel_apply_self_ne_zero (b : borelSubgroup n) (k : Fin n) :
    (b : GL (Fin n) ℂ).val k k ≠ 0 :=
  left_ne_zero_of_mul_eq_one (borel_diag_mul_inv b k)

/-- Where `σ` is not zero the fibre product maps into the zeros of the equations of the unit. -/
theorem proj13_mem_unitLocus {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i)
    (hσ : crossingSection i ((proj12 n).toFun z) ≠ 0) :
    (proj13 n).toMorphism.toFun z ∈ unitLocus n := by
  refine forall_unitRow_eq_zero_iff.2 ⟨fun k l h => ?_, fun k l h => ?_⟩
  · exact (forall_crossingRow_eq_zero_iff.1 hz.1.1).1 k l h
  by_cases e : (k, l) = (rightStrand i, leftStrand i)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact (mul_eq_zero.1 (crossingSection_mul_eq_zero hz)).resolve_left hσ
  · exact mem_parabolicLocus.1 (isParabolic_proj13 hz.1) k l h e

theorem minorSection_smul {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i) (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    (minorSection i).1 (s • z) = (minorWeight i s : ℂ) * (minorSection i).1 z := by
  rw [minorSection_apply, minorSection_apply, (proj13 n).toMorphism.map_smul, (proj12 n).map_smul,
    blockMinor_transition_smul (isParabolic_proj13 hz.1), crossingSection_smul hz.1.1]
  have h₀ := mul_inv_cancel₀ (borel_apply_self_ne_zero (s.2.1 0) (rightStrand i))
  simp only [minorWeight, scaleWeight_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    Units.val_mul, Units.val_inv_eq_inv_val, coe_copyEntry, borel_inv_apply_self]
  show (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        (s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i) *
        (((s.2.1 2 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i))⁻¹ *
          ((s.2.1 2 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹) * _ *
      (((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * ((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        ((s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹) * _) = _
  linear_combination (((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) *
    (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
    (s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
    (((s.2.1 2 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i))⁻¹ *
      ((s.2.1 2 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹) *
    blockMinor i (transition ((proj13 n).toMorphism.toFun z)) *
      crossingSection i ((proj12 n).toFun z)) * h₀

variable (i) in
/-- The section when the negative crossing comes first: `(u u')_ii` times the minor of `u`
times `σ`. -/
def oppositeSection : (configurationSpace n 3).leftInvariants :=
  pullInvariant (proj13 n).toMorphism (transition_mem (leftStrand i) (leftStrand i)) *
    (pullInvariant (proj12 n) (blockMinor_transition_mem i) * firstSection i)

theorem oppositeSection_apply (z : (configurationSpace n 3).Point) :
    (oppositeSection i).1 z =
      transition ((proj13 n).toMorphism.toFun z) (leftStrand i) (leftStrand i) *
        (blockMinor i (transition ((proj12 n).toFun z)) *
          crossingSection i ((proj12 n).toFun z)) :=
  rfl

/-- The diagonal of `u` is multiplicative on the zeros of the equations of the unit. -/
theorem transition_smul_apply_self {w : (configurationSpace n 2).Point} (hw : w ∈ unitLocus n)
    (s : EquivGroup (GL (Fin n) ℂ) n 2) :
    transition (s • w) (leftStrand i) (leftStrand i) =
      (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        transition w (leftStrand i) (leftStrand i) *
        ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val (leftStrand i) (leftStrand i) := by
  have hu := (forall_unitRow_eq_zero_iff.1 hw).2
  have hne := leftStrand_lt_rightStrand i
  have hp : IsParabolic i 2 (transition w) := isParabolic_two_iff.2 fun k l h _ => hu k l h
  rw [transition_smul,
    mul_upper_apply_strands ((isParabolic_borel _).1.mul hp) (isParabolic_borel _).2 _ _ (.inl rfl)
      (.inl rfl),
    mul_upper_apply_strands (isParabolic_borel _).1 hp _ _ (.inl rfl) (.inl rfl),
    (borel_apply_eq_zero (s.2.1 1)).2 _ _ hne, hu _ _ hne, mul_zero, mul_zero, add_zero, add_zero]

theorem oppositeSection_smul {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i) (s : EquivGroup (GL (Fin n) ℂ) n 3) :
    (oppositeSection i).1 (s • z) = (oppositeWeight i s : ℂ) * (oppositeSection i).1 z := by
  rw [oppositeSection_apply, oppositeSection_apply, (proj13 n).toMorphism.map_smul,
    (proj12 n).map_smul, crossingSection_smul hz.1.1]
  rcases eq_or_ne (crossingSection i ((proj12 n).toFun z)) 0 with h | h
  · simp [h]
  rw [transition_smul_apply_self (proj13_mem_unitLocus hz h),
    blockMinor_transition_smul (crossingLocus_le_parabolicLocus hz.1.1)]
  have h₀ := mul_inv_cancel₀ (borel_apply_self_ne_zero (s.2.1 0) (rightStrand i))
  have h₁ := mul_inv_cancel₀ (borel_apply_self_ne_zero (s.2.1 1) (leftStrand i))
  simp only [oppositeWeight, scaleWeight_apply, MonoidHom.mul_apply, MonoidHom.inv_apply,
    MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    coe_copyEntry, borel_inv_apply_self]
  show (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) * _ *
        ((s.2.1 2 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i))⁻¹ *
      ((s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        (s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i) *
        (((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i))⁻¹ *
          ((s.2.1 1 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹) * _ *
      (((s.2.2.1 : ℂ))⁻¹ ^ 2 * ((s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        ((s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹) * _)) = _
  set a := (s.2.1 0 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i)
  set d := (s.2.1 0 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i)
  set c := (s.2.1 1 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i)
  set q := ((s.2.1 1 : GL (Fin n) ℂ).val (rightStrand i) (rightStrand i))⁻¹
  set e := ((s.2.1 2 : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i))⁻¹
  set U := transition ((proj13 n).toMorphism.toFun z) (leftStrand i) (leftStrand i)
  set m := blockMinor i (transition ((proj12 n).toFun z))
  set σ := crossingSection i ((proj12 n).toFun z)
  set l := ((s.2.2.1 : ℂ))⁻¹ ^ 2
  linear_combination (a ^ 2 * q * e * U * m * σ * l * c * c⁻¹) * h₀ +
    (a ^ 2 * q * e * U * m * σ * l) * h₁

/-! ### The map given by a section with a weight -/

/-- **A closed section with a weight gives an acyclic map** to the fixed forms. -/
theorem exists_isAcyclicMap_of_weight
    {σ : (configurationSpace n 3).leftInvariants} {W : EquivGroup (GL (Fin n) ℂ) n 3 →* ℂˣ}
    {c : Fin n → ℤ}
    (hσ : ∀ z ∈ equationLocus (crossingLocus i) i, ∀ s, σ.1 (s • z) = (W s : ℂ) * σ.1 z)
    (hWc : ∀ b, (W (middleBorel b) : ℂ) = borelCharacter c b)
    (hWr : ∀ r t, W (rootSubgroup r t) = 1) (hc : twistDegree i c = -1)
    (hmaps : ∀ z ∈ equationLocus (crossingLocus i) i, σ.1 z ≠ 0 →
      (proj13 n).toMorphism.toFun z ∈ unitLocus n)
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ equationLocus (crossingLocus i) i,
        G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants, ∀ z ∈ equationLocus (crossingLocus i) i,
        G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ equationLocus (crossingLocus i) i,
        a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ unitLocus n, a w = 0)
    {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
    {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}
    (hρ : ∀ x, ρ x 1 = ψ (restrictTorus n (proj13 n).toMorphism.copies x.1, x.2) 1 *
      (W (torusIncl (GL (Fin n) ℂ) n 3 x.1) : ℂ)) :
    ∃ f : (configurationSpace n 2).LocusForms (unitLocus n) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) i) ρ,
      IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction (unitLocus n) ψ)
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) i) ρ)
        ((configurationSpace n 2).locusOperator (unitLocus n) 0)
        ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f := by
  have hmiddle : ∀ t, ρ ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp
      (copyTorusHom n (1 : Fin 3)) t) 1 = (borelCharacter c (borelDiag t) : ℂ) := fun t => by
    have h : restrictTorus n (proj13 n).toMorphism.copies (copyTorusHom n (1 : Fin 3) t) = 1 :=
      Prod.ext (funext fun k => Pi.mulSingle_eq_of_ne (Fin.succAbove_ne 1 k) _) rfl
    rw [hρ]
    show ψ (restrictTorus n (proj13 n).toMorphism.copies (copyTorusHom n (1 : Fin 3) t), 1) 1 *
      (W (torusIncl (GL (Fin n) ℂ) n 3 (copyTorusHom n (1 : Fin 3) t)) : ℂ) = _
    rw [h, torusIncl_copyTorusHom_one, hWc]
    simp [Prod.mk_one_one]
  refine ⟨_, isAcyclicMap_imageHom hmiddle (fun b z hz => by rw [hσ z hz, hWc]) hmaps
    (fun z hz => hz.1.2) (fun w hw => potential_eq_zero_of_mem_unitLocus hw)
    (fun z hz => potential_proj13_eq_zero
      (fun w hw k l h => framedX_eq_zero_of_mem_crossingLocus hw h)
      (fun w hw k l h => conj_eq_zero_of_mem_crossingLocus hw h) hz)
    (fun s u z hz => ?_) (fun r t z hz => ?_) hc.ge hsurj hinj⟩
  · have h : restrictTorus n (proj13 n).toMorphism.copies (extendTorus n (proj13 n).copy s) = s :=
      Prod.ext (funext fun k =>
        Fin.insertNth_apply_succAbove (α := fun _ => Fin n → ℂˣ) (1 : Fin 3) 1 s.1 k) rfl
    rw [hρ, hσ z hz, h, map_inv, Units.val_inv_eq_inv_val, ← mul_assoc,
      mul_inv_cancel_right₀ (Units.ne_zero _)]
  · rw [hσ z hz, map_inv, hWr, inv_one, Units.val_one, one_mul]

/-! ### Detection and generation -/

/-- A point over one of the zeros of the equations of the unit, where the section is not zero. -/
theorem eq_zero_of_mul_minorSection {a : (configurationSpace n 2).Point → ℂ}
    (ha : a ∈ (configurationSpace n 2).leftInvariants)
    (h : ∀ z ∈ equationLocus (crossingLocus i) i,
      a ((proj13 n).toMorphism.toFun z) * (minorSection i).1 z = 0) :
    ∀ w ∈ unitLocus n, a w = 0 := by
  have hne := (leftStrand_lt_rightStrand i).ne
  -- first, where the section of the positive chart is not zero
  have key : ∀ w ∈ unitLocus n,
      transition w (rightStrand i) (rightStrand i) * framedX w (leftStrand i) (rightStrand i) +
        transition w (leftStrand i) (rightStrand i) *
          (framedX w (leftStrand i) (leftStrand i) -
            framedX w (rightStrand i) (rightStrand i)) ≠ 0 →
      a w = 0 := fun w hw hN => by
    obtain ⟨hX, hu⟩ := forall_unitRow_eq_zero_iff.1 hw
    set N := transition w (rightStrand i) (rightStrand i) *
        framedX w (leftStrand i) (rightStrand i) + transition w (leftStrand i) (rightStrand i) *
          (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i))
    set x := transition w (leftStrand i) (leftStrand i) *
      (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) / N
      with hx
    have hxN : x * N = transition w (leftStrand i) (leftStrand i) *
        (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i)) := by
      rw [hx, div_mul_cancel₀ _ hN]
    set z := chartPoint i 0 w x
    have h12 : (proj12 n).toFun z ∈ crossingLocus i := by
      refine forall_crossingRow_eq_zero_iff.2 ⟨fun k l hkl => hX k l hkl, fun k l hkl hkl' => ?_,
        ?_⟩
      · rw [transition_proj12_chartPoint, mul_chartMatrix_inv_apply]
        by_cases hl : l = rightStrand i
        · subst hl
          simpa using hu _ _ hkl
        by_cases hl' : l = leftStrand i
        · subst hl'
          have hk : rightStrand i < k := lt_of_le_of_ne
            ((leftStrand_covBy_rightStrand i).ge_of_gt hkl)
            fun e => hkl' (by rw [← e])
          simp [hne, hu _ _ hkl, hu _ _ hk]
        · simp [hl, hl', hu _ _ hkl]
      · rw [transition_proj12_chartPoint, framedX_proj12_chartPoint]
        simp only [mul_chartMatrix_inv_apply, if_neg hne, if_pos]
        rw [hu _ _ (leftStrand_lt_rightStrand i)]
        linear_combination -hxN
    have hz : z ∈ equationLocus (crossingLocus i) i := by
      refine (mem_equationLocus fun _ hw k l h => conj_eq_zero_of_mem_crossingLocus hw h).2
        ⟨⟨h12, chartPoint_mem_fibreAmbient 0 w x⟩, ?_⟩
      refine (fibreEquation_eq_mul ⟨h12, chartPoint_mem_fibreAmbient 0 w x⟩).trans ?_
      rw [proj13_toFun_chartPoint, hu _ _ (leftStrand_lt_rightStrand i), mul_zero]
    have h' := h z hz
    rw [proj13_toFun_chartPoint, minorSection_chartPoint hz] at h'
    exact (mul_eq_zero.1 h').resolve_right hN
  intro w hw
  obtain ⟨hX, hu⟩ := forall_unitRow_eq_zero_iff.1 hw
  have hd : transition w (rightStrand i) (rightStrand i) ≠ 0 := fun e => by
    have hdet : (transition w).IsUpperTriangular := fun k l hlk => hu k l hlk
    have hU := ((w.g 0)⁻¹ * w.g 1).isUnit.map Matrix.detMonoidHom
    refine hU.ne_zero ?_
    show (transition w).det = 0
    rw [det_of_isUpperTriangular hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ (rightStrand i)) e
  set E := (w.g 0).val * Matrix.single (leftStrand i) (rightStrand i) (1 : ℂ) * ((w.g 0)⁻¹).val
  let line : ℂ → (configurationSpace n 2).Point := fun t =>
    (⟨w.X + t • E, w.g, w.Y, w.Y_strict⟩ : ConfigPoint n 2)
  obtain ⟨P, hP⟩ := exists_polynomial_line E (BorelSpace.mem_leftInvariants.1 ha).1 w
  have hframe : ∀ t, framedX (line t) =
      framedX w + t • Matrix.single (leftStrand i) (rightStrand i) (1 : ℂ) := fun t => by
    show ((w.g 0)⁻¹).val * (w.X + t • E) * (w.g 0).val = _
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2
    simp only [E, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  have hline : ∀ t, line t ∈ unitLocus n := fun t =>
    forall_unitRow_eq_zero_iff.2 ⟨fun k l hkl => by
      rw [hframe, Matrix.add_apply, hX k l hkl, Matrix.smul_apply, Matrix.single_apply_of_ne,
        smul_zero, add_zero]
      rintro ⟨rfl, rfl⟩
      exact hkl.not_gt (leftStrand_lt_rightStrand i), hu⟩
  set N := transition w (rightStrand i) (rightStrand i) * framedX w (leftStrand i) (rightStrand i) +
    transition w (leftStrand i) (rightStrand i) *
      (framedX w (leftStrand i) (leftStrand i) - framedX w (rightStrand i) (rightStrand i))
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
    ((Set.finite_singleton (-N / transition w (rightStrand i) (rightStrand i))).infinite_compl.mono
      fun t ht => by
        refine (hP t).symm.trans (key _ (hline t) fun e => ht ?_)
        rw [Set.mem_singleton_iff, eq_div_iff hd]
        rw [show transition (line t) = transition w from rfl, hframe] at e
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
          and_self, if_pos, hne, hne.symm, and_false, false_and, if_false, mul_zero, mul_one,
          add_zero] at e
        linear_combination e)
  have h0 : a (line 0) = 0 := (hP 0).trans (by rw [hP0, Polynomial.eval_zero])
  rwa [show line 0 = w from ConfigPoint.ext (by simp [line]) rfl rfl] at h0

/-- **The semi-invariant functions of the twist are multiples of `minorSection`.** -/
theorem exists_eq_mul_minorSection {G : (configurationSpace n 3).Point → ℂ}
    (hG : G ∈ (configurationSpace n 3).leftInvariants)
    (hsemi : ∀ b, ∀ z ∈ equationLocus (crossingLocus i) i,
      G (middleBorel b • z) = (borelCharacter (Pi.single (leftStrand i) 1) b : ℂ) * G z) :
    ∃ a ∈ (configurationSpace n 2).leftInvariants, ∀ z ∈ equationLocus (crossingLocus i) i,
      G z = a ((proj13 n).toMorphism.toFun z) * (minorSection i).1 z := by
  have hne := (leftStrand_lt_rightStrand i).ne
  have hF := equationLocus_le_fibreAmbient (i := i) (crossingLocus i)
  obtain ⟨q, hq⟩ := exists_eq_sections (α := generatorConstant i) (β := generatorSlope i)
    (g := fun a => (productGenerator i a).1) hF _ (by simp [twistDegree, hne.symm])
    (fun G hG h0 => exists_eq_sum_productGenerator hG h0)
    (fun a z hz => productGenerator_eq_zero a hz) productGenerator_chartPoint_zero
    generator_chartPoint_one hG hsemi
  refine ⟨(∑ a, q a * generatorRatio i a : (configurationSpace n 2).leftInvariants),
    (∑ a, q a * generatorRatio i a : (configurationSpace n 2).leftInvariants).2, fun z hz => ?_⟩
  obtain ⟨e, he⟩ : ∃ e, chartScalar i e z ≠ 0 :=
    (exists_chartScalar_ne_zero (hF hz)).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  have hpt := chartPoint_mem_of_mem hF hz he
  rw [hq e z hz he]
  conv_rhs => arg 2; rw [eq_smul_chartPoint (hF hz) he]
  rw [minorSection_smul hpt, minorWeight_middleBorel, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [exists_generator_eq_minorSection a e _ _ hpt]
  show _ = (q a).1 _ * (generatorRatio i a).1 _ * _
  ring

/-- The minor of `u'`. -/
theorem blockMinor_proj13 {z : (configurationSpace n 3).Point}
    (hz : z ∈ equationLocus (crossingLocus i) i) :
    blockMinor i (transition ((proj13 n).toMorphism.toFun z)) =
      blockMinor i (transition ((proj12 n).toFun z)) *
        blockMinor i (transition ((proj23 n).toFun z)) := by
  rw [(transition_proj13 z).1, ← det_strandBlock, strandBlock_mul
    (isParabolic_transition (crossingLocus_le_parabolicLocus hz.1.1))
    (isParabolic_transition hz.1.2.1), Matrix.det_mul, det_strandBlock, det_strandBlock]

/-- On the zeros of the equations of the unit `(u u')_ii` is a unit. -/
theorem transitionInv_mul_apply_self {w : (configurationSpace n 2).Point}
    (hw : w ∈ unitLocus n) :
    transitionInv w (leftStrand i) (leftStrand i) *
      transition w (leftStrand i) (leftStrand i) = 1 := by
  have hu := (forall_unitRow_eq_zero_iff.1 hw).2
  have h := congrFun (congrFun (strandBlock_transitionInv_mul
    (mem_parabolicLocus.2 fun k l h (_ : (k, l) ≠ (rightStrand i, leftStrand i)) => hu k l h)) 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two, strandBlock_apply,
    hu _ _ (leftStrand_lt_rightStrand i)] using h

/-- A function killing `oppositeSection` vanishes on the zeros of the equations of the unit. -/
theorem eq_zero_of_mul_oppositeSection {a : (configurationSpace n 2).Point → ℂ}
    (ha : a ∈ (configurationSpace n 2).leftInvariants)
    (h : ∀ z ∈ equationLocus (crossingLocus i) i,
      a ((proj13 n).toMorphism.toFun z) * (oppositeSection i).1 z = 0) :
    ∀ w ∈ unitLocus n, a w = 0 := fun w hw => by
  have h0 := eq_zero_of_mul_minorSection
    (a := fun w => a w * transition w (leftStrand i) (leftStrand i))
    (mul_mem ha (transition_mem _ _)) (fun z hz => by
      have h' := h z hz
      rw [oppositeSection_apply] at h'
      rw [minorSection_apply, blockMinor_proj13 hz]
      linear_combination blockMinor i (transition ((proj23 n).toFun z)) * h') w hw
  exact (mul_eq_zero.1 h0).resolve_right
    (right_ne_zero_of_mul_eq_one (transitionInv_mul_apply_self hw))

/-- **The semi-invariant functions of the twist are multiples of `oppositeSection`.** -/
theorem exists_eq_mul_oppositeSection {G : (configurationSpace n 3).Point → ℂ}
    (hG : G ∈ (configurationSpace n 3).leftInvariants)
    (hsemi : ∀ b, ∀ z ∈ equationLocus (crossingLocus i) i,
      G (middleBorel b • z) = (borelCharacter (Pi.single (rightStrand i) (-1)) b : ℂ) * G z) :
    ∃ a ∈ (configurationSpace n 2).leftInvariants, ∀ z ∈ equationLocus (crossingLocus i) i,
      G z = a ((proj13 n).toMorphism.toFun z) * (oppositeSection i).1 z := by
  obtain ⟨a, ha, hGa⟩ := exists_eq_mul_minorSection (i := i)
    (G := fun z => blockMinor i (transition ((proj23 n).toFun z)) * G z)
    (mul_mem ((proj23 n).comp_mem_leftInvariants (blockMinor_transition_mem i)) hG)
    fun b z hz => by
      rw [hsemi b z hz, (proj23 n).map_smul, blockMinor_transition_smul hz.1.2.1,
        borelCharacter_single, borelCharacter_single, _root_.zpow_one, _root_.zpow_neg_one]
      have h := mul_inv_cancel₀ (borel_apply_self_ne_zero b (rightStrand i))
      show (b : GL (Fin n) ℂ).val _ _ * (b : GL (Fin n) ℂ).val _ _ *
        (((1 : GL (Fin n) ℂ)⁻¹).val _ _ * ((1 : GL (Fin n) ℂ)⁻¹).val _ _) * _ * _ = _
      simp only [inv_one, Units.val_one, Matrix.one_apply_eq, mul_one]
      linear_combination ((b : GL (Fin n) ℂ).val (leftStrand i) (leftStrand i) *
        blockMinor i (transition ((proj23 n).toFun z)) * G z) * h
  refine ⟨fun w => a w * transitionInv w (leftStrand i) (leftStrand i),
    mul_mem ha (transitionInv_mem _ _), fun z hz => ?_⟩
  have h := hGa z hz
  rw [minorSection_apply, blockMinor_proj13 hz] at h
  refine mul_left_cancel₀ (blockMinor_transition_ne_zero hz.1.2.1) (h.trans ?_)
  rw [oppositeSection_apply]
  rcases eq_or_ne (crossingSection i ((proj12 n).toFun z)) 0 with h0 | h0
  · simp [h0]
  have h1 := transitionInv_mul_apply_self (i := i) (proj13_mem_unitLocus hz h0)
  linear_combination -(a ((proj13 n).toMorphism.toFun z) *
    blockMinor i (transition ((proj23 n).toFun z)) *
    blockMinor i (transition ((proj12 n).toFun z)) *
    crossingSection i ((proj12 n).toFun z)) * h1

variable {ψ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
  {ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ}

/-- **The transfer when the negative crossing comes second.** -/
theorem exists_isAcyclicMap_minorSection
    (hρ : ∀ x, ρ x 1 = ψ (restrictTorus n (proj13 n).toMorphism.copies x.1, x.2) 1 *
      (minorWeight i (torusIncl (GL (Fin n) ℂ) n 3 x.1) : ℂ)) :
    ∃ f : (configurationSpace n 2).LocusForms (unitLocus n) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) i) ρ,
      IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction (unitLocus n) ψ)
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) i) ρ)
        ((configurationSpace n 2).locusOperator (unitLocus n) 0)
        ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f :=
  exists_isAcyclicMap_of_weight (fun _ hz s => minorSection_smul hz s) minorWeight_middleBorel
    minorWeight_rootSubgroup
    (by simp [twistDegree, (leftStrand_lt_rightStrand i).ne'])
    (fun z hz h => proj13_mem_unitLocus hz (right_ne_zero_of_mul h))
    (fun _ hG h => exists_eq_mul_minorSection hG h)
    (fun _ ha h => eq_zero_of_mul_minorSection ha h) hρ

/-- **The transfer when the negative crossing comes first.** -/
theorem exists_isAcyclicMap_oppositeSection
    (hρ : ∀ x, ρ x 1 = ψ (restrictTorus n (proj13 n).toMorphism.copies x.1, x.2) 1 *
      (oppositeWeight i (torusIncl (GL (Fin n) ℂ) n 3 x.1) : ℂ)) :
    ∃ f : (configurationSpace n 2).LocusForms (unitLocus n) ℂ →ₗ[ℂ]
        (proj13 n).locusInvariants (equationLocus (crossingLocus i) i) ρ,
      IsAcyclicMap (potential n) ((configurationSpace n 2).locusAction (unitLocus n) ψ)
        ((proj13 n).locusInvariantsAction (equationLocus (crossingLocus i) i) ρ)
        ((configurationSpace n 2).locusOperator (unitLocus n) 0)
        ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) f :=
  exists_isAcyclicMap_of_weight (fun _ hz s => oppositeSection_smul hz s)
    oppositeWeight_middleBorel oppositeWeight_rootSubgroup
    (by simp [twistDegree, (leftStrand_lt_rightStrand i).ne])
    (fun z hz h => proj13_mem_unitLocus hz (right_ne_zero_of_mul (right_ne_zero_of_mul h)))
    (fun _ hG h => exists_eq_mul_oppositeSection hG h)
    (fun _ ha h => eq_zero_of_mul_oppositeSection ha h) hρ

end OblomkovRozansky
