/-
Representations of the extended surface group of genus two by Pauli matrices.
-/
import Canon.Geometry.Manifold.FlatConnection.SUnModuli
import Canon.Lemmas.Surface.PunctureMarking
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Representations with central holonomy `-1`

The quaternion units `i` and `j` of `SU(2)` commute up to the sign given by the alternating form
of `(ℤ/2)²`.  Labelling the generators of the extended surface group of genus two by vectors whose
commutator signs multiply to `-1` gives a point with central holonomy `-1`, and for every element
some labelling makes its value commute with `i` and `j`, so that its trace is not zero.

## Main results

* `QuantisationTheory.ModuliPush.exists_trace_ne_zero`.
-/

open FlatConnection Matrix

noncomputable section

namespace QuantisationTheory.ModuliPush

/-- The labels of the units `±1`, `±i`, `±j`, `±ij`. -/
abbrev Label : Type := ZMod 2 × ZMod 2

/-- The alternating form on labels. -/
def pairing (k l : Label) : ZMod 2 :=
  k.1 * l.2 + k.2 * l.1

/-- The unit `i` of `SU(2)`. -/
def unitI : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![Complex.I, 0; 0, -Complex.I], by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [det_fin_two]⟩

/-- The unit `j` of `SU(2)`. -/
def unitJ : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![0, 1; -1, 0], by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [det_fin_two]⟩

/-- The unit of a label. -/
def pauli (k : Label) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  unitI ^ k.1.val * unitJ ^ k.2.val

/-- The sign of an element of `ℤ/2`, in the centre of `SU(2)`. -/
def sign (a : ZMod 2) : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  (specialUnitaryCentre 2 a).1

theorem coe_sign_one : (sign 1).1 = -1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [sign, specialUnitaryCentre, show (1 : ZMod 2).val = 1 from rfl, -ZMod.natCast_val,
      Complex.exp_pi_mul_I]

theorem sign_zero : sign 0 = 1 := by
  refine Subtype.ext ?_
  simp [sign, specialUnitaryCentre]

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
  · simp [sign_zero]
  · simp [sign_zero]
  · simp [sign_zero]
  · refine Subtype.ext ?_
    rw [show (1 : ZMod 2) + 1 = 0 from rfl, sign_zero, Submonoid.coe_mul, coe_sign_one]
    simp

theorem sign_mul_comm (a : ZMod 2) (M : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    sign a * M = M * sign a :=
  (Subgroup.mem_center_iff.1 (specialUnitaryCentre 2 a).2 M).symm

theorem pauli_mul_pauli (k l : Label) :
    pauli k * pauli l = sign (pairing k l) * (pauli l * pauli k) := by
  obtain ⟨a, b⟩ := k
  obtain ⟨c, e⟩ := l
  have h01 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hIJ : unitI * unitJ = sign 1 * (unitJ * unitI) := by
    refine Subtype.ext ?_
    simp only [Submonoid.coe_mul, coe_sign_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [unitI, unitJ, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : sign 1 * sign 1 = 1 := by
    rw [← sign_add, show (1 : ZMod 2) + 1 = 0 from rfl, sign_zero]
  have hJI : unitJ * unitI = sign 1 * (unitI * unitJ) := by
    rw [hIJ, ← mul_assoc, h2, one_mul]
  have hJI' : ∀ x, unitJ * (unitI * x) = sign 1 * (unitI * (unitJ * x)) := fun x => by
    rw [← mul_assoc, hJI]; simp only [mul_assoc]
  have hI' : ∀ x, unitI * (sign 1 * x) = sign 1 * (unitI * x) := fun x => by
    rw [← mul_assoc, ← sign_mul_comm, mul_assoc]
  have h2' : ∀ x, sign 1 * (sign 1 * x) = x := fun x => by rw [← mul_assoc, h2, one_mul]
  have v0 : (0 : ZMod 2).val = 0 := rfl
  have v1 : (1 : ZMod 2).val = 1 := rfl
  have h11 : (1 : ZMod 2) + 1 = 0 := rfl
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;>
    rcases h01 c with rfl | rfl <;> rcases h01 e with rfl | rfl <;>
    simp only [pauli, pairing, v0, v1, pow_zero, pow_one, one_mul, mul_one, mul_zero,
      add_zero, zero_add, h11, sign_zero]
  all_goals simp only [mul_assoc, hJI, hJI', hI', h2']

/-- Every parity vector of the four generators has a labelling with total sign `-1` that sends it
to zero. -/
theorem exists_labels : ∀ a b c e : ZMod 2, ∃ k₁ k₂ k₃ k₄ : Label,
    pairing k₁ k₂ + pairing k₃ k₄ = 1 ∧
      (a * k₁.1 + b * k₂.1 + c * k₃.1 + e * k₄.1 = 0 ∧
        a * k₁.2 + b * k₂.2 + c * k₃.2 + e * k₄.2 = 0) := by
  unfold Label pairing
  decide +kernel

/-- An element that commutes with `i` and `j` has non-zero trace. -/
theorem trace_ne_zero_of_commute {M : Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hI : M * unitI = unitI * M) (hJ : M * unitJ = unitJ * M) : Matrix.trace M.1 ≠ 0 := by
  have h1 := congrFun (congrFun (congrArg Subtype.val hI) 0) 1
  have h2 := congrFun (congrFun (congrArg Subtype.val hI) 1) 0
  have h3 := congrFun (congrFun (congrArg Subtype.val hJ) 0) 1
  simp [unitI, unitJ, Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  have hd := (mem_specialUnitaryGroup_iff.1 M.2).2
  rw [det_fin_two] at hd
  have h01 : M.1 0 1 = 0 :=
    (mul_eq_zero.1 (show M.1 0 1 * Complex.I = 0 by linear_combination (-1 / 2 : ℂ) * h1))
      |>.resolve_right Complex.I_ne_zero
  intro ht
  rw [Matrix.trace_fin_two, h3] at ht
  rw [h01, h3] at hd
  have : M.1 1 1 = 0 := by linear_combination ht / 2
  rw [this] at hd
  simp at hd

/-- The labelling of the generators by four labels. -/
def labelling (k₁ k₂ k₃ k₄ : Label) (x : Fin 2 × Fin 2) : Label :=
  if x = (0, 0) then k₁ else if x = (0, 1) then k₂ else if x = (1, 0) then k₃ else k₄

/-- The homomorphism of the extension to a commutative group given on the generators, killing
`J`. -/
def abelianHom {V : Type*} [CommGroup V] (t : Fin 2 × Fin 2 → V) :
    SurfaceGroupExtension 2 →* V :=
  PresentedGroup.toGroup (f := fun o => o.elim 1 t) <| by
    rintro r (rfl | ⟨x, rfl⟩)
    · simp [surfaceWord, List.finRange_succ, FreeGroup.map.mk, FreeGroup.lift_mk, mul_comm,
        mul_left_comm]
    · simp

/-- For every element of the extension of genus two some point with central holonomy `-1` has
non-zero trace at it. -/
theorem exists_trace_ne_zero (X : SurfaceGroupExtension 2) :
    ∃ ρ : centralHolonomyVariety 2 _ (specialUnitaryCentre 2 (1 : ZMod 2)),
      Matrix.trace (PresentedGroup.toGroup ρ.2.1 X).1 ≠ 0 := by
  let E := abelianHom fun x : Fin 2 × Fin 2 =>
    Multiplicative.ofAdd (Pi.single x 1 : Fin 2 × Fin 2 → ZMod 2)
  set v : Fin 2 × Fin 2 → ZMod 2 := (E X).toAdd with hv
  obtain ⟨k₁, k₂, k₃, k₄, hsum, hv₁, hv₂⟩ :=
    exists_labels (v (0, 0)) (v (0, 1)) (v (1, 0)) (v (1, 1))
  set t := labelling k₁ k₂ k₃ k₄ with ht
  let e : Option (Fin 2 × Fin 2) → Matrix.specialUnitaryGroup (Fin 2) ℂ := fun o =>
    o.elim (sign 1) fun x => pauli (t x)
  have hrel : ∀ r ∈ surfaceExtensionRels 2, FreeGroup.lift e r = 1 := by
    rintro r (rfl | ⟨x, rfl⟩)
    · have hcomm : ∀ k l, pauli k * pauli l * (pauli k)⁻¹ * (pauli l)⁻¹ = sign (pairing k l) :=
        fun k l => by rw [pauli_mul_pauli]; group
      have h := congrArg sign hsum
      rw [sign_add, ← hcomm, ← hcomm] at h
      simp [surfaceWord, List.finRange_succ, FreeGroup.map.mk, FreeGroup.lift_mk, e, t, labelling,
        mul_inv_eq_one]
      simpa [mul_assoc] using h
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, mul_inv_eq_iff_eq_mul, one_mul]
      exact sign_mul_comm _ _
  refine ⟨⟨e, hrel, rfl⟩, ?_⟩
  set ψ := PresentedGroup.toGroup hrel with hψ
  let Λ := abelianHom fun x => Multiplicative.ofAdd (t x)
  have key : ∀ (l : Label) (y : SurfaceGroupExtension 2),
      ψ y * pauli l = sign (pairing (Λ y).toAdd l) * (pauli l * ψ y) := by
    intro l y
    have hy : y ∈ Subgroup.closure
        (Set.range (PresentedGroup.of (rels := surfaceExtensionRels 2))) := by
      rw [PresentedGroup.closure_range_of]; trivial
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨o, rfl⟩ := hz
      rcases o with - | x
      · simp [hψ, Λ, abelianHom, e, pairing, sign_zero, sign_mul_comm]
      · simp only [hψ, Λ, abelianHom, e, PresentedGroup.toGroup.of, Option.elim_some, toAdd_ofAdd]
        exact pauli_mul_pauli _ _
    | one => simp [pairing, sign_zero]
    | mul a b _ _ ha hb =>
      have h : pairing (Λ (a * b)).toAdd l = pairing (Λ a).toAdd l + pairing (Λ b).toAdd l := by
        simp [pairing]; ring
      rw [map_mul, h, sign_add, mul_assoc (ψ a), hb, ← mul_assoc (ψ a), ← sign_mul_comm,
        mul_assoc, ← mul_assoc (ψ a) (pauli l), ha]
      simp only [← mul_assoc]
      rw [sign_mul_comm (pairing (Λ b).toAdd l) (sign _)]
    | inv a _ ha =>
      have h : pairing (Λ a⁻¹).toAdd l = pairing (Λ a).toAdd l := by
        simp [pairing, ZMod.neg_eq_self_mod_two]
      have e' := congrArg (fun z => (ψ a)⁻¹ * z * (ψ a)⁻¹) ha
      simp only [← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right] at e'
      rw [map_inv, h, e', ← sign_mul_comm, ← mul_assoc, ← mul_assoc, ← sign_add,
        CharTwo.add_self_eq_zero, sign_zero, one_mul]
  have hΛ : (Λ X).toAdd = (0, 0) := by
    let lin : Multiplicative (Fin 2 × Fin 2 → ZMod 2) →* Multiplicative Label :=
      { toFun := fun w => Multiplicative.ofAdd
          (w.toAdd (0, 0) • k₁ + w.toAdd (0, 1) • k₂ + w.toAdd (1, 0) • k₃ + w.toAdd (1, 1) • k₄)
        map_one' := by simp
        map_mul' := fun w w' => congrArg Multiplicative.ofAdd (by simp [add_smul]; abel) }
    have h : Λ = lin.comp E := PresentedGroup.ext fun o => by
      rcases o with - | ⟨i, j⟩
      · simp [Λ, E, abelianHom]
      · fin_cases i <;> fin_cases j <;>
          simp [Λ, E, lin, abelianHom, t, labelling]
    rw [h]
    exact Prod.ext (by simpa [lin, v] using hv₁) (by simpa [lin, v] using hv₂)
  refine trace_ne_zero_of_commute ?_ ?_
  · have h := key (1, 0) X
    simpa [hΛ, pairing, sign_zero, pauli, show (1 : ZMod 2).val = 1 from rfl] using h
  · have h := key (0, 1) X
    simpa [hΛ, pairing, sign_zero, pauli, show (1 : ZMod 2).val = 1 from rfl] using h

end QuantisationTheory.ModuliPush
