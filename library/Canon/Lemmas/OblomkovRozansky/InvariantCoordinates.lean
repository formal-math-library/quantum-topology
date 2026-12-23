/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Mathlib.Algebra.MvPolynomial.Funext
import Canon.Lemmas.OblomkovRozansky.GeneratorSequences
import Canon.MatrixFactorization.Equivariant.Differential
import Canon.OblomkovRozansky.Generators

/-!
# Coordinates on the invariant functions of `𝒳_2`

The functions on `𝒳_2` invariant under `GL_n` are the polynomial ring in the entries of
`X̃ = g₁⁻¹ X g₁`, of `u = g₁⁻¹ g₂` and of `Y₁`, `Y₂` above the diagonal, localised at `det u`.

## Main definitions

* `OblomkovRozansky.InvariantVar`, `OblomkovRozansky.invariantHom`: coordinates and evaluation.

## Main results

* `OblomkovRozansky.framedX_smul`, `OblomkovRozansky.transition_smul`: the action.
* `OblomkovRozansky.isLocalization_leftInvariants`: the localisation.
-/

noncomputable section

open Matrix MatrixFactorization MvPolynomial

namespace OblomkovRozansky

variable {n : ℕ}

/-- The action on `X̃`. -/
theorem framedX_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (z : (configurationSpace n 2).Point) :
    framedX (s • z) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((s.2.1 0 : GL (Fin n) ℂ).val * framedX z * ((s.2.1 0 : GL (Fin n) ℂ)⁻¹).val) := by
  have hg : (s • z).g 0 = s.1 * z.g 0 * (s.2.1 0 : GL (Fin n) ℂ)⁻¹ := smul_g s z 0
  have hX : (s • z).X = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) • (s.1.val * z.X * (s.1⁻¹).val) := smul_X s z
  simp only [framedX, hg, hX, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]

/-- The action on `u`. -/
theorem transition_smul (s : EquivGroup (GL (Fin n) ℂ) n 2) (z : (configurationSpace n 2).Point) :
    transition (s • z) = (s.2.1 0 : GL (Fin n) ℂ).val * transition z *
      ((s.2.1 1 : GL (Fin n) ℂ)⁻¹).val := by
  have hg : ∀ k, (s • z).g k = s.1 * z.g k * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := smul_g s z
  simp [transition, hg, mul_assoc]

theorem framedX_translate (g : GL (Fin n) ℂ) (z : (configurationSpace n 2).Point) :
    framedX (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = framedX z := by
  simp [framedX_smul]

theorem transition_translate (g : GL (Fin n) ℂ) (z : (configurationSpace n 2).Point) :
    transition (((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) • z) = transition z := by
  simp [transition_smul]

theorem framedX_mem (i j : Fin n) :
    (fun z => framedX z i j) ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => by rw [framedX_translate]⟩
  show (fun z : ConfigPoint n 2 => (((z.g 0)⁻¹).val * z.X * (z.g 0).val) i j) ∈ configRing n 2
  exact matrixMul_mem (matrixMul_mem (gInv_mem_configRing 0) X_mem_configRing)
    (g_mem_configRing 0) i j

theorem transition_mem (i j : Fin n) :
    (fun z => transition z i j) ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨?_, fun g z => by rw [transition_translate]⟩
  show (fun z : ConfigPoint n 2 => ((z.g 0)⁻¹ * z.g 1).val i j) ∈ configRing n 2
  simpa using matrixMul_mem (gInv_mem_configRing 0) (g_mem_configRing 1) i j

theorem Y_mem (k : Fin 2) (i j : Fin n) :
    (fun z : ConfigPoint n 2 => z.Y k i j) ∈ (configurationSpace n 2).leftInvariants := by
  refine BorelSpace.mem_leftInvariants.2 ⟨Y_mem_configRing k i j, fun g z => ?_⟩
  exact congrFun (congrFun ((smul_Y ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) z k).trans
    (by simp)) i) j

/-- The coordinates of the invariant functions: the entries of `X̃`, of `u`, and of the `Y_k` above
the diagonal. -/
abbrev InvariantVar (n : ℕ) : Type :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Root n 2

/-- The variable of an entry of `X̃`. -/
abbrev xVar (i j : Fin n) : InvariantVar n :=
  .inl (i, j)

/-- The variable of an entry of `u`. -/
abbrev uVar (i j : Fin n) : InvariantVar n :=
  .inr (.inl (i, j))

/-- The value of a coordinate. -/
def invariantValue : InvariantVar n → (configurationSpace n 2).Point → ℂ
  | .inl p, z => framedX z p.1 p.2
  | .inr (.inl p), z => transition z p.1 p.2
  | .inr (.inr a), z => ConfigPoint.Y z a.copy a.row a.col

theorem invariantValue_mem (v : InvariantVar n) :
    invariantValue v ∈ (configurationSpace n 2).leftInvariants := by
  rcases v with p | p | a
  · exact framedX_mem p.1 p.2
  · exact transition_mem p.1 p.2
  · exact Y_mem a.copy a.row a.col

/-- The evaluation of polynomials in the invariant coordinates. -/
def invariantHom (n : ℕ) :
    MvPolynomial (InvariantVar n) ℂ →ₐ[ℂ] (configurationSpace n 2).leftInvariants :=
  aeval fun v => ⟨invariantValue v, invariantValue_mem v⟩

theorem invariantHom_apply (p : MvPolynomial (InvariantVar n) ℂ)
    (z : (configurationSpace n 2).Point) :
    (invariantHom n p).1 z = eval (fun v => invariantValue v z) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [invariantHom, Pi.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval_mul, ← hp, eval_X]
    simp [invariantHom]

theorem invariantHom_X (v : InvariantVar n) :
    (invariantHom n (X v)).1 = invariantValue v :=
  funext fun z => by simp [invariantHom_apply]

theorem eval_varMatrix_det (x : InvariantVar n → ℂ) :
    eval x (varMatrix ℂ uVar).det = (Matrix.of fun i j : Fin n => x (uVar i j)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

theorem invariantHom_det (z : (configurationSpace n 2).Point) :
    (invariantHom n (varMatrix ℂ uVar).det).1 z = (transition z).det := by
  rw [invariantHom_apply, eval_varMatrix_det]
  rfl

theorem varMatrix_det_ne_zero : (varMatrix ℂ (uVar (n := n))).det ≠ 0 := fun h => by
  have := invariantHom_det (n := n) (⟨0, 1, 0, fun _ _ _ _ => rfl⟩ : ConfigPoint n 2)
  rw [h, map_zero] at this
  simp [transition] at this
  exact zero_ne_one this

/-- The invariant coordinates are independent. -/
theorem invariantHom_injective (n : ℕ) : Function.Injective (invariantHom n) := by
  refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
  have h : (varMatrix ℂ uVar).det * p = 0 := by
    refine MvPolynomial.funext fun x => ?_
    rw [map_mul, map_zero]
    by_cases hD : eval x (varMatrix ℂ uVar).det = 0
    · rw [hD, zero_mul]
    · rw [eval_varMatrix_det] at hD
      let z : ConfigPoint n 2 :=
        { X := .of fun i j => x (xVar i j)
          g := fun k => if k = 0 then 1 else GeneralLinearGroup.mkOfDetNeZero _ hD
          Y := fun k => .of fun i j => if h : i < j then x (.inr (.inr ⟨k, i, j, h⟩)) else 0
          Y_strict := fun k i j h => by simp [h.not_gt] }
      have hx : (fun v => invariantValue v z) = x := by
        funext v
        rcases v with ⟨i, j⟩ | ⟨i, j⟩ | a
        · simp [invariantValue, framedX, z]
        · simp [invariantValue, transition, z]
        · simp [invariantValue, z, a.row_lt_col]
      have := invariantHom_apply p (z : (configurationSpace n 2).Point)
      rw [hp, hx] at this
      rw [← this]
      exact mul_zero _
  exact (mul_eq_zero.1 h).resolve_left varMatrix_det_ne_zero

/-- A regular function at the point moved to the slice is a polynomial in the invariant
coordinates divided by a power of `det u`. -/
theorem exists_mul_det_pow {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    ∃ (k : ℕ) (p : MvPolynomial (InvariantVar n) ℂ), ∀ z : (configurationSpace n 2).Point,
      a ((coordinateSection 0).frameInv z • z) * (transition z).det ^ k =
        eval (fun v => invariantValue v z) p := by
  have hg : ∀ (z : (configurationSpace n 2).Point) k,
      ((coordinateSection 0).frameInv z • z).g k = (z.g 0)⁻¹ * z.g k := fun z k =>
    (smul_g ((coordinateSection 0).frameInv z) z k).trans (by
      simp [StrongSection.frameInv, coordinateSection])
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · refine ⟨0, .X (.inl q), fun z => ?_⟩
      rw [pow_zero, mul_one, eval_X]
      show ((coordinateSection 0).frameInv z • z).X q.1 q.2 = framedX z q.1 q.2
      refine congrFun (congrFun ((smul_X ((coordinateSection 0).frameInv z) z).trans ?_) q.1) q.2
      simp [StrongSection.frameInv, coordinateSection, framedX]
    · rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · refine ⟨0, C ((1 : Matrix (Fin n) (Fin n) ℂ) i j), fun z => ?_⟩
        rw [pow_zero, mul_one, eval_C]
        show (((coordinateSection 0).frameInv z • z).g 0).val i j = _
        rw [hg, inv_mul_cancel, Units.val_one]
      · refine ⟨0, .X (uVar i j), fun z => ?_⟩
        rw [pow_zero, mul_one, eval_X]
        show (((coordinateSection 0).frameInv z • z).g 1).val i j = _
        rw [hg]
        rfl
    · rcases Fin.exists_fin_two.1 ⟨k, rfl⟩ with rfl | rfl
      · refine ⟨0, 1, fun z => ?_⟩
        rw [pow_zero, mul_one, map_one]
        show ((((coordinateSection 0).frameInv z • z).g 0).val.det)⁻¹ = 1
        rw [hg, inv_mul_cancel, Units.val_one, det_one, inv_one]
      · refine ⟨1, 1, fun z => ?_⟩
        rw [pow_one, map_one]
        show ((((coordinateSection 0).frameInv z • z).g 1).val.det)⁻¹ * _ = 1
        rw [hg]
        refine inv_mul_cancel₀ ?_
        exact ((Matrix.isUnit_iff_isUnit_det _).1 ((z.g 0)⁻¹ * z.g 1).isUnit).ne_zero
    · by_cases h : q.2.1 < q.2.2
      · refine ⟨0, .X (.inr (.inr ⟨q.1, q.2.1, q.2.2, h⟩)), fun z => ?_⟩
        rw [pow_zero, mul_one, eval_X]
        refine congrFun (congrFun ((smul_Y ((coordinateSection 0).frameInv z) z q.1).trans ?_) _) _
        simp [StrongSection.frameInv]
      · refine ⟨0, 0, fun z => ?_⟩
        rw [map_zero, pow_zero, mul_one]
        exact ((coordinateSection 0).frameInv z • z).Y_strict q.1 q.2.1 q.2.2 (not_lt.1 h)
  | algebraMap c => exact ⟨0, C c, fun z => by rw [pow_zero, mul_one, eval_C]; rfl⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨k, p, hp⟩ := ihx
    obtain ⟨l, q, hq⟩ := ihy
    refine ⟨k + l, p * (varMatrix ℂ uVar).det ^ l + q * (varMatrix ℂ uVar).det ^ k, fun z => ?_⟩
    have hdet : eval (fun v => invariantValue v z) (varMatrix ℂ uVar).det = (transition z).det :=
      (invariantHom_apply _ z).symm.trans (invariantHom_det z)
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hdet, ← hp, ← hq]
    show (x _ + y _) * _ = _
    ring
  | mul x y hx hy ihx ihy =>
    obtain ⟨k, p, hp⟩ := ihx
    obtain ⟨l, q, hq⟩ := ihy
    exact ⟨k + l, p * q, fun z => by rw [map_mul, ← hp, ← hq]; show x _ * y _ * _ = _; ring⟩

/-- The coordinate polynomials act on the invariant functions through evaluation. -/
@[reducible] def invariantAlgebra (n : ℕ) : Algebra (MvPolynomial (InvariantVar n) ℂ)
    (configurationSpace n 2).leftInvariants :=
  (invariantHom n).toRingHom.toAlgebra

attribute [local instance] invariantAlgebra

/-- The invariant functions are the localisation of the polynomial ring at `det u`. -/
theorem isLocalization_leftInvariants (n : ℕ) :
    IsLocalization.Away (varMatrix ℂ (uVar (n := n))).det
      (configurationSpace n 2).leftInvariants := by
  have hdet : ∀ z : (configurationSpace n 2).Point, (transition z).det ≠ 0 := fun z =>
    ((Matrix.isUnit_iff_isUnit_det _).1 ((z.g 0)⁻¹ * z.g 1).isUnit).ne_zero
  have hunit : IsUnit (invariantHom n (varMatrix ℂ uVar).det) := by
    have hc : (fun z : ConfigPoint n 2 => (z.g 0).val.det * ((z.g 1).val.det)⁻¹) ∈
        configRing n 2 :=
      mul_mem (matrixDet_mem (g_mem_configRing 0)) (detInv_mem_configRing 1)
    have he : (fun z => ((transition z).det)⁻¹) =
        fun z : ConfigPoint n 2 => (z.g 0).val.det * ((z.g 1).val.det)⁻¹ := by
      funext z
      simp [transition, Matrix.coe_units_inv, Matrix.det_nonsing_inv, mul_comm]
    refine IsUnit.of_mul_eq_one ⟨fun z => ((transition z).det)⁻¹,
      BorelSpace.mem_leftInvariants.2 ⟨he ▸ hc, fun g z => by rw [transition_translate]⟩⟩
      (Subtype.ext (funext fun z => ?_))
    show (invariantHom n (varMatrix ℂ uVar).det).1 z * _ = 1
    rw [invariantHom_det]
    exact mul_inv_cancel₀ (hdet z)
  refine ⟨fun ⟨y, k, hk⟩ => ?_, fun a => ?_, fun {x y} h => ⟨1, by
    rw [Submonoid.coe_one, one_mul, one_mul]
    exact invariantHom_injective n h⟩⟩
  · subst hk
    exact (map_pow (invariantHom n) _ k).symm ▸ hunit.pow k
  · obtain ⟨k, p, hp⟩ := exists_mul_det_pow (BorelSpace.mem_leftInvariants.1 a.2).1
    refine ⟨⟨p, ⟨(varMatrix ℂ uVar).det ^ k, k, rfl⟩⟩, Subtype.ext (funext fun z => ?_)⟩
    simp only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow]
    show a.1 z * ((invariantHom n (varMatrix ℂ uVar).det).1 z) ^ k = _
    rw [invariantHom_det, invariantHom_apply, ← hp z]
    congr 1
    exact ((BorelSpace.mem_leftInvariants.1 a.2).2 _ z).symm

end OblomkovRozansky
