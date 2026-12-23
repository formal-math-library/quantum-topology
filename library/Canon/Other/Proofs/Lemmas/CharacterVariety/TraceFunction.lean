import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing

/-!
# Trace functions of representations in `SL(2, k)`

Over an algebraically closed field of any characteristic a function `f` on a group with `f 1 = 2`
and `f g * f h = f (g * h) + f (g * h⁻¹)` is the trace of a representation in `SL(2, k)`.

The function extends linearly to the group algebra; modulo the kernel of its trace form this is an
algebra in which every `x` is a root of `X ^ 2 - f x * X + n` for a scalar `n`. If all these
polynomials have a double root the representation is scalar. Otherwise there is an idempotent of
trace one, whose Peirce decomposition has one dimensional diagonal and at most one dimensional
off-diagonal pieces, which gives the matrix coefficients.
-/

open Matrix
open scoped MatrixGroups

namespace Canon.CharacterVariety

variable {k : Type*} [Field k] {A : Type*} [Ring A] [Algebra k A]

/-- A symmetric non-degenerate trace of degree two on an algebra. -/
structure IsDegreeTwoTrace (t : A →ₗ[k] k) : Prop where
  /-- The trace of one is two. -/
  map_one : t 1 = 2
  /-- The trace is symmetric. -/
  comm : ∀ x y, t (x * y) = t (y * x)
  /-- The trace form is non-degenerate. -/
  nondegenerate : ∀ x, (∀ y, t (x * y) = 0) → x = 0
  /-- Every element is a root of a quadratic polynomial with its trace as coefficient. -/
  quadratic : ∀ x, ∃ c : k, x * x = t x • x - c • (1 : A)

namespace IsDegreeTwoTrace

variable {t : A →ₗ[k] k}

/-- A corner of an idempotent of trace one consists of the multiples of the idempotent. -/
theorem corner_eq_smul (h : IsDegreeTwoTrace t) {e : A} (he : e * e = e) (hte : t e = 1) (x : A) :
    e * x * e = t (e * x) • e := by
  obtain ⟨y, hy⟩ : ∃ y, y = e * x * e := ⟨_, rfl⟩
  have hey : e * y = y := by rw [hy, ← mul_assoc, ← mul_assoc, he]
  have hye : y * e = y := by rw [hy, mul_assoc, he]
  have hty : t y = t (e * x) := by rw [hy, h.comm, ← mul_assoc, he]
  have hne : (1 - e : A) ≠ 0 := fun h0 => by
    have := congrArg t (sub_eq_zero.1 h0)
    rw [h.map_one, hte] at this
    exact one_ne_zero (α := k) (by linear_combination this)
  have key : ∀ z : A, e * z = z → z * z = t z • z := by
    intro z hz
    obtain ⟨c, hc⟩ := h.quadratic z
    have hzero : c • (1 - e) = 0 := by
      have h' : (1 - e) * (z * z) = (1 - e) * (t z • z - c • (1 : A)) := by rw [hc]
      rw [← mul_assoc, mul_sub (1 - e), mul_smul_comm, mul_smul_comm, mul_one, sub_mul 1 e z,
        one_mul, hz, sub_self, zero_mul, smul_zero, zero_sub] at h'
      exact neg_eq_zero.1 h'.symm
    rw [hc, (smul_eq_zero.1 hzero).resolve_right hne, zero_smul, sub_zero]
  have h1 := key y hey
  have h2 := key (y + e) (by rw [mul_add, hey, he])
  rw [add_mul, mul_add, mul_add, hey, hye, he, h1, map_add, hte, add_smul, one_smul, smul_add] at h2
  rw [← hy, ← hty]
  linear_combination (norm := module) h2

/-- An idempotent of trace one gives a representation by two by two matrices with the trace. -/
theorem exists_monoidHom_of_idempotent (h : IsDegreeTwoTrace t) {e : A} (he : e * e = e)
    (hte : t e = 1) : ∃ ρ : A →* Matrix (Fin 2) (Fin 2) k, (∀ x, (ρ x).trace = t x) ∧
      ∀ x, x * x = t x • x - 1 → (ρ x).det = 1 := by
  obtain ⟨e', he'⟩ : ∃ e', e' = 1 - e := ⟨_, rfl⟩
  have hee' : e * e' = 0 := by rw [he', mul_sub, mul_one, he, sub_self]
  have he'e : e' * e = 0 := by rw [he', sub_mul, one_mul, he, sub_self]
  have he'2 : e' * e' = e' := by rw [he', sub_mul, one_mul, ← he', hee', sub_zero]
  have hte' : t e' = 1 := by
    rw [he', map_sub, h.map_one, hte]
    ring
  have hsum : e + e' = 1 := by rw [he']; abel
  obtain ⟨u, v, hu, hv, hright, hleft, huv⟩ : ∃ u v : A, u = e * u * e' ∧ v = e' * v * e ∧
      (∀ x, e * x * e' = t (x * v) • u) ∧ (∀ x, e' * x * e = t (x * u) • v) ∧
      (u * v = e ∧ v * u = e' ∨ u = 0 ∧ v = 0) := by
    by_cases hex : ∃ x y, t (e * x * e' * y) ≠ 0
    · obtain ⟨x₀, y₀, hxy⟩ := hex
      obtain ⟨u, hu₀⟩ : ∃ u, u = (t (e * x₀ * e' * y₀))⁻¹ • (e * x₀ * e') := ⟨_, rfl⟩
      obtain ⟨v, hv₀⟩ : ∃ v, v = e' * y₀ * e := ⟨_, rfl⟩
      have hu : u = e * u * e' := by
        simp only [hu₀, mul_smul_comm, smul_mul_assoc, ← mul_assoc, he]
        simp only [mul_assoc, he'2]
      have hv : v = e' * v * e := by
        simp only [hv₀, ← mul_assoc, he'2]
        simp only [mul_assoc, he]
      have huv : t (u * v) = 1 := by
        have : t (e * x₀ * e' * (e' * y₀ * e)) = t (e * x₀ * e' * y₀) := by
          rw [← mul_assoc, ← mul_assoc, mul_assoc (e * x₀) e' e', he'2, h.comm,
            ← mul_assoc, ← mul_assoc, ← mul_assoc, he]
        rw [hu₀, hv₀, smul_mul_assoc, map_smul, smul_eq_mul, this, inv_mul_cancel₀ hxy]
      have huv' : u * v = e := by
        have h1 : e * (u * v) * e = u * v := by
          rw [hu, hv]
          simp only [← mul_assoc, he]
          simp only [mul_assoc, he]
        have h2 : e * (u * v) = u * v := by rw [← h1, ← mul_assoc, ← mul_assoc e e, he]
        rw [← h1, h.corner_eq_smul he hte, h2, huv, one_smul]
      have hvu : v * u = e' := by
        have h1 : e' * (v * u) = v * u := by
          rw [hv, ← mul_assoc, ← mul_assoc, ← mul_assoc, he'2]
        have h1' : e' * (v * u) * e' = v * u := by
          rw [h1, hu]
          simp only [mul_assoc, he'2]
        rw [← h1', h.corner_eq_smul he'2 hte', h1, h.comm, huv, one_smul]
      refine ⟨u, v, hu, hv, fun x => ?_, fun x => ?_, .inl ⟨huv', hvu⟩⟩
      · calc e * x * e' = u * v * (e * x * e') := by
              rw [huv', ← mul_assoc, ← mul_assoc, he]
          _ = u * (e' * (v * x) * e') := by
              rw [hv]
              simp only [mul_assoc]
              rw [← mul_assoc e' e', he'2, ← mul_assoc e e, he]
          _ = t (x * v) • u := by
              rw [h.corner_eq_smul he'2 hte', mul_smul_comm, hu, mul_assoc _ e' e', he'2]
              congr 1
              rw [hv, ← mul_assoc, ← mul_assoc, ← mul_assoc, he'2, h.comm]
      · calc e' * x * e = v * u * (e' * x * e) := by
              rw [hvu, ← mul_assoc, ← mul_assoc, he'2]
          _ = v * (e * (u * x) * e) := by
              rw [hu]
              simp only [mul_assoc]
              rw [← mul_assoc e e, he, ← mul_assoc e' e', he'2]
          _ = t (x * u) • v := by
              rw [h.corner_eq_smul he hte, mul_smul_comm, hv, mul_assoc _ e e, he]
              congr 1
              rw [hu, ← mul_assoc, ← mul_assoc, ← mul_assoc, he, h.comm]
    · push Not at hex
      refine ⟨0, 0, by simp, by simp, fun x => ?_, fun x => ?_, .inr ⟨rfl, rfl⟩⟩
      · rw [h.nondegenerate _ (hex x), smul_zero]
      · rw [smul_zero]
        refine h.nondegenerate _ fun y => ?_
        calc t (e' * x * e * y) = t (e * y * e' * x) := by
              rw [mul_assoc (e' * x), h.comm, ← mul_assoc]
          _ = 0 := hex y x
  have htv : t v = 0 := by
    rw [hv, h.comm, ← mul_assoc, hee', zero_mul, map_zero]
  have htu : t u = 0 := by
    rw [hu, h.comm, ← mul_assoc, he'e, zero_mul, map_zero]
  have hrow : ∀ x, e * x = t (e * x) • e + t (x * v) • u := fun x => by
    rw [← hright, ← h.corner_eq_smul he hte, ← mul_add, hsum, mul_one]
  have hrow' : ∀ x, e' * x = t (x * u) • v + t (e' * x) • e' := fun x => by
    rw [← hleft, ← h.corner_eq_smul he'2 hte', ← mul_add, hsum, mul_one]
  have hve : v * e = v := by rw [hv, mul_assoc, he]
  have hue : u * e' = u := by rw [hu, mul_assoc, he'2]
  have hu' : ∀ x y, t (x * v) * t (v * u * y) = t (x * v) * t (e' * y) ∧
      t (x * u) * t (u * v * y) = t (x * u) * t (e * y) := fun x y => by
    rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · simp [h1, h2]
  have hadd : ∀ x, t (e * x) + t (e' * x) = t x := fun x => by
    rw [← map_add, ← add_mul, hsum, one_mul]
  have m11 : ∀ x y, t (e * (x * y)) = t (e * x) * t (e * y) + t (x * v) * t (y * u) := by
    intro x y
    rw [← mul_assoc, hrow x, add_mul, map_add, smul_mul_assoc, smul_mul_assoc, map_smul,
      map_smul, h.comm u y]
    simp only [smul_eq_mul, ← hrow x]
  refine ⟨{ toFun := fun x => !![t (e * x), t (x * v); t (x * u), t (e' * x)]
            map_one' := by simp [hte, hte', htu, htv, Matrix.one_fin_two]
            map_mul' := fun x y => ?_ }, fun x => ?_, fun x hx => ?_⟩
  · have m12 : t (x * y * v) = t (e * x) * t (y * v) + t (x * v) * t (e' * y) := by
      have h1 : t (x * y * v) = t (e * x * (y * v)) := by
        rw [← mul_assoc, mul_assoc e, mul_assoc e, h.comm e, mul_assoc _ v e, hve]
      have h3 : t (e * (y * v)) = t (y * v) := by rw [h.comm, mul_assoc, hve]
      have h4 : t (u * (y * v)) = t (v * u * y) := by rw [← mul_assoc, h.comm, ← mul_assoc]
      rw [h1, hrow x, add_mul, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, ← hrow x, h3, h4, (hu' x y).1]
    have m21 : t (x * y * u) = t (x * u) * t (e * y) + t (e' * x) * t (y * u) := by
      have h1 : t (x * y * u) = t (e' * x * (y * u)) := by
        rw [← mul_assoc, mul_assoc e', mul_assoc e', h.comm e', mul_assoc _ u e', hue]
      have h3 : t (e' * (y * u)) = t (y * u) := by rw [h.comm, mul_assoc, hue]
      have h4 : t (v * (y * u)) = t (u * v * y) := by rw [← mul_assoc, h.comm, ← mul_assoc]
      rw [h1, hrow' x, add_mul, map_add, smul_mul_assoc, smul_mul_assoc, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul, ← hrow' x, h3, h4, (hu' x y).2]
    have m22 : t (e' * (x * y)) = t (x * u) * t (y * v) + t (e' * x) * t (e' * y) := by
      rw [← mul_assoc, hrow' x, add_mul, map_add, smul_mul_assoc, smul_mul_assoc, map_smul,
        map_smul, h.comm v y]
      simp only [smul_eq_mul, ← hrow' x]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [m11, m12, m21, m22, Matrix.mul_apply]
  · simp [Matrix.trace_fin_two, hadd]
  · have h0 := m11 x x
    rw [hx, mul_sub, mul_one, mul_smul_comm, map_sub, map_smul, smul_eq_mul, hte] at h0
    simp [Matrix.det_fin_two]
    linear_combination h0 + t (e * x) * hadd x

/-- When all quadratic polynomials have double roots the trace form is half of the product. -/
theorem trace_mul_of_forall_sq (h : IsDegreeTwoTrace t)
    (hsq : ∀ x c, x * x = t x • x - c • (1 : A) → t x ^ 2 = 4 * c) (x y : A) :
    4 * t (x * y) = 2 * (t x * t y) := by
  obtain ⟨a, ha⟩ := h.quadratic x
  obtain ⟨b, hb⟩ := h.quadratic y
  obtain ⟨c, hc⟩ := h.quadratic (x + y)
  have e1 := hsq x a ha
  have e2 := hsq y b hb
  have e3 := hsq _ c hc
  rw [add_mul, mul_add, mul_add, ha, hb, map_add] at hc
  have htr := congrArg t hc
  simp only [map_add, map_sub, map_smul, smul_eq_mul, h.map_one, h.comm y x] at htr
  rw [map_add] at e3
  linear_combination (2 : k) * htr + e3 - e1 - e2

/-- An algebra with a trace of degree two has a representation by two by two matrices with that
trace. -/
theorem exists_monoidHom [IsAlgClosed k] (h : IsDegreeTwoTrace t) :
    ∃ ρ : A →* Matrix (Fin 2) (Fin 2) k, (∀ x, (ρ x).trace = t x) ∧
      ∀ x, x * x = t x • x - 1 → (ρ x).det = 1 := by
  by_cases hsq : ∀ x c, x * x = t x • x - c • (1 : A) → t x ^ 2 = 4 * c
  · by_cases h2 : (2 : k) = 0
    · have ht : ∀ x, t x = 0 := fun x => by
        obtain ⟨c, hc⟩ := h.quadratic x
        have := hsq x c hc
        rw [show (4 : k) = 0 by linear_combination (2 : k) * h2, zero_mul] at this
        exact eq_zero_of_pow_eq_zero this
      refine ⟨1, fun x => ?_, fun x _ => Matrix.det_one⟩
      rw [ht, MonoidHom.one_apply, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat, h2]
    · refine ⟨(Matrix.scalar (Fin 2)).toMonoidHom.comp
        { toFun := fun x => t x / 2
          map_one' := by rw [h.map_one, div_self h2]
          map_mul' := fun x y => ?_ }, fun x => ?_, fun x hx => ?_⟩
      · field_simp
        refine mul_left_cancel₀ h2 ?_
        linear_combination h.trace_mul_of_forall_sq hsq x y
      · simp
        field_simp
      · have h4 := hsq x 1 (by rw [one_smul]; exact hx)
        simp
        field_simp
        linear_combination h4
  · push Not at hsq
    obtain ⟨x, c, hx, hne⟩ := hsq
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (k := k)
      (Polynomial.X ^ 2 - Polynomial.C (t x) * Polynomial.X + Polynomial.C c)
      (by
        rw [show Polynomial.X ^ 2 - Polynomial.C (t x) * Polynomial.X + Polynomial.C c =
          Polynomial.C (1 : k) * Polynomial.X ^ 2 + Polynomial.C (-t x) * Polynomial.X +
            Polynomial.C c by simp [sub_eq_add_neg]]
        rw [Polynomial.degree_quadratic one_ne_zero]
        decide)
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hr
    have hd : 2 * r - t x ≠ 0 := fun h0 => hne (by
      linear_combination (-4 : k) * hr + (2 * r - t x) * h0)
    refine h.exists_monoidHom_of_idempotent
      (e := (2 * r - t x)⁻¹ • (x - (t x - r) • (1 : A))) ?_ ?_
    · have key : (x - (t x - r) • (1 : A)) * (x - (t x - r) • (1 : A)) =
          (2 * r - t x) • (x - (t x - r) • (1 : A)) := by
        have hc : c = r * (t x - r) := by linear_combination hr
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hx, hc]
        module
      rw [smul_mul_assoc, mul_smul_comm, key, smul_smul, smul_smul]
      congr 1
      field_simp
    · rw [map_smul, map_sub, map_smul, h.map_one, smul_eq_mul, smul_eq_mul]
      field_simp
      ring

end IsDegreeTwoTrace

section Group

variable {G : Type*} [Group G] {f : G → k}

/-- A trace function is unchanged by inversion. -/
theorem traceFunction_inv (h1 : f 1 = 2) (hmul : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹))
    (g : G) : f g⁻¹ = f g := by
  have h := hmul 1 g
  rw [h1, one_mul, one_mul] at h
  linear_combination -h

/-- A trace function is a class function. -/
theorem traceFunction_comm (h1 : f 1 = 2) (hmul : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹))
    (g h : G) : f (g * h) = f (h * g) := by
  have a := hmul g h
  have b := hmul h g
  rw [← traceFunction_inv h1 hmul (h * g⁻¹), _root_.mul_inv_rev, inv_inv] at b
  linear_combination b - a

/-- The linear extension of a function on a group to the group algebra. -/
noncomputable def groupAlgebraTrace (f : G → k) : MonoidAlgebra k G →ₗ[k] k :=
  (MonoidAlgebra.basis G k).constr k f

/-- The extension takes the value of the function on a multiple of a group element. -/
theorem groupAlgebraTrace_single (f : G → k) (g : G) (a : k) :
    groupAlgebraTrace f (MonoidAlgebra.single g a) = a * f g := by
  rw [show MonoidAlgebra.single g a = a • MonoidAlgebra.basis G k g by simp, map_smul,
    groupAlgebraTrace, Module.Basis.constr_basis, smul_eq_mul]

/-- The extension of a class function is symmetric. -/
theorem groupAlgebraTrace_comm (hf : ∀ g h, f (g * h) = f (h * g)) (x y : MonoidAlgebra k G) :
    groupAlgebraTrace f (x * y) = groupAlgebraTrace f (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [add_mul, mul_add, map_add, map_add, ha, hb]
  | single g a =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add c d hc hd => rw [add_mul, mul_add, map_add, map_add, hc, hd]
    | single h b =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        groupAlgebraTrace_single, groupAlgebraTrace_single, hf, mul_comm a b]

/-- **Trace functions come from representations.** Over an algebraically closed field of any
characteristic a function with `f 1 = 2` and `f g * f h = f (g * h) + f (g * h⁻¹)` is the trace of
a representation in `SL(2, k)`. -/
theorem exists_specialLinearGroup_trace_eq [IsAlgClosed k] (h1 : f 1 = 2)
    (hmul : ∀ g h, f g * f h = f (g * h) + f (g * h⁻¹)) :
    ∃ ρ : G →* SL(2, k), ∀ g, (ρ g).1.trace = f g := by
  let T : MonoidAlgebra k G →ₗ[k] k := groupAlgebraTrace f
  have hT : ∀ g a, T (MonoidAlgebra.single g a) = a * f g := groupAlgebraTrace_single f
  have hcomm : ∀ x y, T (x * y) = T (y * x) :=
    groupAlgebraTrace_comm (traceFunction_comm h1 hmul)
  let I : Ideal (MonoidAlgebra k G) :=
    { carrier := {x | ∀ y, T (x * y) = 0}
      zero_mem' := fun y => by rw [zero_mul, map_zero]
      add_mem' := fun ha hb y => by rw [add_mul, map_add, ha y, hb y, add_zero]
      smul_mem' := fun c x hx y => by rw [smul_eq_mul, mul_assoc, hcomm, mul_assoc, hx] }
  have : I.IsTwoSided := ⟨fun {a} b ha y => by rw [mul_assoc]; exact ha (b * y)⟩
  have hle : Submodule.restrictScalars k I ≤ LinearMap.ker T := fun x hx => by
    simpa using hx 1
  let t : (MonoidAlgebra k G ⧸ I) →ₗ[k] k :=
    (Submodule.liftQ (Submodule.restrictScalars k I) T hle).comp
      (Submodule.Quotient.restrictScalarsEquiv k I).symm.toLinearMap
  have ht : ∀ x, t (Ideal.Quotient.mk I x) = T x := fun x => rfl
  let m : G → MonoidAlgebra k G ⧸ I := fun g => Ideal.Quotient.mk I (MonoidAlgebra.single g 1)
  have hm : ∀ g h, m g * m h = m (g * h) := fun g h => by
    rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul]
  have hm1 : m 1 = 1 := map_one (Ideal.Quotient.mk I)
  have hsmul : ∀ g a, Ideal.Quotient.mk I (MonoidAlgebra.single g a) = a • m g := fun g a => by
    rw [← Ideal.Quotient.mkₐ_eq_mk k, show m g = Ideal.Quotient.mkₐ k I _ from rfl, ← map_smul,
      MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hinv : ∀ g, m g + m g⁻¹ = f g • 1 := by
    intro g
    rw [← hm1, ← hsmul, ← map_add, Ideal.Quotient.eq]
    intro y
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => rw [mul_add, map_add, ha, hb, add_zero]
    | single h a =>
      simp only [sub_mul, add_mul, map_sub, map_add, MonoidAlgebra.single_mul_single, one_mul, hT]
      have := hmul h g
      rw [traceFunction_comm h1 hmul h g, traceFunction_comm h1 hmul h g⁻¹] at this
      linear_combination -a * this
  have hpair : ∀ a b, ∃ c : k, Ideal.Quotient.mk I a * Ideal.Quotient.mk I b +
      Ideal.Quotient.mk I b * Ideal.Quotient.mk I a =
        T a • Ideal.Quotient.mk I b + T b • Ideal.Quotient.mk I a - c • 1 := by
    intro a b
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add a a' ha ha' =>
      obtain ⟨c₁, hc₁⟩ := ha
      obtain ⟨c₂, hc₂⟩ := ha'
      refine ⟨c₁ + c₂, ?_⟩
      simp only [map_add, add_mul, mul_add]
      linear_combination (norm := module) hc₁ + hc₂
    | single g a =>
      induction b using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add b b' hb hb' =>
        obtain ⟨c₁, hc₁⟩ := hb
        obtain ⟨c₂, hc₂⟩ := hb'
        refine ⟨c₁ + c₂, ?_⟩
        simp only [map_add, add_mul, mul_add]
        linear_combination (norm := module) hc₁ + hc₂
      | single h b =>
        refine ⟨a * b * f (g⁻¹ * h), ?_⟩
        have e1 := congrArg (· * m h) (hinv g)
        have e2 := congrArg (· * m g) (hinv h)
        have e3 := hinv (g⁻¹ * h)
        simp only [add_mul, smul_mul_assoc, one_mul, hm] at e1 e2
        rw [_root_.mul_inv_rev, inv_inv] at e3
        simp only [hsmul, hT, smul_mul_assoc, mul_smul_comm, hm]
        linear_combination (norm := module) (a * b) • e1 + (a * b) • e2 - (a * b) • e3
  have hdeg : IsDegreeTwoTrace t := by
    refine ⟨?_, fun x y => ?_, fun x hx => ?_, fun x => ?_⟩
    · rw [← map_one (Ideal.Quotient.mk I), ht, MonoidAlgebra.one_def, hT, h1, one_mul]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← map_mul, ht, ht, hcomm]
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Ideal.Quotient.eq_zero_iff_mem.2 fun b => ?_
      rw [← ht, map_mul]
      exact hx _
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [ht]
      induction a using MonoidAlgebra.induction_linear with
      | zero => exact ⟨0, by simp⟩
      | add a b ha hb =>
        obtain ⟨c₁, hc₁⟩ := ha
        obtain ⟨c₂, hc₂⟩ := hb
        obtain ⟨c₃, hc₃⟩ := hpair a b
        refine ⟨c₁ + c₂ + c₃, ?_⟩
        simp only [map_add, add_mul, mul_add] at *
        linear_combination (norm := module) hc₁ + hc₂ + hc₃
      | single g a =>
        refine ⟨a * a, ?_⟩
        have hg : m g⁻¹ = f g • 1 - m g := eq_sub_of_add_eq' (hinv g)
        have h0 : m g * m g⁻¹ = 1 := by rw [hm, mul_inv_cancel, hm1]
        rw [hg, mul_sub, mul_smul_comm, mul_one] at h0
        rw [hsmul, hT, smul_mul_assoc, mul_smul_comm, eq_sub_iff_add_eq]
        linear_combination (norm := module) (-(a * a)) • h0
  obtain ⟨ρ, hρ, hρ'⟩ := hdeg.exists_monoidHom
  let φ : G →* Matrix (Fin 2) (Fin 2) k :=
    ρ.comp ((Ideal.Quotient.mk I).toMonoidHom.comp (MonoidAlgebra.of k G))
  have htr : ∀ g, (φ g).trace = f g := fun g => by simp [φ, hρ, ht, hT]
  have hdet : ∀ g, (φ g).det = 1 := fun g => by
    refine hρ' (m g) ?_
    have h0 : m g * m g⁻¹ = 1 := by rw [hm, mul_inv_cancel, hm1]
    rw [eq_sub_of_add_eq' (hinv g), mul_sub, mul_smul_comm, mul_one] at h0
    rw [show t (m g) = f g by rw [ht, hT, one_mul], ← h0]
    abel
  refine ⟨{ toFun := fun g => ⟨φ g, hdet g⟩
            map_one' := Subtype.ext (map_one φ)
            map_mul' := fun g h => Subtype.ext (map_mul φ g h) }, htr⟩

end Group

end Canon.CharacterVariety
