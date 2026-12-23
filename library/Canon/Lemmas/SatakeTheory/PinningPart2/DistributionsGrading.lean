/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Representation.HighestWeight.TorusAction
import Canon.Lemmas.SatakeTheory.PinningPart2.DistributionsPoints

/-!
# The grading of functionals by a cocharacter

A cocharacter `ν` of a torus `T` of `G` acts on `G` by conjugation, so a map with values in `R` on
the functions of `G` becomes one with values in `R[t, t⁻¹]`; its coefficient of `tᵈ` is its part
of degree `d`. The bracket with the vector `h` of `ν` is `d` there, and for a point whose parts of
negative degree vanish the part of degree zero is a point.

## Main results

* `SatakeTheory.lie_degreePart`: the degree.
* `SatakeTheory.degreePart_mul`: parts of a product.
* `SatakeTheory.degreePart_of_bracket_eq`: homogeneous maps.
* `SatakeTheory.exists_pointConv_degreePart`: the limit point.
-/

noncomputable section

open Coalgebra WithConv HopfAlgebra AddMonoidAlgebra
open scoped TensorProduct

universe u v w

namespace SatakeTheory

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] LieAlgebra.toModule

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T

variable {k : Type u} [Field k] {B : Type v} [CommRing B] [HopfAlgebra k B] {R : Type w}
  [CommRing R] [Algebra k R] {X : Type*} [AddCommGroup X]
  (φ : B →ₐc[k] AddMonoidAlgebra k X) (ν : X →+ ℤ)

/-- The character of weight `ν` of the group algebra, with values in Laurent polynomials. -/
def weightChar (k : Type u) [Field k] (R : Type w) [CommRing R] [Algebra k R] (ν : X →+ ℤ) :
    AddMonoidAlgebra k X →ₐ[k] AddMonoidAlgebra R ℤ :=
  AddMonoidAlgebra.lift k (AddMonoidAlgebra R ℤ) X
    { toFun := fun x => single (ν x.toAdd) 1
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun x y => by simp [map_add] }

theorem weightChar_single (ν : X →+ ℤ) (x : X) (c : k) :
    weightChar k R ν (single x c) = c • single (ν x) 1 := by
  simp [weightChar]

/-- The cocharacter as a point with values in Laurent polynomials. -/
def cocharPoint (R : Type w) [CommRing R] [Algebra k R] (ν : X →+ ℤ) :
    WithConv (B →ₐ[k] AddMonoidAlgebra R ℤ) :=
  toConv ((weightChar k R ν).comp (φ : B →ₐ[k] AddMonoidAlgebra k X))

/-- The additive map to the field of a cocharacter. -/
abbrev cocharMap (k : Type u) [Field k] (ν : X →+ ℤ) : X →+ k :=
  (Int.castAddHom k).comp ν

variable (k B R) in
/-- Constants among the Laurent polynomials. -/
def constConv : WithConv (B →ₗ[k] R) →ₐ[k] WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) :=
  convMapAlgHom (IsScalarTower.toAlgHom k R (AddMonoidAlgebra R ℤ))

theorem constConv_baseConv (ψ : WithConv (B →ₗ[k] k)) :
    constConv k B R (baseConv k B R ψ) = baseConv k B (AddMonoidAlgebra R ℤ) ψ :=
  ofConv_injective (LinearMap.ext fun a =>
    (IsScalarTower.algebraMap_apply k R (AddMonoidAlgebra R ℤ) (ψ a)).symm)

/-- Maps on the group algebra multiply on characters. -/
theorem convMul_comp_char {L : Type*} [CommRing L] [Algebra k L]
    {f g f' : AddMonoidAlgebra k X →ₗ[k] L}
    (h : ∀ x, f (single x 1) * g (single x 1) = f' (single x 1)) :
    toConv (f ∘ₗ φ.toCoalgHom.toLinearMap) * toConv (g ∘ₗ φ.toCoalgHom.toLinearMap) =
      toConv (f' ∘ₗ φ.toCoalgHom.toLinearMap) := by
  rw [show f' = (toConv f * toConv g).ofConv from ?_, LinearMap.convMul_comp_coalgHom_distrib]
  refine LinearMap.ext fun p => ?_
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | single x c =>
    have hc : (single x c : AddMonoidAlgebra k X) = c • single x 1 := by simp
    rw [hc, map_smul, map_smul, ← h x]
    refine congrArg (c • ·) ?_
    rw [LinearMap.convMul_apply, AddMonoidAlgebra.comul_single]
    simp

/-- Opposite cocharacters are inverse. -/
theorem cocharPoint_mul_neg :
    pointConv (cocharPoint φ R ν) * pointConv (cocharPoint φ R (-ν)) =
      (1 : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ)) := by
  refine (convMul_comp_char φ (f := (weightChar k R ν).toLinearMap)
    (g := (weightChar k R (-ν)).toLinearMap)
    (f' := Algebra.linearMap k _ ∘ₗ Coalgebra.counit) fun x => ?_).trans
    (ofConv_injective (LinearMap.ext fun a => ?_))
  · simp [weightChar_single]
  · show algebraMap k _ (Coalgebra.counit (φ.toCoalgHom a)) = _
    rw [LinearMap.convOne_apply, CoalgHomClass.counit_comp_apply]

/-- The map `tⁿ ↦ n tⁿ`. -/
def eulerMap : AddMonoidAlgebra R ℤ →ₗ[k] AddMonoidAlgebra R ℤ :=
  (coeffLinearEquiv k).symm.toLinearMap ∘ₗ
    Finsupp.lsum k (fun n : ℤ => (n : k) • Finsupp.lsingle n) ∘ₗ
      (coeffLinearEquiv k).toLinearMap

theorem eulerMap_single (n : ℤ) (r : R) :
    eulerMap (k := k) (single n r) = single n ((n : k) • r) := by
  simp [eulerMap, coeffLinearEquiv]

theorem eulerMap_mul (p q : AddMonoidAlgebra R ℤ) :
    eulerMap (k := k) (p * q) = eulerMap (k := k) p * q + p * eulerMap (k := k) q := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p p' hp hp' => simp only [add_mul, map_add, hp, hp']; abel
  | single n r =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add q q' hq hq' => simp only [mul_add, map_add, hq, hq']; abel
    | single m s =>
      simp only [single_mul_single, eulerMap_single, ← single_add]
      simp [add_smul]

variable (k B R) in
/-- The map `tⁿ ↦ n tⁿ` on maps with values in Laurent polynomials. -/
def eulerConv :
    WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) →ₗ[k] WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) where
  toFun F := toConv (eulerMap (k := k) ∘ₗ F.ofConv)
  map_add' _ _ := ofConv_injective (LinearMap.comp_add _ _ _)
  map_smul' _ _ := ofConv_injective (LinearMap.comp_smul _ _ _)

theorem eulerConv_mul (F G : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ)) :
    eulerConv k B R (F * G) = eulerConv k B R F * G + F * eulerConv k B R G := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show eulerMap (k := k) ((F * G) a) = _
  rw [ofConv_add, LinearMap.add_apply, (ℛ k a).convMul_apply, (ℛ k a).convMul_apply,
    (ℛ k a).convMul_apply, map_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => eulerMap_mul _ _

theorem eulerConv_constConv (F : WithConv (B →ₗ[k] R)) :
    eulerConv k B R (constConv k B R F) = 0 :=
  ofConv_injective (LinearMap.ext fun a => by
    show eulerMap (k := k) (single 0 (F a)) = 0
    simp [eulerMap_single])

/-- The functional of the vector of a cocharacter. -/
abbrev cocharConv : WithConv (B →ₗ[k] k) :=
  PointDerivation.toConvLieHom k B (torusLie φ (cocharMap k ν))

theorem eulerConv_cocharPoint :
    eulerConv k B R (pointConv (cocharPoint φ R ν)) =
        baseConv k B _ (cocharConv φ ν) * pointConv (cocharPoint φ R ν) ∧
      eulerConv k B R (pointConv (cocharPoint φ R ν)) =
        pointConv (cocharPoint φ R ν) * baseConv k B _ (cocharConv φ ν) := by
  have h₁ := convMul_comp_char φ
    (f := Algebra.linearMap k (AddMonoidAlgebra R ℤ) ∘ₗ characterForm (cocharMap k ν))
    (g := (weightChar k R ν).toLinearMap) (f' := eulerMap ∘ₗ (weightChar k R ν).toLinearMap)
    fun x => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, weightChar_single, one_smul,
        characterForm_single, one_mul, eulerMap_single, Algebra.linearMap_apply]
      rw [← Algebra.smul_def, AddMonoidAlgebra.smul_single]
      rfl
  have h₂ := convMul_comp_char φ
    (g := Algebra.linearMap k (AddMonoidAlgebra R ℤ) ∘ₗ characterForm (cocharMap k ν))
    (f := (weightChar k R ν).toLinearMap) (f' := eulerMap ∘ₗ (weightChar k R ν).toLinearMap)
    fun x => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, weightChar_single, one_smul,
        characterForm_single, one_mul, eulerMap_single, Algebra.linearMap_apply]
      rw [mul_comm, ← Algebra.smul_def, AddMonoidAlgebra.smul_single]
      rfl
  exact ⟨h₁.symm, h₂.symm⟩

theorem cocharConv_neg : cocharConv φ (-ν) = -cocharConv φ ν := by
  rw [cocharConv, cocharConv, show cocharMap k (-ν) = -cocharMap k ν from
      AddMonoidHom.ext fun x => by simp,
    ← map_neg]
  refine congrArg _ (PointDerivation.ext fun a => ?_)
  rw [toForm_torusLie, map_neg, LinearMap.neg_apply, toForm_torusLie]
  induction φ a using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, neg_add]
  | single x c => simp [characterForm_single]

/-- Conjugation by the cocharacter. -/
def degreeTwist (F : WithConv (B →ₗ[k] R)) : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) :=
  pointConv (cocharPoint φ R ν) * constConv k B R F * pointConv (cocharPoint φ R (-ν))

theorem degreeTwist_mul (F G : WithConv (B →ₗ[k] R)) :
    degreeTwist φ ν (F * G) = degreeTwist φ ν F * degreeTwist φ ν G := by
  have h : pointConv (cocharPoint φ R (-ν)) * pointConv (cocharPoint φ R ν) =
      (1 : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ)) := by
    simpa using cocharPoint_mul_neg (R := R) φ (-ν)
  simp only [degreeTwist, map_mul, mul_assoc]
  rw [← mul_assoc (pointConv (cocharPoint φ R (-ν))) (pointConv (cocharPoint φ R ν)), h, one_mul]

/-- The derivative of a conjugate is the bracket with the vector of the cocharacter. -/
theorem eulerConv_degreeTwist (F : WithConv (B →ₗ[k] R)) :
    eulerConv k B R (degreeTwist φ ν F) = baseConv k B _ (cocharConv φ ν) * degreeTwist φ ν F -
      degreeTwist φ ν F * baseConv k B _ (cocharConv φ ν) := by
  rw [degreeTwist, eulerConv_mul, eulerConv_mul, eulerConv_constConv,
    (eulerConv_cocharPoint φ ν).1, (eulerConv_cocharPoint φ (-ν)).2, cocharConv_neg, map_neg]
  simp [mul_assoc, sub_eq_add_neg]

/-- The coefficient of `tᵈ`. -/
def coeffAt (d : ℤ) : AddMonoidAlgebra R ℤ →ₗ[k] R :=
  Finsupp.lapply d ∘ₗ (coeffLinearEquiv k).toLinearMap

theorem coeffAt_apply (d : ℤ) (p : AddMonoidAlgebra R ℤ) : coeffAt (k := k) d p = p.coeff d :=
  rfl

/-- The part of degree `d`. -/
def degreePart (d : ℤ) (F : WithConv (B →ₗ[k] R)) : WithConv (B →ₗ[k] R) :=
  toConv (coeffAt d ∘ₗ (degreeTwist φ ν F).ofConv)

theorem degreePart_apply (d : ℤ) (F : WithConv (B →ₗ[k] R)) (a : B) :
    degreePart φ ν d F a = (degreeTwist φ ν F a).coeff d :=
  rfl

theorem degreePart_sub (d : ℤ) (F G : WithConv (B →ₗ[k] R)) :
    degreePart φ ν d (F - G) = degreePart φ ν d F - degreePart φ ν d G := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show coeffAt d (degreeTwist φ ν (F - G) a) = _
  simp [degreeTwist, mul_sub, sub_mul, coeffAt_apply, degreePart_apply]

/-- A functional in one degree times a map, coefficient by coefficient. -/
theorem coeffAt_mul_of_single {j : ℤ} {ψ : WithConv (B →ₗ[k] k)}
    {Ψ : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ)}
    (hΨ : ∀ a, Ψ a = single j (algebraMap k R (ψ a))) (d : ℤ)
    (G : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ)) :
    toConv (coeffAt d ∘ₗ (Ψ * G).ofConv) =
        baseConv k B R ψ * toConv (coeffAt (d - j) ∘ₗ G.ofConv) ∧
      toConv (coeffAt d ∘ₗ (G * Ψ).ofConv) =
        toConv (coeffAt (d - j) ∘ₗ G.ofConv) * baseConv k B R ψ := by
  refine ⟨ofConv_injective (LinearMap.ext fun a => ?_),
    ofConv_injective (LinearMap.ext fun a => ?_)⟩
  · show coeffAt d ((Ψ * G) a) = _
    rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coeffAt_apply, hΨ, AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_neg_add]
  · show coeffAt d ((G * Ψ) a) = _
    rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [coeffAt_apply, hΨ, AddMonoidAlgebra.coeff_mul_single_apply, sub_eq_add_neg]

theorem baseConv_eq_single (ψ : WithConv (B →ₗ[k] k)) (a : B) :
    baseConv k B (AddMonoidAlgebra R ℤ) ψ a = single 0 (algebraMap k R (ψ a)) :=
  rfl

/-- **The bracket with the vector of the cocharacter is the degree on each part.** -/
theorem lie_degreePart (d : ℤ) (F : WithConv (B →ₗ[k] R)) :
    baseConv k B R (cocharConv φ ν) * degreePart φ ν d F -
        degreePart φ ν d F * baseConv k B R (cocharConv φ ν) =
      (d : k) • degreePart φ ν d F := by
  obtain ⟨hl, hr⟩ := coeffAt_mul_of_single (R := R) (baseConv_eq_single (cocharConv φ ν)) d
    (degreeTwist φ ν F)
  rw [sub_zero] at hl hr
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  have h := congrArg (fun G : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) => coeffAt (k := k) d (G a))
    (eulerConv_degreeTwist φ ν F)
  have heuler : ∀ p : AddMonoidAlgebra R ℤ,
      coeffAt (k := k) d (eulerMap (k := k) p) = (d : k) • coeffAt (k := k) d p := fun p => by
    induction p using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, smul_add]
    | single n r =>
      rw [eulerMap_single, coeffAt_apply, coeffAt_apply]
      by_cases hn : n = d <;> simp [hn]
  have hl' : (baseConv k B R (cocharConv φ ν) * degreePart φ ν d F) a = _ :=
    (LinearMap.congr_fun (congrArg ofConv hl) a).symm
  have hr' : (degreePart φ ν d F * baseConv k B R (cocharConv φ ν)) a = _ :=
    (LinearMap.congr_fun (congrArg ofConv hr) a).symm
  rw [ofConv_smul, LinearMap.smul_apply, ofConv_sub, LinearMap.sub_apply, hl', hr']
  simp only [ofConv_sub, LinearMap.sub_apply, map_sub] at h
  exact h.symm.trans (heuler _)

/-- The value at `t = 1`. -/
def evalOne : AddMonoidAlgebra R ℤ →ₐ[k] R :=
  (AddMonoidAlgebra.lift R R ℤ 1).restrictScalars k

theorem evalOne_degreeTwist (F : WithConv (B →ₗ[k] R)) :
    convMapAlgHom (evalOne (k := k)) (degreeTwist φ ν F) = F := by
  have hc : ∀ μ : X →+ ℤ, convMapAlgHom (evalOne (k := k)) (pointConv (cocharPoint φ R μ)) = 1 :=
    fun μ => ofConv_injective (LinearMap.ext fun a => by
      show evalOne (k := k) (weightChar k R μ (φ.toCoalgHom a)) = _
      rw [LinearMap.convOne_apply, ← CoalgHomClass.counit_comp_apply φ.toCoalgHom a]
      induction φ.toCoalgHom a using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
      | single x c => simp [weightChar_single, evalOne, Algebra.algebraMap_eq_smul_one])
  rw [degreeTwist, map_mul, map_mul, hc, hc, one_mul, mul_one]
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  show evalOne (k := k) (single 0 (F a)) = F a
  simp [evalOne]

/-- The conjugate of a homogeneous map. -/
theorem degreeTwist_of_bracket_eq [CharZero k] {j : ℤ} {F : WithConv (B →ₗ[k] R)}
    (h : baseConv k B R (cocharConv φ ν) * F - F * baseConv k B R (cocharConv φ ν) =
      (j : k) • F) (a : B) : degreeTwist φ ν F a = single j (F a) := by
  have hD : eulerConv k B R (degreeTwist φ ν F) = (j : k) • degreeTwist φ ν F := by
    have hh : degreeTwist φ ν (baseConv k B R (cocharConv φ ν)) =
        baseConv k B (AddMonoidAlgebra R ℤ) (cocharConv φ ν) := by
      rw [degreeTwist, constConv_baseConv, ← (eulerConv_cocharPoint φ ν).2,
        (eulerConv_cocharPoint φ ν).1, mul_assoc, cocharPoint_mul_neg, mul_one]
    rw [eulerConv_degreeTwist, ← hh, ← degreeTwist_mul, ← degreeTwist_mul]
    show _ = (j : k) • (pointConv (cocharPoint φ R ν) * constConv k B R F * _)
    simp only [degreeTwist]
    rw [← sub_mul, ← mul_sub, ← map_sub, h, map_smul, mul_smul_comm, smul_mul_assoc]
  set p := degreeTwist φ ν F a with hp
  have hsupp : ∀ n, n ≠ j → p.coeff n = 0 := fun n hn => by
    have h' := congrArg (fun G : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) => (G a).coeff n) hD
    have heuler : ∀ q : AddMonoidAlgebra R ℤ,
        (eulerMap (k := k) q).coeff n = (n : k) • q.coeff n := fun q => by
      induction q using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add q q' hq hq' => simp [map_add, hq, hq', smul_add]
      | single m r => by_cases hm : m = n <;> simp [eulerMap_single, hm]
    rw [show (eulerConv k B R (degreeTwist φ ν F)) a = eulerMap (k := k) p from rfl] at h'
    simp only [heuler, ofConv_smul, LinearMap.smul_apply, coeff_smul, Finsupp.smul_apply] at h'
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h'
    exact h'.resolve_left (sub_ne_zero.2 fun e => hn (Int.cast_injective e))
  have hpj : p = single j (p.coeff j) := by
    refine AddMonoidAlgebra.ext (Finsupp.ext fun n => ?_)
    by_cases hn : n = j
    · subst hn; simp
    · simp [hsupp n hn, Ne.symm hn]
  have hev : evalOne (k := k) p = F a :=
    LinearMap.congr_fun (congrArg ofConv (evalOne_degreeTwist φ ν F)) a
  rw [hpj] at hev ⊢
  rw [← hev]
  simp [evalOne]

/-- A homogeneous map is its part in its degree. -/
theorem degreePart_of_bracket_eq [CharZero k] {j : ℤ} {F : WithConv (B →ₗ[k] R)}
    (h : baseConv k B R (cocharConv φ ν) * F - F * baseConv k B R (cocharConv φ ν) =
      (j : k) • F) (d : ℤ) : degreePart φ ν d F = if d = j then F else 0 := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  rw [degreePart_apply, degreeTwist_of_bracket_eq φ ν h]
  by_cases hd : d = j
  · simp [hd]
  · simp [hd]

/-- Parts of a product with a homogeneous functional. -/
theorem degreePart_baseConv_mul [CharZero k] {j : ℤ} {ψ : WithConv (B →ₗ[k] k)}
    (h : cocharConv φ ν * ψ - ψ * cocharConv φ ν = (j : k) • ψ) (d : ℤ)
    (F : WithConv (B →ₗ[k] R)) :
    degreePart φ ν d (baseConv k B R ψ * F) = baseConv k B R ψ * degreePart φ ν (d - j) F ∧
      degreePart φ ν d (F * baseConv k B R ψ) = degreePart φ ν (d - j) F * baseConv k B R ψ := by
  have hψ := degreeTwist_of_bracket_eq φ ν (F := baseConv k B R ψ) (j := j)
    (by rw [← map_mul, ← map_mul, ← map_sub, h, map_smul])
  simp only [degreePart, degreeTwist_mul]
  exact coeffAt_mul_of_single hψ d _

/-- Coefficients of a product of Laurent polynomials without negative powers. -/
theorem coeff_mul_eq_sum_range {p q : AddMonoidAlgebra R ℤ} (hp : ∀ i < 0, p.coeff i = 0)
    (hq : ∀ i < 0, q.coeff i = 0) (d : ℕ) :
    (p * q).coeff d =
      ∑ i ∈ Finset.range (d + 1), p.coeff (i : ℤ) * q.coeff ((d - i : ℕ) : ℤ) := by
  classical
  rw [AddMonoidAlgebra.coeff_mul]
  have hinner : ∀ (m : ℤ) (r : R),
      (q.coeff.sum fun m₂ r₂ => if m + m₂ = (d : ℤ) then r * r₂ else 0) =
        r * q.coeff ((d : ℤ) - m) := fun m r => by
    rw [Finsupp.sum, Finset.sum_eq_single ((d : ℤ) - m) (fun x _ hx => if_neg (by omega))
      (fun hx => by rw [Finsupp.notMem_support_iff.1 hx, mul_zero, ite_self]), if_pos (by omega)]
  rw [Finsupp.sum_congr (g2 := fun m r => r * q.coeff ((d : ℤ) - m)) fun m _ => hinner m _,
    Finsupp.sum]
  set g : ℤ → R := fun i => p.coeff i * q.coeff ((d : ℤ) - i) with hg
  show ∑ i ∈ p.coeff.support, g i = _
  let S : Finset ℤ := (Finset.range (d + 1)).image Nat.cast
  rw [Finset.sum_subset (s₂ := p.coeff.support ∪ S) Finset.subset_union_left
      fun i _ hi => by rw [hg]; simp [Finsupp.notMem_support_iff.1 hi],
    ← Finset.sum_subset (s₁ := S) Finset.subset_union_right fun i _ hi => ?_,
    Finset.sum_image (by simp)]
  swap
  · rcases lt_or_ge i 0 with h | h
    · simp [hg, hp i h]
    · refine (congrArg (p.coeff i * ·) (hq _ ?_)).trans (mul_zero _)
      by_contra! h'
      exact hi (Finset.mem_image.2 ⟨i.toNat, Finset.mem_range.2 (by omega), by omega⟩)
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (by have := Finset.mem_range.1 hi; omega)]

/-- Parts of a product of maps without parts of negative degree. -/
theorem degreePart_mul {F G : WithConv (B →ₗ[k] R)}
    (hF : ∀ i < 0, degreePart φ ν i F = 0) (hG : ∀ i < 0, degreePart φ ν i G = 0) (d : ℕ) :
    degreePart φ ν d (F * G) =
      ∑ i ∈ Finset.range (d + 1), degreePart φ ν i F * degreePart φ ν (d - i : ℕ) G := by
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  rw [degreePart_apply, degreeTwist_mul, (ℛ k a).convMul_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, ofConv_sum, LinearMap.sum_apply]
  rw [Finset.sum_congr rfl fun i _ => coeff_mul_eq_sum_range
    (fun n hn => LinearMap.congr_fun (congrArg ofConv (hF n hn)) _)
    (fun n hn => LinearMap.congr_fun (congrArg ofConv (hG n hn)) _) d, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(ℛ k a).convMul_apply]
  rfl

/-- The conjugate of a point is a point. -/
theorem exists_pointConv_degreeTwist (p : WithConv (B →ₐ[k] R)) :
    ∃ q : WithConv (B →ₐ[k] AddMonoidAlgebra R ℤ),
      degreeTwist φ ν (pointConv p) = pointConv q :=
  ⟨cocharPoint φ R ν * toConv ((IsScalarTower.toAlgHom k R (AddMonoidAlgebra R ℤ)).comp p.ofConv) *
      cocharPoint φ R (-ν), by simp only [map_mul]; rfl⟩

/-- **The limit of a point without parts of negative degree is a point.** -/
theorem exists_pointConv_degreePart (p : WithConv (B →ₐ[k] R))
    (hp : ∀ i < 0, degreePart φ ν i (pointConv p) = 0) :
    ∃ p₀ : WithConv (B →ₐ[k] R), degreePart φ ν 0 (pointConv p) = pointConv p₀ := by
  obtain ⟨q, hq⟩ := exists_pointConv_degreeTwist φ ν p
  have hcoeff : ∀ a, ∀ i < 0, (q a).coeff i = 0 := fun a i hi => by
    rw [← pointConv_apply, ← hq]
    exact LinearMap.congr_fun (congrArg ofConv (hp i hi)) a
  refine ⟨toConv (AlgHom.ofLinearMap (coeffAt 0 ∘ₗ q.ofConv.toLinearMap) ?_ fun a b => ?_), ?_⟩
  · simp [coeffAt_apply, AddMonoidAlgebra.one_def]
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, coeffAt_apply]
    simpa using coeff_mul_eq_sum_range (hcoeff a) (hcoeff b) 0
  · refine ofConv_injective (LinearMap.ext fun a => ?_)
    rw [degreePart_apply, hq]
    rfl

/-- Parts of a derivation at the unit are derivations at the unit. -/
theorem IsDerivationAt.degreePart {F : WithConv (B →ₗ[k] R)} (h : IsDerivationAt 1 F) (d : ℤ) :
    IsDerivationAt 1 (degreePart φ ν d F) := by
  have hc : IsDerivationAt 1 (constConv k B R F) := fun a b => by
    show algebraMap R (AddMonoidAlgebra R ℤ) (F (a * b)) = _
    rw [h a b]
    simp [constConv, map_add, map_mul, ← IsScalarTower.algebraMap_apply]
  have ht := hc.convMul_left (cocharPoint φ R ν)
  rw [mul_one] at ht
  have ht' := ht.convMul_inv (cocharPoint_mul_neg φ ν)
  intro a b
  rw [degreePart_apply, degreeTwist, ht' a b, degreePart_apply, degreePart_apply, coeff_add,
    Finsupp.add_apply, LinearMap.convOne_apply, LinearMap.convOne_apply, LinearMap.convOne_apply,
    LinearMap.convOne_apply]
  simp [degreeTwist, IsScalarTower.algebraMap_apply k R (AddMonoidAlgebra R ℤ),
    AddMonoidAlgebra.coeff_single_mul_apply, AddMonoidAlgebra.coeff_mul_single_apply]

/-- Apply a linear form to the coefficients. -/
def coeffForm (η : R →ₗ[k] k) : AddMonoidAlgebra R ℤ →ₗ[k] AddMonoidAlgebra k ℤ :=
  (coeffLinearEquiv k).symm.toLinearMap ∘ₗ Finsupp.mapRange.linearMap η ∘ₗ
    (coeffLinearEquiv k).toLinearMap

/-- Linear forms commute with taking parts. -/
theorem compForm_degreePart (η : R →ₗ[k] k) (d : ℤ) (F : WithConv (B →ₗ[k] R)) :
    compForm η (degreePart φ ν d F) = degreePart φ ν d (compForm η F) := by
  have hchar : ∀ (μ : X →+ ℤ) (x : AddMonoidAlgebra R ℤ) (a : B),
      coeffForm η (x * pointConv (cocharPoint φ R μ) a) =
        coeffForm η x * pointConv (cocharPoint φ k μ) a := fun μ x a => by
    show coeffForm η (x * weightChar k R μ (φ a)) = _ * weightChar k k μ (φ a)
    induction φ a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, mul_add, map_add, mul_add, hp, hq]
    | single y c =>
      rw [weightChar_single, weightChar_single, mul_smul_comm, mul_smul_comm, map_smul]
      refine congrArg (c • ·) ?_
      induction x using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => rw [add_mul, map_add, map_add, add_mul, hp, hq]
      | single m r => simp [coeffForm, coeffLinearEquiv]
  let C : WithConv (B →ₗ[k] AddMonoidAlgebra R ℤ) → WithConv (B →ₗ[k] AddMonoidAlgebra k ℤ) :=
    fun G => toConv (coeffForm η ∘ₗ G.ofConv)
  have hl : ∀ μ G, C (pointConv (cocharPoint φ R μ) * G) =
      pointConv (cocharPoint φ k μ) * C G := fun μ G =>
    ofConv_injective (LinearMap.ext fun a => by
      show coeffForm η ((_ * G) a) = _
      rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_comm, hchar, mul_comm]
      rfl)
  have hr : ∀ μ G, C (G * pointConv (cocharPoint φ R μ)) =
      C G * pointConv (cocharPoint φ k μ) := fun μ G =>
    ofConv_injective (LinearMap.ext fun a => by
      show coeffForm η ((G * _) a) = _
      rw [(ℛ k a).convMul_apply, (ℛ k a).convMul_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => hchar _ _ _)
  have hconst : C (constConv k B R F) = constConv k B k (compForm η F) :=
    ofConv_injective (LinearMap.ext fun a => by
      show coeffForm η (single 0 (F a)) = single 0 (η (F a))
      simp [coeffForm, coeffLinearEquiv])
  have htwist : C (degreeTwist φ ν F) = degreeTwist φ ν (compForm η F) := by
    rw [degreeTwist, hr, hl, hconst]
    rfl
  refine ofConv_injective (LinearMap.ext fun a => ?_)
  rw [degreePart_apply, ← htwist]
  show η ((degreeTwist φ ν F a).coeff d) = (coeffForm η (degreeTwist φ ν F a)).coeff d
  simp [coeffForm, coeffLinearEquiv]

end SatakeTheory
