import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.OperatorTensor

/-!
# Modules over the operators with an exponential generator

A module over the differential operators of a smooth algebra may be generated, freely over the
functions, by one element that derivations multiply by the derivatives of a function `t`. Such a
module is determined by `t`, and products of such modules belong to sums of functions.

## Main definitions and results

* `SatakeTheory.IsExponentialGenerator`: such generators.
* `SatakeTheory.IsExponentialGenerator.nonempty_iso`: they determine the module.
* `SatakeTheory.IsOperatorProduct.isExponentialGenerator`: products.
-/

universe u

noncomputable section

open CategoryTheory DerivedGeometry
open DerivedGeometry.SmoothCrystals (functionsModule)

namespace SatakeTheory

attribute [local instance] functionsModule

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n))

/-- **A generator that transforms like the exponential of a function** `t`: the module is free over
the functions on it, and derivations multiply it by the derivatives of `t`. -/
structure IsExponentialGenerator (t : R) {M : ModuleCat.{u} (differentialOperators k R)} (g : M) :
    Prop where
  existsUnique (x : M) : ∃! r : R, r • g = x
  derivOperator_smul (j : Fin n) : c.derivOperator j • g = c.deriv j t • g

namespace IsExponentialGenerator

variable {c} {t : R} {M N : ModuleCat.{u} (differentialOperators k R)} {g : M} {h : N}

/-- The module is free of rank one over the functions. -/
def equiv (hg : IsExponentialGenerator c t g) : R ≃ₗ[R] M :=
  .ofBijective (LinearMap.toSpanSingleton R M g)
    ((Function.bijective_iff_existsUnique _).2 hg.existsUnique)

theorem equiv_apply (hg : IsExponentialGenerator c t g) (r : R) : hg.equiv r = r • g :=
  rfl

/-- Isomorphisms carry generators to generators. -/
theorem map_iso (hg : IsExponentialGenerator c t g) (e : M ≅ N) :
    IsExponentialGenerator c t (e.hom g) where
  existsUnique := by
    have h (r : R) : r • e.hom g = e.hom (r • g) :=
      (e.hom.hom.map_smul (mulOperator r : differentialOperators k R) g).symm
    exact (Function.bijective_iff_existsUnique _).1 ((funext h : (· • e.hom g) = _) ▸
      (ConcreteCategory.bijective_of_isIso e.hom).comp hg.equiv.bijective)
  derivOperator_smul j := (e.hom.hom.map_smul (c.derivOperator j) g).symm.trans
    ((congrArg e.hom (hg.derivOperator_smul j)).trans
      (e.hom.hom.map_smul (mulOperator (c.deriv j t) : differentialOperators k R) g))

variable (c) in
/-- The function one is the exponential of zero. -/
theorem functions : IsExponentialGenerator c 0
    (M := ModuleCat.of (differentialOperators k R) R) (1 : R) where
  existsUnique x := ⟨x, mul_one x, fun _ h => (mul_one _).symm.trans h⟩
  derivOperator_smul j := (c.deriv j).map_one_eq_zero.trans
    ((congrArg (· * 1) ((c.deriv j).map_zero)).trans (zero_mul 1)).symm

variable [CharZero k]

/-- Derivations act on the multiples of the generator by the Leibniz rule. -/
theorem op_smul_smul (hg : IsExponentialGenerator c t g) (i : Fin n) (r : R) :
    c.differentialFrame.op i • r • g = (r * c.deriv i t + c.deriv i r) • g := by
  have h := congrArg (· • g) (c.differentialFrame.op_coeff i r)
  simp only [add_smul, mul_smul] at h
  refine h.trans ((congrArg (fun x => r • x + c.deriv i r • g) (hg.derivOperator_smul i)).trans ?_)
  rw [add_smul, mul_smul]

/-- **The module is determined by the function.** -/
theorem nonempty_iso (hg : IsExponentialGenerator c t g) (hh : IsExponentialGenerator c t h) :
    Nonempty (M ≅ N) := by
  let e : M ≃ₗ[R] N := hg.equiv.symm.trans hh.equiv
  have he (r : R) : e (r • g) = r • h :=
    congrArg hh.equiv (hg.equiv.symm_apply_apply r)
  have key := c.differentialFrame.map_smul_of_generators e.toLinearMap.toAddMonoidHom
    (fun r x => e.map_smul r x) fun i x => by
      obtain ⟨r, rfl⟩ := hg.equiv.surjective x
      exact (congrArg e (hg.op_smul_smul i r)).trans ((he _).trans ((hh.op_smul_smul i r).symm.trans
        (congrArg (c.differentialFrame.op i • ·) (he r).symm)))
  let f : M ≃ₗ[differentialOperators k R] N := { e.toAddEquiv with map_smul' := key }
  exact ⟨f.toModuleIso⟩

end IsExponentialGenerator

/-- **Products of such generators** belong to the sum of the functions. -/
theorem IsOperatorProduct.isExponentialGenerator {M N T : ModuleCat.{u} (differentialOperators k R)}
    {τ : M →+ N →+ T} (hτ : IsOperatorProduct τ) {c : CoordinateSystem k R (Fin n)} {s t : R}
    {g : M} {h : N} (hg : IsExponentialGenerator c s g) (hh : IsExponentialGenerator c t h) :
    IsExponentialGenerator c (s + t) (τ g h) where
  existsUnique := by
    obtain ⟨e, he⟩ := hτ.exists_equiv
    let f : R ≃ T := ((TensorProduct.lid R R).symm.trans
      (TensorProduct.congr hg.equiv hh.equiv)).toEquiv.trans e.toEquiv
    have hf (r : R) : f r = r • τ g h := by
      refine (congrArg e (TensorProduct.congr_tmul _ _ _ _)).trans ((he _ _).trans ?_)
      rw [hg.equiv_apply, hh.equiv_apply, one_smul, hτ.map_smul_right]
    exact (Function.bijective_iff_existsUnique _).1 ((funext hf : ⇑f = _) ▸ f.bijective)
  derivOperator_smul j := by
    refine (hτ.leibniz (P := c.derivOperator j) (fun a b => (c.deriv j).leibniz a b) g h).trans ?_
    rw [hg.derivOperator_smul, hh.derivOperator_smul, hτ.map_smul_left, hτ.map_smul_right,
      ← add_smul, map_add]

/-- Products with zero. -/
theorem IsOperatorProduct.isZero {M N T : ModuleCat.{u} (differentialOperators k R)}
    {τ : M →+ N →+ T} (hτ : IsOperatorProduct τ) (h : Limits.IsZero M) : Limits.IsZero T := by
  obtain ⟨e, -⟩ := hτ.exists_equiv
  have := ModuleCat.subsingleton_of_isZero h
  have := e.symm.toEquiv.subsingleton
  exact ModuleCat.isZero_of_subsingleton T

end SatakeTheory

end
