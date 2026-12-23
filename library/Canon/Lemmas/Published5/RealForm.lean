/-
Complex conjugations of the functions on supermanifolds over the complex numbers.
-/
import Canon.Lemmas.Published5.Complexification

/-!
# Real forms of supermanifolds over the complex numbers

The functions on the complexification of a real supermanifold have a complex conjugation, and so
have those on every supermanifold isomorphic to it.

## Main definitions

* `Published5.RealForm.Conjugation M`: the complex conjugations of the functions on `M`.
* `Published5.RealForm.Conjugation.ofReal R`: the conjugation on the complexification of `R`.
* `Published5.RealForm.Conjugation.transport`: the conjugation along an isomorphism.
-/

open TopologicalSpace TensorProduct
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

universe u

namespace Published5.RealForm

open Complexification

section Algebra

variable {A B : Type*} [Ring A] [Algebra ℝ A] [Ring B] [Algebra ℝ B]

variable (A) in
/-- The complex conjugation of the complexification of a real algebra. -/
def conjugation : ℂ ⊗[ℝ] A →ₐ[ℝ] ℂ ⊗[ℝ] A :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)

theorem conjugation_conjugation (z : ℂ ⊗[ℝ] A) : conjugation A (conjugation A z) = z := by
  induction z with
  | zero => simp
  | tmul c a => simp [conjugation]
  | add z w hz hw => rw [map_add, map_add, hz, hw]

theorem conjugation_map (f : A →ₐ[ℝ] B) (z : ℂ ⊗[ℝ] A) :
    conjugation B (Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f z) =
      Algebra.TensorProduct.map (AlgHom.id ℝ ℂ) f (conjugation A z) := by
  induction z with
  | zero => simp
  | tmul c a => simp [conjugation]
  | add z w hz hw => simp only [map_add, hz, hw]

end Algebra

/-- A complex conjugation of the functions on a supermanifold over `ℂ`. -/
structure Conjugation (M : Supermanifold.{u} ℂ) where
  /-- The conjugation. -/
  map : ∀ U : Opens M.space, M.functions U →ₐ[ℝ] M.functions U
  map_constants : ∀ c, map ⊤ (M.constants c) = M.constants (conj c)
  map_restrict : ∀ {U V : Opens M.space} (h : U ≤ V) a,
    map U (M.restrict h a) = M.restrict h (map V a)
  map_parity : ∀ U a, map U ((M.functions U).parity a) = (M.functions U).parity (map U a)
  map_map : ∀ U a, map U (map U a) = a

/-- The conjugation of the functions on the complexification of a real supermanifold. -/
def Conjugation.ofReal (R : Supermanifold.{u}) : Conjugation (complexification R) where
  map U := conjugation (R.functions U)
  map_constants c := by
    change conjugation (R.functions ⊤) (c ⊗ₜ 1) = conj c ⊗ₜ 1
    simp [conjugation]
  map_restrict h a := conjugation_map (R.restrict h).toAlgHom a
  map_parity U a := conjugation_map (R.functions U).parity.toAlgHom a
  map_map U a := conjugation_conjugation a

section Transport

variable {M N : Supermanifold.{u} ℂ} {f : Supermanifold.Hom M N} {g : Supermanifold.Hom N M}

theorem comap_comap (hgf : g.comp f = .id M) (U : Opens M.space) :
    Opens.comap f.toContinuousMap (Opens.comap g.toContinuousMap U) = U :=
  (congrArg (fun F : Supermanifold.Hom M M => Opens.comap F.toContinuousMap U) hgf :)

/-- Pulling back along mutually inverse morphisms does not change a function. -/
theorem restrict_pullback_pullback (hgf : g.comp f = .id M) {U V : Opens M.space}
    (h : V ≤ Opens.comap f.toContinuousMap (Opens.comap g.toContinuousMap U)) (hV : V ≤ U)
    (a : M.functions U) : M.restrict h (f.pullback _ (g.pullback U a)) = M.restrict hV a := by
  have key : ∀ (F : Supermanifold.Hom M M) (_ : F = .id M)
      (h : V ≤ Opens.comap F.toContinuousMap U), M.restrict h (F.pullback U a) =
        M.restrict hV a := by
    rintro _ rfl h
    rfl
  exact key _ hgf h

/-- The conjugation of functions along an isomorphism. -/
def Conjugation.transport (σ : Conjugation N) (hgf : g.comp f = .id M) (hfg : f.comp g = .id N) :
    Conjugation M where
  map U := (M.restrict (comap_comap hgf U).ge).toAlgHom.comp
    ((f.pullback (Opens.comap g.toContinuousMap U)).toAlgHom.comp
      ((σ.map (Opens.comap g.toContinuousMap U)).comp (g.pullback U).toAlgHom))
  map_constants c := by
    simp only [AlgHom.comp_apply]
    rw [g.pullback_constants, σ.map_restrict, σ.map_constants, f.pullback_restrict,
      f.pullback_constants, M.restrict_restrict, M.restrict_restrict, M.restrict_refl]
  map_restrict h a := by
    simp only [AlgHom.comp_apply]
    rw [g.pullback_restrict, σ.map_restrict, f.pullback_restrict, M.restrict_restrict,
      M.restrict_restrict]
  map_parity U a := by
    simp only [AlgHom.comp_apply]
    rw [(g.pullback U).map_parity, σ.map_parity, (f.pullback _).map_parity,
      (M.restrict _).map_parity]
  map_map U a := by
    simp only [AlgHom.comp_apply]
    rw [g.pullback_restrict, restrict_pullback_pullback hfg _ le_rfl, N.restrict_refl, σ.map_map,
      restrict_pullback_pullback hgf _ le_rfl, M.restrict_refl]

end Transport

end Published5.RealForm
