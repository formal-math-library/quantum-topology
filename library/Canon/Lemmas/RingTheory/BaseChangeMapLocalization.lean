import Canon.Lemmas.RingTheory.BaseChangeMap
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Base change maps along localizations, and tensor products of base change maps

An elementwise description of base change maps along the inversion of one element, and the
compatibility of base change maps with tensor products.

## Main results

* `RingHom.IsBaseChangeMap.tensorProduct`: the tensor product of two base change maps along `φ`
  is a base change map along `φ`.
* `RingHom.isBaseChangeMap_iff_of_away`: base change maps along `R → R_f` are the semilinear maps
  to an `R_f`-module with lifts up to a power of `f` and kernel killed by powers of `f`.
-/

universe u

open TensorProduct

namespace RingHom

variable {R S : Type u} [CommRing R] [CommRing S] {φ : R →+* S}

namespace IsBaseChangeMap

variable {M N M' N' : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N'] {u : M →+ M'} {v : N →+ N'}

/-- An additive map restricting to a tensor product of two base change maps is a base change map. -/
theorem tensorProduct (hu : φ.IsBaseChangeMap u) (hv : φ.IsBaseChangeMap v)
    {w : M ⊗[R] N →+ M' ⊗[S] N'} (hw : ∀ m n, w (m ⊗ₜ n) = u m ⊗ₜ v n) :
    φ.IsBaseChangeMap w where
  map_smul r x := by
    induction x with
    | zero => simp
    | tmul m n => simp [hw, smul_tmul', hu.map_smul]
    | add x y hx hy => simp [smul_add, hx, hy]
  existsUnique P _ _ g hg := by
    choose e he he' using fun m : M ↦ hv.existsUnique P
      (g.comp ((TensorProduct.mk R M N m).toAddMonoidHom)) fun r n ↦ by
        simp [← hg]
    let E : M →+ (N' →ₗ[S] P) := AddMonoidHom.mk' e fun a b ↦ hv.hom_ext fun n ↦ by
      simp [he]
    obtain ⟨F, hF, -⟩ := hu.existsUnique (N' →ₗ[S] P) E fun r m ↦ hv.hom_ext fun n ↦ by
      simp [E, he, ← hg, smul_tmul']
    refine ⟨TensorProduct.lift F, fun x ↦ ?_, fun G hG ↦ TensorProduct.ext ?_⟩
    · induction x with
      | zero => simp
      | tmul m n => simp [hw, hF, E, he]
      | add x y hx hy => simp [hx, hy]
    · refine hu.hom_ext fun m ↦ hv.hom_ext fun n ↦ ?_
      change G (u m ⊗ₜ v n) = TensorProduct.lift F (u m ⊗ₜ v n)
      rw [TensorProduct.lift.tmul, hF, ← hw, hG]
      exact (he m n).symm

end IsBaseChangeMap

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

/-- Elementwise description of base change maps along the inversion of an element. -/
theorem isBaseChangeMap_iff_of_away (f : R)
    (hloc : letI := φ.toAlgebra; IsLocalization.Away f S) {u : M →+ N}
    (hu : ∀ (r : R) x, u (r • x) = φ r • u x) :
    φ.IsBaseChangeMap u ↔ (∀ y, ∃ (n : ℕ) (x : M), u x = φ f ^ n • y) ∧
      ∀ x, u x = 0 → ∃ n : ℕ, f ^ n • x = 0 := by
  let := φ.toAlgebra
  let : Module R N := Module.compHom N φ
  have : IsScalarTower R S N := .of_algebraMap_smul fun _ _ ↦ rfl
  let ul : M →ₗ[R] N := { u with map_smul' := hu }
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have : IsLocalizedModule (Submonoid.powers f) ul :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S ul).2
        (h.isBaseChange (φ := φ) rfl ul fun _ ↦ rfl)
    refine ⟨fun y ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨⟨x, _, n, rfl⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers f) ul y
      exact ⟨n, x, hx.symm.trans (show φ (f ^ n) • y = φ f ^ n • y by rw [map_pow])⟩
    · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) ul (m := x)).mp hx
      exact ⟨n, hn⟩
  · have : IsLocalizedModule (Submonoid.powers f) ul := by
      refine IsLocalizedModule.Away.mk_of_addCommGroup ?_ (fun y ↦ ?_) h₂
      · exact (IsLocalization.Away.algebraMap_isUnit f).map (Algebra.lsmul R R N : S →ₐ[R] _)
      · obtain ⟨n, x, hx⟩ := h₁ y
        exact ⟨n, x, (show φ (f ^ n) • y = u x by rw [hx, map_pow])⟩
    have hb : IsBaseChange S ul :=
      (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S ul).1 this
    refine ⟨hu, fun P _ _ g hg ↦ ?_⟩
    let : Module R P := Module.compHom P φ
    have : IsScalarTower R S P := .of_algebraMap_smul fun _ _ ↦ rfl
    let gl : M →ₗ[R] P := { g with map_smul' := hg }
    exact ⟨hb.lift gl, fun x ↦ hb.lift_eq gl x,
      fun w hw ↦ hb.algHom_ext _ _ fun x ↦ (hw x).trans (hb.lift_eq gl x).symm⟩

end RingHom
