/-
The Lie algebra of vertical derivations of an affine torsor.
-/
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.AdjointRows
import Mathlib.RingTheory.Derivation.Lie

/-!
# Vertical derivations of a torsor

The derivations of the functions on an affine torsor over its base that commute with the coaction
form a Lie algebra over the base: the sections of the adjoint bundle.

## Main definitions

* `HopfAlgebra.AffineTorsor.vertical`: the Lie algebra.
* `HopfAlgebra.AffineTorsor.rowsEquivVertical`: its elements as adjoint rows.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- The vertical derivations of a torsor: those over the base that commute with the coaction. -/
def vertical (P : AffineTorsor k H B) : LieSubalgebra B (Derivation B P.A P.A) where
  carrier := {v | P.coaction.IsEquivariant P.coaction ((v : P.A →ₗ[B] P.A).restrictScalars k)}
  add_mem' {v w} hv hw := LinearMap.ext fun a ↦ by
    have h := congrArg₂ (· + ·) (hv.apply a) (hw.apply a)
    simpa [LinearMap.restrictScalars_add, LinearMap.rTensor_add] using h
  zero_mem' := LinearMap.ext fun a ↦ by simp
  smul_mem' b v hv := by
    have h := (P.isAlgebraCoaction.isEquivariant_mulLeft
      (P.isTorsor.isInvariantOver b)).comp hv
    refine Eq.mp (congrArg (P.coaction.IsEquivariant P.coaction) ?_) h
    refine LinearMap.ext fun a ↦ ?_
    exact (Algebra.smul_def b (v a)).symm
  lie_mem' {v w} hv hw := by
    have h₁ := hv.comp hw
    have h₂ := hw.comp hv
    refine LinearMap.ext fun a ↦ ?_
    have h := congrArg₂ (· - ·) (h₁.apply a) (h₂.apply a)
    rw [← LinearMap.sub_apply, ← LinearMap.rTensor_sub, ← map_sub] at h
    exact h

/-- Vertical derivations are linear over the base. -/
theorem mem_vertical {P : AffineTorsor k H B} {v : Derivation B P.A P.A} : v ∈ P.vertical ↔
    P.coaction.IsEquivariant P.coaction ((v : P.A →ₗ[B] P.A).restrictScalars k) :=
  Iff.rfl

open SatakeTheory.CoarseFunctor

variable [Algebra.FiniteType k H] {d : ℕ} (e : Module.Basis (Fin d) k (adjointComodule k H))

/-- **The vertical derivations are the sections of the adjoint bundle.** -/
def rowsEquivVertical (P : AffineTorsor k H B) : P.rows (adjointCoeff e) ≃ₗ[B] P.vertical :=
  let φ := adjointDerivation P (FDComod.coact_basis (adjointComodule k H) e)
  { toFun := fun v ↦
      ⟨Derivation.mk' { (φ v).1 with
        map_smul' := fun b a ↦ by
          have h := (φ v).2
          refine (congrArg (φ v).1 (Algebra.smul_def b a)).trans ((h.leibniz _ _).trans ?_)
          rw [h.apply_algebraMap, LinearMap.zero_apply, map_zero, mul_zero, add_zero]
          exact (Algebra.smul_def b ((φ v).1 a)).symm } (φ v).2.leibniz, (φ v).2.isEquivariant⟩
    invFun := fun v ↦ φ.symm ⟨((v.1 : P.A →ₗ[B] P.A).restrictScalars k), v.1.leibniz, v.2,
      fun b ↦ (v.1.map_algebraMap b).trans (map_zero _).symm⟩
    left_inv := fun v ↦ φ.symm_apply_apply v
    right_inv := fun v ↦ Subtype.ext (Derivation.ext fun a ↦
      LinearMap.congr_fun (congrArg Subtype.val (φ.apply_symm_apply _)) a)
    map_add' := fun v w ↦ Subtype.ext (Derivation.ext fun a ↦
      LinearMap.congr_fun (congrArg Subtype.val (map_add φ v w)) a)
    map_smul' := fun b v ↦ Subtype.ext (Derivation.ext fun a ↦
      (rowDerivation_smul (FDComod.coact_basis (adjointComodule k H) e) b v a).trans
        (Algebra.smul_def b _).symm) }

/-- The values of the derivation of a row. -/
theorem rowsEquivVertical_apply (P : AffineTorsor k H B) (v : P.rows (adjointCoeff e)) (a : P) :
    (rowsEquivVertical e P v).1 a =
      IsAlgebraCoaction.formPairing (formOfRow e (v : Fin d → P)) (P.coaction.coact a) :=
  rfl

variable {P : AffineTorsor k H B} {P' : AffineTorsor k H B'} {φ : B →ₐ[k] B'}

/-- The derivation of a row on a base change. -/
theorem Hom.rowsEquivVertical_mapRows (f : Hom φ P P') (v : P.rows (adjointCoeff e)) (a : P) :
    (rowsEquivVertical e P' (f.mapRows v)).1 (f.toAlgHom a) =
      f.toAlgHom ((rowsEquivVertical e P v).1 a) :=
  (f.apply_rowDerivation (FDComod.coact_basis (adjointComodule k H) e) v a).symm

end HopfAlgebra.AffineTorsor
