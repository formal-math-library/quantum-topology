/-
The derivations of a torsor over its base as the sections of the adjoint bundle.
-/
import Canon.Lemmas.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.AffineGroup.TorsorLifting.FormDerivation
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Rows

/-!
# The derivations of a torsor over its base

The equivariant derivations of a torsor over its base are the sections of the adjoint bundle, the
rows for the contragredient adjoint matrix.  The commutator with an equivariant derivation is its
action on sections.

* `SatakeTheory.CoarseFunctor.verticalDerivations`: the derivations over the base.
* `SatakeTheory.CoarseFunctor.adjointDerivation`: the equivalence with the adjoint rows.
* `SatakeTheory.CoarseFunctor.adjointDerivation_mapRows`: commutators.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- The equivariant derivations of a torsor over its base. -/
def verticalDerivations (P : AffineTorsor k H B) : Submodule k (P →ₗ[k] P) where
  carrier := {δ | IsTorsorDerivation (AffineTorsor.Hom.id P) 0 δ}
  add_mem' h h' := by simpa using h.add h'
  zero_mem' := .zero _
  smul_mem' r δ h := by
    have h' := h.smul (algebraMap k B r)
    rw [smul_zero, ← IsScalarTower.algebraMap_apply] at h'
    exact (show algebraMap k P r • δ = r • δ from algebraMap_smul P r δ) ▸ h'

variable {P : AffineTorsor k H B} {P' : AffineTorsor k H B'}

/-- The derivation of an adjoint form is one over the base. -/
theorem formDerivation_mem_verticalDerivations (η : adjointForms P.coaction ⊤) :
    (AffineTorsor.formDerivation η).toLinearMap ∈ verticalDerivations P where
  leibniz a c := (AffineTorsor.formDerivation η).leibniz a c
  isEquivariant := P.isEquivariant_formDerivation η
  apply_algebraMap x := by simp

/-- Each derivation over the base is that of exactly one adjoint form. -/
theorem existsUnique_formDerivation_eq (δ : verticalDerivations P) :
    ∃! η : adjointForms P.coaction ⊤, ∀ a, AffineTorsor.formDerivation η a = δ.1 a := by
  have h := δ.2
  have h' := AffineTorsor.existsUnique_form_sub (T := P) (d := 0) 0 (Derivation.mk' δ.1 h.leibniz)
    (LinearMap.ext fun a ↦ by simp) h.isEquivariant (by simp) h.apply_algebraMap
  refine (existsUnique_congr fun η ↦ forall_congr' fun a ↦ ?_).mp h'
  rw [Derivation.zero_apply, zero_add, eq_comm]
  rfl

variable [Algebra.FiniteType k H] {r : ℕ} {b : Module.Basis (Fin r) k (PointDerivation k H)}
  {d : Fin r → Fin r → H} (hd : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable (P) in
/-- **The derivations over the base are the rows of the contragredient adjoint matrix.** -/
def adjointDerivation :
    P.rows (fun i j ↦ antipode k (d j i)) ≃ₗ[k] verticalDerivations P :=
  (P.isTorsor.adjointFormsEquivEquivariantRows b hd).trans <|
    LinearEquiv.ofBijective
      { toFun := fun η ↦ ⟨_, formDerivation_mem_verticalDerivations η⟩
        map_add' := fun η η' ↦ Subtype.ext (LinearMap.ext fun a ↦ by simp)
        map_smul' := fun r η ↦ Subtype.ext (LinearMap.ext fun a ↦ by simp) }
      ⟨fun η η' h ↦ (existsUnique_formDerivation_eq _).unique (fun _ ↦ rfl) fun a ↦
          (LinearMap.congr_fun (congrArg Subtype.val h) a).symm,
        fun δ ↦ (existsUnique_formDerivation_eq δ).exists.imp fun _ h ↦
          Subtype.ext (LinearMap.ext h)⟩

/-- The values of the derivation of an adjoint row. -/
theorem adjointDerivation_apply (v : P.rows fun i j ↦ antipode k (d j i)) (a : P) :
    (adjointDerivation P hd v).1 a =
      formPairing (formOfRow b (v : Fin r → P)) (P.coaction.coact a) :=
  rfl

/-- Derivations of adjoint rows are carried along maps of torsors. -/
theorem apply_adjointDerivation {φ : B →ₐ[k] B'} (g : AffineTorsor.Hom φ P P')
    (v : P.rows fun i j ↦ antipode k (d j i)) (a : P) :
    g.toAlgHom ((adjointDerivation P hd v).1 a) =
      (adjointDerivation P' hd (g.mapRows v)).1 (g.toAlgHom a) := by
  rw [adjointDerivation_apply, adjointDerivation_apply,
    show P'.coaction.coact (g.toAlgHom a) = _ from (g.isEquivariant.apply a).symm,
    show ((g.mapRows v : P'.rows _) : Fin r → P') = g.toAlgHom ∘ (v : Fin r → P) from rfl,
    ← comp_formOfRow]
  induction P.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp

/-- **The commutator with an equivariant derivation** is its action on adjoint rows. -/
theorem adjointDerivation_mapRows {D : B →ₗ[k] B} {δ : P →ₗ[k] P}
    (h : IsTorsorDerivation (AffineTorsor.Hom.id P) D δ)
    (v : P.rows fun i j ↦ antipode k (d j i)) :
    (adjointDerivation P hd (h.mapRows v)).1 =
      δ ∘ₗ (adjointDerivation P hd v).1 - (adjointDerivation P hd v).1 ∘ₗ δ := by
  refine LinearMap.ext fun a ↦ eq_sub_of_add_eq ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, adjointDerivation_apply, adjointDerivation_apply,
    adjointDerivation_apply, ← h.isEquivariant.apply]
  induction P.coaction.coact a with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, ← hx, ← hy]
    abel
  | tmul x f =>
    have hv : formOfRow b (h.mapRows v : Fin r → P) f = δ (formOfRow b (v : Fin r → P) f) := by
      simp [formOfRow_apply, IsTorsorDerivation.mapRows]
    rw [LinearMap.rTensor_tmul, formPairing_tmul, formPairing_tmul, formPairing_tmul, hv,
      h.leibniz, mul_comm (δ x)]
    rfl

end SatakeTheory.CoarseFunctor
