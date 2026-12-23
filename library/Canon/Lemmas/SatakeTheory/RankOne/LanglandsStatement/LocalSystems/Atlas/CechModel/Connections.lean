import Canon.Lemmas.AffineGroup.TorsorLifting.AdjointRows
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.EquivariantDerivation
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.HomDerivation
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.TorsorLifting.FormDerivation
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ClassicalComparison.Basic

/-!
# Connections on two charts with adjusted difference

Let `C` be a two-chart curve whose charts carry vector fields `D₀`, `D₁` with `D₀` restricting to
`g` times and `D₁` to the field `D` on the overlap. For a family of torsors with smooth group the
connections on the charts, as equivariant derivations over the fields, exist, and if `ψ` completes
the scaled Čech map of the adjoint rows to a surjection they can be changed so that their
difference on the overlap is `ψ w`. Such connections are carried along every map of families.

## Main definitions

* `HopfAlgebra.AffineTorsor.rowDerivation`: the vertical derivation of an adjoint row.
-/

noncomputable section

open TensorProduct RightComodule RightComodule.IsAlgebraCoaction
open HopfAlgebra (AffineTorsor PointDerivation adjointCoact antipode)
open ClassicalLanglands.Picard (TwoChartCurve)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation)

universe u

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra.AffineTorsor

variable {k H B B' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing B] [Algebra k B]
  [CommRing B'] [Algebra k B']

/-- An equivariant derivation of a torsor over a derivation of the base. -/
structure IsConnectionOver (T : AffineTorsor k H B) (d : Derivation k B B)
    (δ : Derivation k T.A T.A) : Prop where
  isEquivariant : T.coaction.IsEquivariant T.coaction δ.toLinearMap
  apply_algebraMap : ∀ b, δ (algebraMap B T.A b) = algebraMap B T.A (d b)

/-- `δ'` restricts `δ` with the factor `e` along a map of torsors. -/
def Hom.IsRestriction {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'}
    (f : Hom ψ T T') (e : B') (δ : Derivation k T.A T.A) (δ' : Derivation k T'.A T'.A) : Prop :=
  ∀ a, δ' (f.toAlgHom a) = algebraMap B' T'.A e * f.toAlgHom (δ a)

variable {n : ℕ} {d : Fin n → Fin n → H} {T : AffineTorsor k H B}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} [Algebra.FiniteType k H]
  (hb : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ d i j)

variable (T) in
/-- The vertical derivation of an adjoint row. -/
def rowDerivation :
    T.rows (fun i l ↦ antipode k (d l i)) →ₗ[k] Derivation k T.A T.A :=
  formDerivation ∘ₗ (T.isTorsor.adjointFormsEquivEquivariantRows b hb).toLinearMap

/-- Its values. -/
theorem rowDerivation_apply (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    T.rowDerivation hb v a = formPairing (formOfRow b (v : Fin n → T.A)) (T.coaction.coact a) :=
  rfl

/-- It is linear over the base. -/
theorem rowDerivation_smul (β : B) (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    T.rowDerivation hb (β • v) a = algebraMap B T.A β * T.rowDerivation hb v a := by
  simp only [rowDerivation_apply, SetLike.val_smul]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul x f =>
    simp only [formPairing_tmul, formOfRow_apply, Pi.smul_apply, Algebra.smul_def (A := T.A),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- It commutes with maps of torsors. -/
theorem Hom.apply_rowDerivation {ψ : B →ₐ[k] B'} {T' : AffineTorsor k H B'} (f : Hom ψ T T')
    (v : T.rows (fun i l ↦ antipode k (d l i))) (a : T.A) :
    f.toAlgHom (T.rowDerivation hb v a) = T'.rowDerivation hb (f.mapRows v) (f.toAlgHom a) := by
  rw [rowDerivation_apply, rowDerivation_apply,
    show T'.coaction.coact (f.toAlgHom a) = _ from (f.isEquivariant.apply a).symm,
    show ((f.mapRows v : T'.rows _) : Fin n → T'.A) = f.toAlgHom ∘ (v : Fin n → T.A) from rfl,
    ← comp_formOfRow]
  induction T.coaction.coact a with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x f => simp

/-- Changing a connection by a row gives a connection. -/
theorem IsConnectionOver.add_row {D : Derivation k B B} {δ : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (v : T.rows (fun i l ↦ antipode k (d l i))) :
    T.IsConnectionOver D (δ + T.rowDerivation hb v) where
  isEquivariant := LinearMap.ext fun a ↦ by
    have h₁ := h.isEquivariant.apply a
    have h₂ : T.coaction.coact (T.rowDerivation hb v a) =
        (T.rowDerivation hb v).toLinearMap.rTensor H (T.coaction.coact a) :=
      ((T.isEquivariant_formDerivation
        (T.isTorsor.adjointFormsEquivEquivariantRows b hb v)).apply a).symm
    show ((δ + T.rowDerivation hb v).toLinearMap).rTensor H (T.coaction.coact a) =
      T.coaction.coact (δ a + T.rowDerivation hb v a)
    rw [map_add, h₂, show (δ + T.rowDerivation hb v).toLinearMap =
      δ.toLinearMap + (T.rowDerivation hb v).toLinearMap from rfl, LinearMap.rTensor_add,
      LinearMap.add_apply]
    exact congrArg (· + _) h₁
  apply_algebraMap b' := by
    rw [Derivation.add_apply, h.apply_algebraMap]
    exact add_eq_left.2 (formDerivation_algebraMap _ b')

/-- Connections over one field differ by exactly one row. -/
theorem IsConnectionOver.existsUnique_row {D : Derivation k B B} {δ δ' : Derivation k T.A T.A}
    (h : T.IsConnectionOver D δ) (h' : T.IsConnectionOver D δ') :
    ∃! v : T.rows (fun i l ↦ antipode k (d l i)), δ' = δ + T.rowDerivation hb v := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_form_sub δ δ' h.isEquivariant h'.isEquivariant
    h.apply_algebraMap h'.apply_algebraMap
  refine ⟨(T.isTorsor.adjointFormsEquivEquivariantRows b hb).symm η, Derivation.ext fun a ↦ ?_,
    fun v hv ↦ ?_⟩
  · rw [Derivation.add_apply, hη a]
    exact congrArg (δ a + ·) (congrArg (fun ξ ↦ formDerivation ξ a)
      (LinearEquiv.apply_symm_apply (T.isTorsor.adjointFormsEquivEquivariantRows b hb) η).symm)
  · exact (LinearEquiv.eq_symm_apply _).2 (huniq _ fun a ↦ by rw [hv]; rfl)

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

namespace SatakeTheory.RankOne.ClassicalLanglands.BunG.TwoChartTorsor

open SatakeTheory.RankOne

attribute [local instance] HopfAlgebra.AffineTorsor.rowsModule

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {a : ℕ}

namespace AdjustedConnections

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R'] [IsScalarTower k R R']

omit [Algebra R R'] [IsScalarTower k R R'] in
/-- A field of a chart is carried along a change of parameters. -/
theorem baseDerivation_map {A₀ : Type u} [CommRing A₀] [Algebra k A₀] (D : Derivation k A₀ A₀)
    (f : R →ₐ[k] R') (x : R ⊗[k] A₀) :
    baseDerivation R' D (Algebra.TensorProduct.map f (AlgHom.id k A₀) x) =
      1 * Algebra.TensorProduct.map f (AlgHom.id k A₀) (baseDerivation R D x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | tmul r a => simp

end AdjustedConnections

end SatakeTheory.RankOne.ClassicalLanglands.BunG.TwoChartTorsor

end
