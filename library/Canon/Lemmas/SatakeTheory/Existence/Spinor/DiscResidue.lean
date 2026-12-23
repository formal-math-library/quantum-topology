import Canon.Lemmas.LanglandsTheory.LoopPosition.DiscSeries
import Canon.Lemmas.LanglandsTheory.PointsDescend.NodeDiscAffine
import Canon.Lemmas.SatakeTheory.Existence.Spinor.SeriesResidue

/-!
# Residues on the punctured disc of one point

In a coordinate the functions on the punctured disc of one point are Laurent series over the
parameters.  The residue of such a function times the differential of the coordinate is the
coefficient at minus one; it is natural in the parameters and, with the derivative of one
coordinate in the other, independent of the coordinate.

## Main definitions

* `SatakeTheory.DiscExpansion`: functions on the disc as series.
* `SatakeTheory.DiscExpansion.residue`
* `SatakeTheory.DiscExpansion.derivation`: the derivative in the coordinate.

## Main results

* `SatakeTheory.DiscExpansion.residue_natural`
* `SatakeTheory.DiscExpansion.residue_eq`: change of the coordinate.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsSpectral PowerSeries LaurentSeries
open LanglandsTheory.PointsDescend (toPunctureAll)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The functions on the disc and on the punctured disc of one point as series over the
parameters in a coordinate. -/
structure DiscExpansion (D : PuncturedDiscData X) where
  /-- The functions on the disc. -/
  series : (functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧
  /-- The functions on the punctured disc. -/
  laurent : (functionsFunctor.obj (punctureAll D) : Type u) ≃ₐ[k] (D.algebra : Type u)⸨X⸩
  series_baseHom (c : D.algebra) : series (D.baseHom c) = C c
  laurent_map (r : (functionsFunctor.obj D : Type u)) :
    laurent ((functionsFunctor.map (toPunctureAll D)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (series r)

namespace DiscExpansion

variable {D D' : PuncturedDiscData X} (E : DiscExpansion D) (E' : DiscExpansion D')

/-- A generator of the ideal of the point is the coordinate of an expansion. -/
theorem exists_series_eq_X [IsAlgClosed k] (hD : D.punctured = ∅) (hone : D.points.card = 1)
    {ϖ : (functionsFunctor.obj D : Type u)} (hϖ : graphsFunctionsIdeal D = Ideal.span {ϖ}) :
    ∃ E : DiscExpansion D, E.series ϖ = PowerSeries.X := by
  obtain ⟨φ, ψ, h₁, h₂, h₃⟩ := LanglandsTheory.exists_discSeries hD hone hϖ (toPunctureAll D) rfl
  exact ⟨⟨φ, ψ, h₂, h₃⟩, h₁⟩

theorem series_smul (c : D.algebra) (r : (functionsFunctor.obj D : Type u)) :
    E.series (c • r) = c • E.series r := by
  rw [Algebra.smul_def, map_mul, PowerSeries.smul_eq_C_mul]
  exact congrArg (· * E.series r) (E.series_baseHom c)

theorem laurent_baseHom (c : D.algebra) :
    E.laurent ((punctureAll D).baseHom c) = HahnSeries.C c := by
  have h := E.laurent_map (D.baseHom c)
  rw [E.series_baseHom, PuncturedDiscData.functionsFunctor_baseHom] at h
  exact h.trans (HahnSeries.ofPowerSeries_C c)

/-- The derivative in the coordinate. -/
def derivation : Derivation D.algebra (functionsFunctor.obj D : Type u)
    (functionsFunctor.obj D : Type u) :=
  Derivation.mk'
    { toFun r := E.series.symm (d⁄dX D.algebra (E.series r))
      map_add' r s := by rw [map_add, map_add, map_add]
      map_smul' c r := by
        rw [E.series_smul, Derivation.map_smul, RingHom.id_apply]
        refine E.series.symm_apply_eq.2 ?_
        rw [E.series_smul, AlgEquiv.apply_symm_apply] }
    fun r s => by
      change E.series.symm (d⁄dX D.algebra (E.series (r * s))) =
        r * E.series.symm (d⁄dX D.algebra (E.series s)) +
          s * E.series.symm (d⁄dX D.algebra (E.series r))
      refine E.series.symm_apply_eq.2 ?_
      rw [map_mul E.series, Derivation.leibniz, map_add E.series, map_mul E.series,
        map_mul E.series, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply, smul_eq_mul,
        smul_eq_mul]

theorem derivation_apply (r : (functionsFunctor.obj D : Type u)) :
    E.derivation r = E.series.symm (d⁄dX D.algebra (E.series r)) := rfl

/-- The residue at the point of a function on the punctured disc times the differential of the
coordinate. -/
def residue : (functionsFunctor.obj (punctureAll D) : Type u) →ₗ[(punctureAll D).algebra]
    (punctureAll D).algebra where
  toFun z := (E.laurent z).coeff (-1)
  map_add' z z' := by rw [map_add, HahnSeries.coeff_add]
  map_smul' c z := by
    rw [Algebra.smul_def, map_mul]
    refine (congrArg (fun a => (a * E.laurent z).coeff (-1)) (E.laurent_baseHom c)).trans ?_
    rw [HahnSeries.C_mul_eq_smul]
    rfl

theorem residue_apply (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    E.residue z = (E.laurent z).coeff (-1) := rfl

/-- Functions on the disc have no residue. -/
theorem residue_map (r : (functionsFunctor.obj D : Type u)) :
    E.residue ((functionsFunctor.map (toPunctureAll D)).hom r) = 0 := by
  rw [residue_apply, E.laurent_map]
  exact coeff_neg_one_coe _

/-- **Residues are natural in the parameters.** -/
theorem residue_natural [IsAlgClosed k] (hD : D.punctured = ∅) (hone : D.points.card = 1)
    (hX : graphsFunctionsIdeal D = Ideal.span {E.series.symm PowerSeries.X}) {f : D ⟶ D'}
    {f' : punctureAll D ⟶ punctureAll D'} (hf : f'.map = f.map)
    (hE : E'.series ((functionsFunctor.map f).hom (E.series.symm PowerSeries.X)) = PowerSeries.X)
    (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    E'.residue ((functionsFunctor.map f').hom z) = f.map.hom (E.residue z) := by
  have h₁ := LanglandsTheory.discSeries_natural hD hone hX E.series (E.series.apply_symm_apply _)
    E.series_baseHom f E'.series hE E'.series_baseHom
  have h₂ := LanglandsTheory.discLaurent_natural hD hX (toPunctureAll D) rfl E.series E.laurent
    E.laurent_map f f' (toPunctureAll D') (PuncturedDiscData.Hom.ext
      ((Category.id_comp _).trans (hf.trans (Category.comp_id _).symm))) E'.series E'.laurent
    E'.laurent_map h₁
  exact congrArg (HahnSeries.coeff · (-1)) (AlgHom.congr_fun h₂ z)

/-- **Residues do not depend on the coordinate**: the differential of another coordinate is that
of the given one times the derivative. -/
theorem residue_eq [CharZero k] (E' : DiscExpansion D) {u v : (D.algebra : Type u)⟦X⟧}
    (h : u * v = 1) (hu : E.series (E'.series.symm PowerSeries.X) = PowerSeries.X * u)
    (z : (functionsFunctor.obj (punctureAll D) : Type u)) :
    E'.residue z = E.residue (z * (functionsFunctor.map (toPunctureAll D)).hom
      (E.series.symm (d⁄dX D.algebra (PowerSeries.X * u)))) := by
  have : IsAddTorsionFree D.algebra := .of_isTorsionFree k _
  let σ : (D.algebra : Type u)⸨X⸩ →+* (D.algebra : Type u)⸨X⸩ :=
    E.laurent.toRingEquiv.toRingHom.comp E'.laurent.symm.toRingEquiv.toRingHom
  have hσ (p : (D.algebra : Type u)⟦X⟧) :
      σ p = (E.series (E'.series.symm p) : (D.algebra : Type u)⟦X⟧) := by
    refine (congrArg E.laurent ?_).trans (E.laurent_map (E'.series.symm p))
    refine E'.laurent.symm_apply_eq.2 ?_
    rw [E'.laurent_map, AlgEquiv.apply_symm_apply]
    rfl
  have key := coeff_map_mul_derivative (σ := σ) (fun r => ?_) (fun p => ⟨_, hσ p⟩) h
    ((hσ _).trans (congrArg _ hu)) (E'.laurent z)
  · refine key.symm.trans (congrArg (HahnSeries.coeff · (-1)) ?_)
    rw [map_mul E.laurent, E.laurent_map, AlgEquiv.apply_symm_apply]
    exact congrArg (· * _) (congrArg E.laurent (E'.laurent.symm_apply_apply z))
  · exact (congrArg E.laurent (E'.laurent.symm_apply_eq.2 (E'.laurent_baseHom r).symm)).trans
      (E.laurent_baseHom r)

end DiscExpansion

end SatakeTheory

end
