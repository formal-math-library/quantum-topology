import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedClasses
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSemipurity

/-!
# A small closed subset has no cohomology in high degrees

Let a closed subset of a smooth proper variety lie in the part of dimension `n` and have dimension
at most `e`. Its cohomology of degree `a` has zero component there for `2 e < a`: by semipurity
there are no extensions with supports in it of degree `2 n - a`.

## Main results

* `SatakeTheory.closedCohomology_apply_eq_zero_of_small`
-/

universe u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [IsProper X.hom] {Z : Set X.left}

/-- **A closed subset of dimension at most `e` has no cohomology above degree `2 e`.** -/
theorem closedCohomology_apply_eq_zero_of_small (hZ : IsClosed Z) {n e a : ℕ}
    (hn : Z ⊆ dimensionLocus X n) (hdim : topologicalKrullDim Z ≤ (e : ℕ)) (ha : 2 * e < a)
    (x : Paired.closedCohomology X hZ a) : x n = 0 := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := { }
  refine Subtype.ext (LinearMap.ext fun b => ?_)
  suffices hb : b = 0 by subst hb; exact (map_zero _).trans (map_zero _).symm
  funext m
  have hm : (m.1 : ℤ) + a = 2 * n := by have := m.2; omega
  have : IsIso ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).map
      (sectionsSupportedInι (structureModule X) (dimensionLocus X n))) := by
    refine isIso_of_stalkAb _ fun x => ?_
    by_cases hx : x ∈ Z
    · have := isIso_stalkAb_sectionsSupportedInι (structureModule X) (hn hx)
      have h := stalkExtendByZeroIso_naturality hZ.isLocallyClosed
        (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) hx
      rw [← Iso.eq_comp_inv, Category.assoc] at h
      rw [h]
      infer_instance
    · exact ⟨0, (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).eq_of_src _ _,
        (isZero_stalkAb_extendByZero hZ.isLocallyClosed _ hx).eq_of_src _ _⟩
  let i := asIso ((extendByZero (R := differentialOperatorSheaf X) hZ.isLocallyClosed).map
    (sectionsSupportedInι (structureModule X) (dimensionLocus X n)))
  obtain ⟨E⟩ := Semipurity.nonempty_linearEquiv_ext_structureModuleOfDim
    (M := structureModuleOfDim X n) hZ.isLocallyClosed hn m.1
  have h0 := subsingleton_ext_of_topologicalKrullDim_le hZ.isLocallyClosed hn hdim
    (q := m.1) (by omega)
  have h1 : Subsingleton (Ext.{u} ((extendByZero hZ.isLocallyClosed).obj
      (structureModuleOfDim X n)) (structureModule X) m.1) :=
    ⟨fun y z => ((Ext.mk₀_id_comp y).symm.trans (by
      rw [← i.hom_inv_id, ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc,
        h0.elim ((Ext.mk₀ i.inv).comp y _) ((Ext.mk₀ i.inv).comp z (zero_add _))])).trans
      (Ext.mk₀_id_comp z)⟩
  exact E.injective (h1.elim _ _)

end SatakeTheory

end
