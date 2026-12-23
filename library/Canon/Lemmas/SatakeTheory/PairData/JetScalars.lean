/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.ConjugateDirectImage
import Canon.Lemmas.ClassicalLanglands.DModule.ConnectionEnd
import Canon.Lemmas.ClassicalLanglands.DModule.StructureSimple
import Canon.Lemmas.LanglandsSatake.Fibre.JetInvarianceClasses
import Canon.Lemmas.LanglandsSatake.Fibre.MatrixGraph
import Canon.Lemmas.LanglandsStatement.Satake.AmbientProjection

/-!
# Classes of the jets in degree zero

The functions on a connected smooth scheme are a simple connection, so their endomorphisms are the
scalars; hence so are the classes of the jets of a connected smooth group in degree zero.

## Main results

* `SatakeTheory.exists_classPart_zero_eq_smul_jets`
-/

noncomputable section

universe u w

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsSatake LanglandsStatement

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

/-- Classes in degree zero are scalars on a connected smooth scheme, for any module isomorphic to
the functions. -/
theorem exists_classPart_zero_eq_smul {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [ConnectedSpace X.left] [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (i : M ≅ structureModule X)
    (a : ∀ n, Ext.{w} M M n) :
    ∃ c : k, classPart k M M (· = 0) a = c • gradedOf (𝟙 M) := by
  have := irreducibleSpace_of_smooth (X := X)
  obtain ⟨c, hc⟩ := exists_eq_smul_id_of_isSimpleDModule (isSimpleDModule_structureModule X)
    (isIntegrableConnection_functions X) (i.inv ≫ Ext.homEquiv₀ (a 0) ≫ i.hom)
  have h : Ext.homEquiv₀ (a 0) = c • 𝟙 M := by
    have := congrArg (fun g => i.hom ≫ g ≫ i.inv) hc
    simpa [Linear.smul_comp, Linear.comp_smul] using this
  refine ⟨c, funext fun n => ?_⟩
  rcases n with _ | n
  · rw [classPart_apply, if_pos rfl, Pi.smul_apply]
    change a 0 = c • Ext.mk₀ (𝟙 M)
    rw [← Ext.mk₀_smul, ← h, Ext.mk₀_homEquiv₀_apply]
  · rw [classPart_apply, if_neg n.succ_ne_zero, Pi.smul_apply]
    exact (smul_zero c).symm

/-- **The classes of the jets in degree zero are scalars.** -/
theorem exists_classPart_zero_eq_smul_jets {H : Type u} [CommRing H] [IsDomain H] [Algebra k H]
    [Algebra.Smooth k H] (n : ℕ)
    [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf (baseOver k (JetAlgebra k H n))))]
    [Smooth (baseOver k (JetAlgebra k H n)).hom]
    {M : SheafOfModules.{u} (differentialOperatorSheaf (baseOver k (JetAlgebra k H n)))}
    (i : M ≅ structureModule (baseOver k (JetAlgebra k H n))) (a : ∀ m, Ext.{w} M M m) :
    ∃ c : k, classPart k M M (· = 0) a = c • gradedOf (𝟙 M) :=
  have := JetAlgebra.isDomain_of_smooth k H n
  have : ConnectedSpace (baseOver k (JetAlgebra k H n)).left :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (JetAlgebra k H n)))
  exists_classPart_zero_eq_smul i a

end SatakeTheory

end
