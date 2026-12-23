import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.LanglandsSatake.Pinning.LocusFunctions
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.ChartLine
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.DeltaSocle

/-!
# The intermediate extension on a chart of a cell

Let an affine open `U` be isomorphic to affine space and let an irreducible subvariety be cut out
in it by the last `q` variables, its boundary being invisible on `U`. The sections over `U` of the
intermediate extension of its functions are the delta module of that subspace, and so their
extensions by the functions are concentrated in degree `q`.

## Main results

* `LanglandsSatake.exists_deltaEquiv_cellSections`: the delta module.
* `LanglandsSatake.subsingleton_ext_cellSections`: the concentration.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Abelian Opposite DerivedGeometry ClassicalLanglands Semipurity

open scoped ModuleCat

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra ClassicalLanglands.opRing

attribute [local instance 2000] ClassicalLanglands.opModule

attribute [local instance low] SubmonoidClass.instPow OneMemClass.one ZeroMemClass.zero
  AddSubgroupClass.sub

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} {d q : ℕ} (φ : MvPolynomial (Fin d ⊕ Fin q) k ≃ₐ[k] Γ(X.left, U))

/-- The coordinates of the chart of a cell, those along the cell first. -/
abbrev cellCoordinates : CoordinateSystem k Γ(X.left, U) (Fin (d + q)) :=
  (CoordinateSystem.ofMvPolynomial φ).reindex finSumFinEquiv

omit [CharZero k] in
/-- The coordinates transversal to the cell are the last variables. -/
theorem cellCoordinates_natAdd (j : Fin q) :
    (cellCoordinates φ).coord (Fin.natAdd d j) = φ (MvPolynomial.X (Sum.inr j)) := by
  rw [CoordinateSystem.reindex_coord, finSumFinEquiv_symm_apply_natAdd,
    CoordinateSystem.ofMvPolynomial_coord]

include φ in
/-- The operators on an affine open with coordinates form a Noetherian ring. -/
theorem isNoetherianRing_cellOperators [Smooth X.hom] (hU : IsAffineOpen U) :
    IsNoetherianRing (differentialOperatorsOn X U) :=
  have : Algebra.Smooth k Γ(X.left, U) := smooth_sections (k := k) hU
  have : IsNoetherianRing Γ(X.left, U) := Algebra.FiniteType.isNoetherianRing k _
  LanglandsStatement.isNoetherianRing_differentialOperatorsOn U hU (cellCoordinates φ)

variable [Smooth X.hom] [IsAlgClosed k] (hU : IsAffineOpen U) {Y : Set X.left}
  (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  (hM : IsIntermediateExtensionOfStructure X Y M) (hUY : (U : Set X.left) ⊆ coborder Y)
  (hS : ∀ y ∈ U, y ∈ Y ↔ ∀ j, y ∉ X.left.basicOpen (φ (MvPolynomial.X (Sum.inr j))))

include hY hirr hM hUY hS in
/-- **The delta module.** -/
theorem exists_deltaEquiv_cellSections :
    Nonempty ((differentialOperatorsOn X U ⧸
        deltaRelations hU (cellCoordinates φ) (Set.range (Fin.natAdd d)))
      ≃ₗ[differentialOperatorsOn X U] dSections M U) :=
  nonempty_deltaEquiv_of_subset_coborder hU (cellCoordinates φ) hY hirr hM hUY fun y hy =>
    (hS y hy).trans (by rw [Set.forall_mem_range]; simp only [cellCoordinates_natAdd])

include hY hirr hM hUY hS hU in
/-- **The concentration.** -/
theorem subsingleton_ext_cellSections
    [HasExt.{u} (ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op U)))] {i : ℕ}
    (hi : i ≠ q) :
    Subsingleton (Ext.{u} ((LanglandsStatement.sectionsAt U).obj (structureModule X))
      ((LanglandsStatement.sectionsAt U).obj M) i) := zeta% reduceProj% clean% by
  obtain ⟨ψ⟩ := exists_deltaEquiv_cellSections φ hU hY hirr hM hUY hS
  obtain ⟨ε, -, -, hnil, hann, hker, hop⟩ := exists_deltaSocle hU (cellCoordinates φ) ψ
  exact subsingleton_ext_sections_of_socle hU (cellCoordinates φ)
    ⟨Fin.natAdd d, Fin.natAdd_injective q d⟩
    (L := (LanglandsStatement.sectionsAt U).obj M) (ε := ε) (fun j ℓ => hnil _ ⟨j, rfl⟩ ℓ)
    (fun a => (hann a).trans (by rw [← Set.range_comp]; exact Iff.rfl))
    (fun ℓ h => hker ℓ (by rintro _ ⟨j, rfl⟩; exact h j)) hop
    (fun l hl a => exists_antiderivative_of_variables (cellCoordinates φ) φ finSumFinEquiv
      (fun v => by simp [CoordinateSystem.ofMvPolynomial_coord]) _
      (fun j => (finSumFinEquiv_apply_right j).symm) hl a) hi

end SatakePackage.LanglandsSatake

end
