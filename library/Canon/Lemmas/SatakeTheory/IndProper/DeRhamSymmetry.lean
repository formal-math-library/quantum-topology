import Canon.Lemmas.SatakeTheory.IndProper.Light.DeRhamBaseChange
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Symmetry
import Canon.Lemmas.SatakeTheory.IndProper.PoincareSymmetry.Trace
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Symmetry of de Rham cohomology of smooth proper schemes

Over an algebraically closed field of characteristic zero the constant object of a smooth proper
scheme has a trace, which pairs its self-extensions in complementary degrees without kernel;
extension of scalars to an algebraic closure gives the symmetry over every field of
characteristic zero.

## Main results

* `SatakeTheory.finrank_ext_symm`: the symmetry about the dimension.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison

universe u w

namespace SatakeTheory

attribute [local instance] hasExt_differentialOperatorSheaf

/-- Over an algebraically closed field of characteristic zero the de Rham cohomology of a smooth
proper scheme of pure dimension `d` has equal ranks in degrees with sum `2 d`. -/
theorem finrank_ext_symm_of_isAlgClosed {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    [∀ X : Over (Spec (CommRingCat.of K)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (Z : Over (Spec (CommRingCat.of K))) (d : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [IsProper Z.hom] {a b : ℕ} (hab : a + b = 2 * d) :
    Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) a) =
      Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) b) := by
  let V : SmoothVariety K :=
    ⟨Z, SmoothOfRelativeDimension.smooth d _, inferInstance, inferInstance⟩
  have : IsProper V.obj.hom := inferInstanceAs (IsProper Z.hom)
  have : SmoothOfRelativeDimension d V.obj.hom :=
    inferInstanceAs (SmoothOfRelativeDimension d Z.hom)
  -- transported along `V.obj = Z`, so that the kernel does not unfold both structure sheaves
  have key : ∀ W : Over (Spec (CommRingCat.of K)), W = Z →
      Module.finrank K (Abelian.Ext (structureModule W) (structureModule W) a) =
        Module.finrank K (Abelian.Ext (structureModule W) (structureModule W) b) →
      Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) a) =
        Module.finrank K (Abelian.Ext (structureModule Z) (structureModule Z) b) := by
    rintro W rfl hW
    exact hW
  exact key V.obj rfl
    (finrank_ext_symm_of_hasTrace V d (traceOperations.hasTrace_of_isProper V d) hab)

/-- The de Rham cohomology of a smooth proper scheme of pure dimension `d` over a field of
characteristic zero has equal ranks in degrees with sum `2 d`. -/
theorem finrank_ext_symm {k : Type u} [Field k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    [IsProper X.hom] {i j : ℕ} (h : i + j = 2 * d) :
    Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) i) =
      Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) j) := by
  -- the extension stays a variable, so that all its structure is that of one `Field` instance
  suffices key : ∀ (L : Type u) [Field L] [CharZero L] [IsAlgClosed L] [Algebra k L],
      Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) i) =
        Module.finrank k (Abelian.Ext (structureModule X) (structureModule X) j) from
    key (AlgebraicClosure k)
  intro L _ _ _ _
  have := fun Z : Over (Spec (CommRingCat.of L)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf Z))
  exact DeRham.finrank_ext_symm_of_extension (K := L) d
    (fun Z _ _ _ _ hab => finrank_ext_symm_of_isAlgClosed Z d hab) h

end SatakeTheory

end
