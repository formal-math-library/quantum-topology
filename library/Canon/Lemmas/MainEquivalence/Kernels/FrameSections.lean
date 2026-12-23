import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscSections
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscFunction
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian
import Canon.MainEquivalence.DiscFrame

/-!
# Frames on the disc of power series as sections over the disc at a point

A uniformiser at a rational point identifies the disc at the point with that of power series.  So
frames of a bundle on the latter are sections over the former.

## Main definitions

* `SatakeTheory.MainEquivalence.seriesDisc`: the identification of the discs.
* `SatakeTheory.MainEquivalence.DiscFrame.discSection`: the section of a frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands
  LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor SatakeTheory.PointFibre
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)

variable (x) in
/-- The disc at a rational point has one point. -/
@[reducible] def uniqueDiscAt (R : CommAlgCat.{u} k) : Unique {p // p ∈ (discAt x R).points} :=
  ⟨⟨⟨constPoint x R, Finset.mem_singleton_self _⟩⟩,
    fun p => Subtype.ext (Finset.mem_singleton.1 p.2)⟩

/-- The disc of power series, as the disc at a rational point. -/
def seriesDisc (R : CommAlgCat.{u} k) :
    discOver k R ⟶ testScheme (functionsFunctor.obj (discAt x R)) :=
  letI := uniqueDiscAt x R
  discChart (D := discAt x R) ht (testHom_ofId_comp R x) rfl

instance (R : CommAlgCat.{u} k) : IsIso (seriesDisc ht R) :=
  letI := uniqueDiscAt x R
  isIso_algHomEquivSpec (functionsEquiv (D := discAt x R) ht (testHom_ofId_comp R x) rfl)

/-- It lies over the curve. -/
theorem seriesDisc_comp {R : CommAlgCat.{u} k} {b}
    (hb : IsDiscToCurve (discAt x R) (𝟙 R) b) : seriesDisc ht R ≫ b = discMapOver ht R := by
  let := uniqueDiscAt x R
  obtain ⟨i, hi, rfl⟩ := exists_eq_toDisc_comp hb
  have h := discChart_toDisc (D := discAt x R) ht (testHom_ofId_comp R x) rfl
  rw [PuncturedDiscData.testHom_id, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  obtain rfl := hi.unique (isDiscInclusion_discInclusion (pointTuple (discAt x R)))
  exact h

variable {ht} {H : Type u} [CommRing H] [HopfAlgebra k H] {P : BunPoint X (hopfGroup k H)}

/-- **The section of a frame** over the disc at the point. -/
def DiscFrame.discSection (r : DiscFrame ht P) : DiscSection x P where
  hom := inv (seriesDisc ht P.algebra) ≫ r.hom
  isDiscToCurve := by
    obtain ⟨b, hb⟩ := exists_isDiscToCurve (discAt x P.algebra)
    refine (congrArg (IsDiscToCurve (discAt x P.algebra) (𝟙 P.algebra)) ?_).mpr hb
    exact (Category.assoc _ _ _).trans
      ((IsIso.inv_comp_eq _).2 (r.hom_proj.trans (seriesDisc_comp ht hb).symm))

end SatakeTheory.MainEquivalence

end
