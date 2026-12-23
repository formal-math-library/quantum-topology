import Canon.Lemmas.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.ConstantCovectors

/-!
# Charts of a curve around its points with values in fields

Points of a smooth integral scheme with values in fields have affine neighbourhoods with
coordinates.  For tuples of points with one label this gives charts of their stack.

## Main results

* `SatakeTheory.MainEquivalence.exists_chart_of_isField`: points of the scheme.
* `SatakeTheory.MainEquivalence.exists_chart_pointsStack`: tuples with one label.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.Transforms Opposite
open DerivedGeometry.SmoothCrystals (openPoint)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}

attribute [local instance] sectionsAlgebra in
/-- **Charts of a smooth integral scheme** around its points with values in fields. -/
theorem exists_chart_of_isField (d : ℕ) [SmoothOfRelativeDimension d X.hom] [IsIntegral X.left]
    {x : (schemePoints X).obj} (hx : IsField ((schemePoints X).p.obj x)) :
    ∃ (v : (schemePoints X).obj) (_ : (schemePoints X).HasInfinitesimalLifting v)
      (_ : Algebra.Smooth k ((schemePoints X).p.obj v)) (_ : IsDomain ((schemePoints X).p.obj v)),
      Nonempty (CoordinateSystem k ((schemePoints X).p.obj v) (Fin d)) ∧ Nonempty (v ⟶ x) := by
  obtain ⟨K, x⟩ := x
  change (algSpec (.of k)).obj (op K) ⟶ X at x
  change IsField K at hx
  have := SmoothOfRelativeDimension.smooth d X.hom
  let := hx.toField
  let z : PrimeSpectrum K := ⊥
  obtain ⟨V, -, hxV, hV, ⟨c⟩⟩ :=
    exists_coordinateChart_of_relativeDimension X d (U := ⊤) (x := x.left z) trivial
  let i := openPoint (X := X) hV
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  obtain ⟨g, hg⟩ := exists_hom_of_range_subset i x (by
    rintro _ ⟨z', rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum K) z' z]
    exact hV.range_fromSpec.symm ▸ hxV)
  have hs := smooth_sections (k := k) hV
  have : Nonempty V := ⟨⟨_, hxV⟩⟩
  have hd : IsDomain Γ(X.left, V) := inferInstance
  exact ⟨⟨_, i⟩, hasInfinitesimalLifting_of_isOpenImmersion i, hs, hd, ⟨c⟩,
    ⟨CategoryOfElements.homMk _ _ g hg⟩⟩

variable [Subsingleton ι] (i : ι)

include i in
/-- Tuples of one point lift along thickenings if the point does. -/
theorem hasInfinitesimalLifting_constLabel {w : (schemePoints X).obj}
    (hw : (schemePoints X).HasInfinitesimalLifting w) :
    (pointsStack X ι).HasInfinitesimalLifting ((constLabel X ι).obj w) := by
  intro t t₀ p hp hp' f
  obtain ⟨g, hg⟩ := hw ((evalLabel X ι i).map p) hp hp' ((evalLabel X ι i).map f)
  have h := congrArg Subtype.val hg
  exact ⟨CategoryOfElements.homMk _ _ g.1 (funext fun j =>
    g.2.trans (congrArg t.2 (Subsingleton.elim i j))), Subtype.ext h⟩

include i in
/-- **Charts of a curve with one label** around its points with values in fields. -/
theorem exists_chart_pointsStack (d : ℕ) [SmoothOfRelativeDimension d X.hom] [IsIntegral X.left]
    {x : (pointsStack X ι).obj} (hx : IsField ((pointsStack X ι).p.obj x)) :
    ∃ (v : (pointsStack X ι).obj) (_ : (pointsStack X ι).HasInfinitesimalLifting v)
      (_ : Algebra.Smooth k ((pointsStack X ι).p.obj v)) (_ : IsDomain ((pointsStack X ι).p.obj v)),
      Nonempty (CoordinateSystem k ((pointsStack X ι).p.obj v) (Fin d)) ∧ Nonempty (v ⟶ x) := by
  obtain ⟨v, hv, h₁, h₂, h₃, ⟨g⟩⟩ := exists_chart_of_isField d (x := (evalLabel X ι i).obj x) hx
  exact ⟨(constLabel X ι).obj v, hasInfinitesimalLifting_constLabel i hv, h₁, h₂, h₃,
    ⟨CategoryOfElements.homMk _ _ g.1 (funext fun j =>
      g.2.trans (congrArg x.2 (Subsingleton.elim i j)))⟩⟩

include i in
/-- Products with a curve have fibre products. -/
theorem hasFibreProducts_prod_pointsStack [IsSeparated X.hom] {G : ClassicalPrestack k}
    (hG : G.HasFibreProducts) : (G.prod (pointsStack X ι)).HasFibreProducts :=
  (isProduct_comp_evalLabel i (isProduct_prod G (pointsStack X ι))).hasFibreProducts hG
    (hasFibreProducts_schemePoints X)

end SatakeTheory.MainEquivalence

end
