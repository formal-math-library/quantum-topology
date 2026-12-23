import Canon.Lemmas.ClassicalLanglands.DeRham.FormsDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenClassicalPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts

/-!
# Charts of a smooth scheme at a rational point

A rational point of a smooth scheme has an affine neighbourhood with coordinates that vanish at this
point only.

## Main result

* `SatakeTheory.Transforms.exists_chart_rationalPoint`
-/

noncomputable section

universe u

open CategoryTheory ClassicalLanglands DerivedGeometry DerivedGeometry.ClassicalPrestack Opposite
open AlgebraicGeometry hiding Smooth
open DerivedGeometry.SmoothCrystals (openPoint)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {C : Over (Spec (.of k))} (d : ℕ)
  [SmoothOfRelativeDimension d C.hom]

attribute [local instance] sectionsAlgebra

/-- **Charts of a smooth scheme at a rational point**: the coordinates generate its ideal. -/
theorem exists_chart_rationalPoint (x : (algSpec (.of k)).obj (op (.of k k)) ⟶ C) :
    ∃ (v : (schemePoints C).obj) (_ : (schemePoints C).HasInfinitesimalLifting v)
      (_ : Algebra.Smooth k ((schemePoints C).p.obj v))
      (t : CoordinateSystem k ((schemePoints C).p.obj v) (Fin d))
      (e : v ⟶ (⟨.of k k, x⟩ : (schemePoints C).obj)),
        RingHom.ker ((schemePoints C).p.map e).hom = Ideal.span (Set.range t.coord) := by
  have := SmoothOfRelativeDimension.smooth d C.hom
  let z : PrimeSpectrum k := ⊥
  obtain ⟨V, -, hxV, hV, ⟨c⟩⟩ :=
    exists_coordinateChart_of_relativeDimension C d (U := ⊤) (x := x.left z) trivial
  let i := openPoint (X := C) hV
  have hi : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion hV.fromSpec)
  obtain ⟨ε, hε⟩ := exists_hom_of_range_subset i x (by
    rintro _ ⟨z', rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum k) z' z]
    exact hV.range_fromSpec.symm ▸ hxV)
  have := smooth_sections (k := k) hV
  have := Algebra.FiniteType.isNoetherianRing k Γ(C.left, V)
  let t := c.translate fun i => ε.hom (c.coord i)
  have ht (i) : ε.hom (t.coord i) = 0 := (map_sub ε.hom _ _).trans (sub_eq_zero.2 (by simp))
  obtain ⟨g, hg, h⟩ := t.exists_mul_mem_span ε.hom ht
  have hu : IsUnit (ε.hom g) := hg ▸ isUnit_one
  let ε' : Localization.Away g →ₐ[k] k := IsLocalization.Away.liftAlgHom g hu
  have hε' (a : Γ(C.left, V)) : ε' (algebraMap _ _ a) = ε.hom a :=
    IsLocalization.Away.lift_eq g hu a
  let j : (algSpec (.of k)).obj (op (.of k (Localization.Away g))) ⟶ C :=
    (algSpec (.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _)).op ≫ i
  have hj : IsOpenImmersion j.left := by
    have : IsOpenImmersion ((algSpec (.of k)).map (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k _ (Localization.Away g))).op).left :=
      IsOpenImmersion.of_isLocalization g
    rw [Over.comp_left]
    infer_instance
  have hs : Algebra.Smooth k (Localization.Away g) :=
    (smooth_iff_algSpec (.of k (Localization.Away g))).2 (by rw [← Over.w j]; infer_instance)
  have hk := t.ker_eq_span_localization ht h hε'
  have h₁ : CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _) ≫ CommAlgCat.ofHom ε' = ε :=
    CommAlgCat.hom_ext (AlgHom.ext hε')
  refine ⟨⟨_, j⟩, hasInfinitesimalLifting_of_isOpenImmersion j, hs, _,
    CategoryOfElements.homMk _ _ (CommAlgCat.ofHom ε') (Eq.trans ?_ hε), hk⟩
  rw [← h₁, op_comp, Functor.map_comp, Category.assoc]
  rfl

end SatakeTheory.Transforms

end
