import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.DirectImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily

/-!
# Restriction to an open on holonomic complexes

Along an open immersion `j` of smooth separated schemes of finite type over a field of
characteristic zero `j^!` is left adjoint to `j_*` on bounded complexes with holonomic cohomology,
and `j^! j_* ⟶ 1` is invertible.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.holOpenAdjunction`
* `ClassicalLanglands.ProperComparison.HolonomicPreservation.exists_holOpenAdjunction`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation

open _root_.ClassicalLanglands _root_.ClassicalLanglands.ProperComparison

open SatakePackage

section Lift

variable {C D : Type*} [Category* C] [Category* D] (A : ObjectProperty C) (B : ObjectProperty D)
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (hF : ∀ M : A.FullSubcategory, B ((A.ι ⋙ F).obj M))
  (hG : ∀ N : B.FullSubcategory, A ((B.ι ⋙ G).obj N))

/-- An adjunction restricts to full subcategories which its functors exchange. -/
private def liftAdjunction : B.lift (A.ι ⋙ F) hF ⊣ A.lift (B.ι ⋙ G) hG :=
  adj.restrictFullyFaithful A.fullyFaithfulι B.fullyFaithfulι (Iso.refl _) (Iso.refl _)

/-- If the counit is invertible, then so is that of the restricted adjunction. -/
private theorem isIso_counit_liftAdjunction [IsIso adj.counit] :
    IsIso (liftAdjunction A B adj hF hG).counit := by
  suffices ∀ N, IsIso ((liftAdjunction A B adj hF hG).counit.app N) from
    NatIso.isIso_of_isIso_app _
  intro N
  have : IsIso (B.ι.map ((liftAdjunction A B adj hF hG).counit.app N)) := by
    rw [liftAdjunction, Adjunction.map_restrictFullyFaithful_counit_app]
    infer_instance
  exact isIso_of_reflects_iso _ B.ι

end Lift

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (P : HolonomicPreservation.{w} k)

section

variable {X Y : SmoothVariety k} (j : X ⟶ Y) [IsOpenImmersion (toSchemeHom j)]

/-- **Along an open immersion `j^! ⊣ j_*` on holonomic complexes.** -/
def holOpenAdjunction : P.holPull j ⊣ P.holPush j :=
  haveI : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  haveI := X.property.2.2
  liftAdjunction (holonomicComplexes Y.obj) (holonomicComplexes X.obj)
    (shriekPullbackDirectImageAdjunction j.hom) _ _

/-- **`j^! j_* ⟶ 1` is invertible on holonomic complexes.** -/
instance isIso_counit_holOpenAdjunction : IsIso (P.holOpenAdjunction j).counit :=
  haveI : IsOpenImmersion j.hom.left := ‹IsOpenImmersion (toSchemeHom j)›
  haveI := X.property.2.2
  isIso_counit_liftAdjunction (holonomicComplexes Y.obj) (holonomicComplexes X.obj)
    (shriekPullbackDirectImageAdjunction j.hom) _ _

end

include P in
/-- Restriction to an open is left adjoint to the direct image, with invertible counit. -/
theorem exists_holOpenAdjunction (X : SmoothVariety k) (U : X.obj.left.Opens) :
    ∃ adj : P.holPull (openInclusion X U) ⊣ P.holPush (openInclusion X U), IsIso adj.counit :=
  haveI : IsOpenImmersion (toSchemeHom (openInclusion X U)) := inferInstanceAs (IsOpenImmersion U.ι)
  ⟨P.holOpenAdjunction _, inferInstance⟩

end SatakePackage.ClassicalLanglands.ProperComparison.HolonomicPreservation
