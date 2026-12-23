import Canon.ClassicalLanglands.Picard.Prestack
import Canon.Lemmas.CategoryTheory.Bicategory.StrongTransPrecomp
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DModCoproduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OfPseudofunctorMap
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DetCohomology.Multiplicative.Curve
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Functor.DegreeIdempotents
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.StackSplit.DegreeStack

/-!
# D-modules on the Picard stack are families indexed by the degree

A line bundle on `X × Spec R` need not have one degree, but it has one on each part of a finite
decomposition of `Spec R` into clopens, and a line bundle over a non-empty base has at most one.
So although the Picard stack is not the coproduct of its parts of fixed degree on the points over
disconnected algebras, its D-modules are the families of D-modules on the parts.

## Main definitions

* `LanglandsStatement.RankOne.degreePiece X d`, the line bundles of degree `d` on the fibres.

## Main results

* `LanglandsStatement.RankOne.isEquivalence_piLift_dmodPullback_degreePiece`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
  ClassicalLanglands Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsStatement.RankOne

open SatakeTheory.RankOne

variable {k : CommRingCat.{u}} (X : Over (Spec k))

/-- The groupoids of line bundles of degree `d` on the `X_R`. -/
def degreePoints (d : ℤ) : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1} :=
  (algSpec k).rightOp.toPseudofunctor.comp (picardDegreeStack X d)

/-- The values are groupoids. -/
theorem isGroupoid_degreePoints (d : ℤ) (R : LocallyDiscrete (CommAlgCat.{u} k)) :
    IsGroupoid ((degreePoints X d).obj R) :=
  ⟨fun φ => @Functor.FullyFaithful.isIso_of_isIso_map _ _ _ _ _ (ObjectProperty.fullyFaithfulι _)
    _ _ φ
    ((isGroupoid_picardPoints X R).all_isIso φ.hom)⟩

/-- The part of degree `d` of the Picard stack. -/
def degreePiece (d : ℤ) : ClassicalPrestack k :=
  ClassicalPrestack.ofPseudofunctor (degreePoints X d) (isGroupoid_degreePoints X d)

/-- The inclusion of the part of degree `d`. -/
def degreePieceι (d : ℤ) :
    (degreePiece X d).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory :=
  ClassicalPrestack.ofPseudofunctorMap
    (Pseudofunctor.StrongTrans.compLeft (algSpec k).rightOp.toPseudofunctor
      (picardDegreeStackι X d))

variable {X}

/-- Having a fibre degree passes to the targets of morphisms. -/
theorem hasFibreDegree_of_hom {d : ℤ} {a b : (picardPrestack X).obj} (φ : a ⟶ b)
    (h : HasFibreDegree (X := X) (S := (algSpec k).obj (op a.base)) a.fiber.of.obj d) :
    HasFibreDegree (X := X) (S := (algSpec k).obj (op b.base)) b.fiber.of.obj d :=
  (h.pullback ((algSpec k).map φ.base.op)).of_iso ((ObjectProperty.ι _).mapIso φ.fiber.iso)

/-- The inclusion of the part of one degree is fully faithful. -/
theorem bijective_degreePieceι_map (d : ℤ) (z z' : (degreePiece X d).obj) :
    Function.Bijective ((degreePieceι X d).map :
      (z ⟶ z') → ((degreePieceι X d).obj z ⟶ (degreePieceι X d).obj z')) :=
  ClassicalPrestack.bijective_ofPseudofunctorMap_map _ z z' (ObjectProperty.fullyFaithfulι _)

/-- A point over a non-zero algebra has at most one degree. -/
theorem eq_of_hasFibreDegree {d d' : ℤ} {a : (picardPrestack X).obj} [Nontrivial a.base]
    (h : HasFibreDegree (X := X) (S := (algSpec k).obj (op a.base)) a.fiber.of.obj d)
    (h' : HasFibreDegree (X := X) (S := (algSpec k).obj (op a.base)) a.fiber.of.obj d') : d = d' :=
  HasFibreDegree.eq a.fiber.of.property
    (Classical.arbitrary (PrimeSpectrum a.base) : ((algSpec k).obj (op a.base)).left) h h'

/-- On a curve a point is of one degree on each part of a finite decomposition of the spectrum
into clopens. -/
theorem exists_degree_cover {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (a : (picardPrestack X).obj) :
    ∃ (n : ℕ) (e : Fin n → a.base), CompleteOrthogonalIdempotents e ∧
      ∀ (l : Fin n) (b : (picardPrestack X).obj) (φ : a ⟶ b), φ.base.hom (e l) = 1 →
        ∃ d z, Nonempty ((degreePieceι X d).obj z ⟶ b) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨n, e, d, he, hd⟩ := C.exists_degree_idempotents (R := a.base) a.fiber.of
  refine ⟨n, e, he, fun l b φ h => ⟨d l, ⟨b.base, ⟨b.fiber, ?_⟩⟩, ⟨𝟙 b⟩⟩⟩
  exact (hd l b.base φ.base.hom h).of_iso ((ObjectProperty.ι _).mapIso φ.fiber.iso)

/-- **D-modules on the Picard stack of a curve are the families of D-modules on its parts of
fixed degree.** -/
theorem isEquivalence_piLift_dmodPullback_degreePiece (k : Type u) [Field k] [IsAlgClosed k]
    [CharZero k] (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] :
    InfinityCat.IsEquivalence
      (Pi.lift fun d : ULift.{u + 1} ℤ =>
        ClassicalPrestack.dmodPullback (degreePieceι X d.down)) := by
  refine ClassicalPrestack.isEquivalence_piLift_dmodPullback _
    (fun d z z' _ _ => bijective_degreePieceι_map d.down z z')
    (fun d d' z z' _ hn ⟨φ⟩ => ULift.ext _ _ ?_) fun a _ => ?_
  · have : Nontrivial ((degreePieceι X d'.down).obj z').base := hn
    exact eq_of_hasFibreDegree (hasFibreDegree_of_hom φ z.fiber.property) z'.fiber.property
  · obtain ⟨n, e, he, hd⟩ := exists_degree_cover a
    refine ⟨n, e, he, fun l b φ _ h => ?_⟩
    obtain ⟨d, hb⟩ := hd l b φ h
    exact ⟨⟨d⟩, hb⟩

end SatakeTheory.RankOne.LanglandsStatement.RankOne

end
