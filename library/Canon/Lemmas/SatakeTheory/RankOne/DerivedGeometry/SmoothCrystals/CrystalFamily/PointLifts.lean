import Canon.Lemmas.AlgebraicGeometry.SmoothLifting
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.InfinitesimallyClose
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.ReductionPoints

/-!
# Lifts of points in reductions

A point of a smooth separated scheme in the reduction of an algebra of finite type lifts to the
algebra. Two lifts, more generally two maps out of the spectrum of an algebra that agree on its
reduction, are infinitesimally close, so chosen lifts are natural up to infinitesimally close maps.

## Main definitions and results

* `DerivedGeometry.ReductionPoint.pointLift`, with `reduction_pointLift`: the chosen lift;
* `DerivedGeometry.ReductionPoint.pointLift_close`: its naturality.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeAlgebras)

variable {k : Type u} [Field k]

/-- The reduction of the spectrum of an algebra, as a map over the field. -/
abbrev reductionSpec (A : CommAlgCat.{u} k) :
    (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A)) ⟶
      (algSpec (CommRingCat.of k)).obj (op A) :=
  (algSpec (CommRingCat.of k)).map ((CommAlgCat.toReduction k).app A).op

/-- The reduction is surjective on points. -/
theorem surjective_reductionSpec (A : CommAlgCat.{u} k) : Surjective (reductionSpec A).left :=
  ⟨fun x => (range_comap_of_surjective _ ((CommAlgCat.toReduction k).app A).hom.toRingHom
    (Ideal.Quotient.mkₐ_surjective k (nilradical A))).ge fun _ ha =>
      have := x.2
      (nilradical_le_prime x.asIdeal) ((Ideal.Quotient.eq_zero_iff_mem).1 ha)⟩

/-- The reduction of a Noetherian algebra has nilpotent kernel. -/
theorem isNilpotent_ker_toReduction (A : CommAlgCat.{u} k) [IsNoetherianRing A] :
    IsNilpotent (RingHom.ker ((CommAlgCat.toReduction k).app A).hom.toRingHom) := by
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical A
  refine ⟨n, ?_⟩
  rw [← hn]
  congr 1
  exact Ideal.mk_ker

/-- Maps that agree on the reduction are infinitesimally close. -/
theorem infinitesimallyClose_of_reductionSpec {A : CommAlgCat.{u} k}
    {X : Over (Spec (CommRingCat.of k))} {a b : (algSpec (CommRingCat.of k)).obj (op A) ⟶ X}
    (h : reductionSpec A ≫ a = reductionSpec A ≫ b) : InfinitesimallyClose a.left b.left :=
  have := surjective_reductionSpec A
  InfinitesimallyClose.of_surjective (reductionSpec A).left (congrArg CommaMorphism.left h :)

namespace ReductionPoint

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom] [IsSeparated X.hom]

/-- Points in the reduction lift to the algebra. -/
theorem exists_pointLift (A : (finiteTypeAlgebras k).FullSubcategory)
    (y : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A.obj)) ⟶ X) :
    ∃ l : (algSpec (CommRingCat.of k)).obj (op A.obj) ⟶ X, reductionSpec A.obj ≫ l = y := by
  have : Algebra.FiniteType k A.obj := A.2
  have : IsNoetherianRing A.obj := Algebra.FiniteType.isNoetherianRing k A.obj
  obtain ⟨l, hl, hl'⟩ := Smooth.exists_lift_of_surjective X.hom
    (CommRingCat.ofHom ((CommAlgCat.toReduction k).app A.obj).hom.toRingHom)
    (Ideal.Quotient.mkₐ_surjective k (nilradical A.obj))
    (isNilpotent_ker_toReduction A.obj)
    y.left ((algSpec (CommRingCat.of k)).obj (op A.obj)).hom
    ((Over.w y).trans (Over.w (reductionSpec A.obj)).symm)
  exact ⟨Over.homMk l hl', Over.OverMorphism.ext hl⟩

/-- The chosen lift of a point in the reduction. -/
def pointLift (A : (finiteTypeAlgebras k).FullSubcategory)
    (y : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A.obj)) ⟶ X) :
    (algSpec (CommRingCat.of k)).obj (op A.obj) ⟶ X :=
  (exists_pointLift A y).choose

/-- The lift reduces to the point. -/
theorem reduction_pointLift (A : (finiteTypeAlgebras k).FullSubcategory)
    (y : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A.obj)) ⟶ X) :
    reductionSpec A.obj ≫ pointLift A y = y :=
  (exists_pointLift A y).choose_spec

/-- Chosen lifts are natural up to infinitesimally close maps. -/
theorem pointLift_close {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom]
    [IsSeparated Y.hom] (g : X ⟶ Y)
    {A B : (finiteTypeAlgebras k).FullSubcategory} (φ : A ⟶ B)
    {y : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj A.obj)) ⟶ Y}
    {y' : (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj B.obj)) ⟶ X}
    (h : (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map φ.hom).op ≫ y =
      y' ≫ g) :
    InfinitesimallyClose ((algSpec (CommRingCat.of k)).map φ.hom.op ≫ pointLift A y).left
      (pointLift B y' ≫ g).left := by
  refine infinitesimallyClose_of_reductionSpec ?_
  rw [← Category.assoc, ← Category.assoc (f := reductionSpec B.obj), reduction_pointLift, ← h,
    ← Functor.map_comp, ← op_comp,
    show φ.hom ≫ (CommAlgCat.toReduction k).app B.obj =
      (CommAlgCat.toReduction k).app A.obj ≫ (CommAlgCat.nilradicalReduction k).map φ.hom from
      (CommAlgCat.toReduction k).naturality _, op_comp, Functor.map_comp, Category.assoc,
    reduction_pointLift]

end ReductionPoint

end SatakeTheory.RankOne.DerivedGeometry

end
