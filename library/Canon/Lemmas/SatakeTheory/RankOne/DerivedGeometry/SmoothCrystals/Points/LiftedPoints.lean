import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Sections
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.StandardModels
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.Restriction

/-!
# Points of finite type of a smooth affine scheme

Let `X` be the spectrum of a smooth algebra `R`.  A point of `X` in the reduction of an algebra
lifts to a point of `R`, so the classical points of `R` over algebras of finite type, with maps up
to nilpotents, are equivalent to the points in reductions of `X`.  D-modules on the de Rham
prestack of `X` are then the coCartesian sections over them, with the standard models.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.finiteTypePoints`;
* `DerivedGeometry.SmoothCrystals.ClassicalPoint.toReductionPoint`, an equivalence for smooth `R`;
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry.SmoothCrystals

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The classical points over algebras of finite type. -/
abbrev finiteTypePoints : ObjectProperty (ClassicalPoint k R) :=
  fun z => Algebra.FiniteType k z.alg

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.ClassicalPoint

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] {X : Over (Spec (CommRingCat.of k))}

/-- A point, in the reduction of its algebra. -/
def reduced (z : ClassicalPoint k R) :
    CommAlgCat.of k R ⟶ (CommAlgCat.nilradicalReduction k).obj z.alg :=
  CommAlgCat.ofHom ((Ideal.Quotient.mkₐ k (nilradical z.alg)).comp z.pt)

/-- A map of points is compatible in the reductions. -/
theorem reduced_comp {z w : ClassicalPoint k R} (g : z ⟶ w) :
    reduced z ≫ (CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom g.toAlgHom) =
      reduced w := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun r => ?_)
  exact Ideal.Quotient.eq.2 (mem_nilradical.2 (g.isNilpotent r))

variable (p : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ X)

/-- The point in the reduction of `X` of a point of `R`, along a map `p` from `Spec R`. -/
def toReductionPoint : (finiteTypePoints k R).FullSubcategory ⥤ ReductionPoint X where
  obj z := Functor.elementsMk _ ⟨z.obj.alg, z.property⟩
    ((algSpec (CommRingCat.of k)).map (reduced z.obj).op ≫ p)
  map {z w} g := ⟨ObjectProperty.homMk (CommAlgCat.ofHom g.hom.toAlgHom), by
    change (algSpec _).map ((CommAlgCat.nilradicalReduction k).map
      (CommAlgCat.ofHom g.hom.toAlgHom)).op ≫ (algSpec _).map (reduced z.obj).op ≫ p = _
    rw [← Category.assoc, ← Functor.map_comp, ← op_comp, reduced_comp]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The algebras of the points in the reductions are those of the points. -/
theorem nerveMap_toReductionPoint_forget [CharZero k] :
    nerveMap (toReductionPoint p) ≫ nerveMap (ReductionPoint.forget X) ≫ resolvedPoints k =
      nerveMap (finiteTypePoints k R).ι ≫ (PointModels.standard k R).pointAlgebras := by
  rfl

/-- **Over a smooth algebra, points of finite type are all points in the reductions.** -/
theorem isEquivalence_toReductionPoint [Algebra.Smooth k R] [IsIso p] :
    (toReductionPoint p).IsEquivalence where
  faithful := ⟨fun {z w} g g' h => InducedCategory.hom_ext (ClassicalPoint.hom_ext
    (congrArg (fun f => f.1.hom.hom) h))⟩
  full := ⟨fun {z w} f => by
    let φ := f.1.hom.hom
    have h : (algSpec (CommRingCat.of k)).map ((CommAlgCat.nilradicalReduction k).map
        f.1.hom).op ≫ (algSpec _).map (reduced z.obj).op ≫ p =
          (algSpec _).map (reduced w.obj).op ≫ p := f.2
    have h' := congrArg Quiver.Hom.unop
      ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
        (((algSpec _).map_comp _ _).trans ((cancel_mono p).1 ((Category.assoc _ _ _).trans h))))
    refine ⟨ObjectProperty.homMk ⟨φ, fun r => mem_nilradical.1 ?_⟩, Subtype.ext rfl⟩
    exact Ideal.Quotient.eq.1 (congrArg (fun e => e.hom r) h')⟩
  essSurj := ⟨fun x => by
    let A := x.1.obj
    have hA : Algebra.FiniteType k A := x.1.property
    obtain ⟨ψ, hψ⟩ := (algSpec.fullyFaithful (R := CommRingCat.of k)).map_bijective
      (op ((CommAlgCat.nilradicalReduction k).obj A)) (op (CommAlgCat.of k R)) |>.2 (x.2 ≫ inv p)
    obtain ⟨f, hf⟩ := exists_lift_reduced_point (k := k) (R := R) (A := A) ψ.unop.hom
    refine ⟨⟨⟨A, f⟩, hA⟩, ⟨eqToIso ?_⟩⟩
    refine congrArg (fun e => (⟨x.1, e⟩ : ReductionPoint X)) ?_
    change (algSpec _).map (reduced ⟨A, f⟩).op ≫ p = x.2
    rw [show (reduced ⟨A, f⟩).op = ψ from Quiver.Hom.unop_inj (CommAlgCat.hom_ext hf), hψ]
    exact (Category.assoc _ _ _).trans ((congrArg (x.2 ≫ ·) (IsIso.inv_hom_id p)).trans
      (Category.comp_id _))⟩

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.ClassicalPoint

end
