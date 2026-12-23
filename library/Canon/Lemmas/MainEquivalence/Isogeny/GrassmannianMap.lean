import Canon.LanglandsStatement.SatakeFunctor.GrassmannianValue
import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.MainEquivalence.Isogeny.RootedChains

/-!
# The Grassmannian along an isogeny

A homomorphism of groups with bijective differential takes a point of the Beilinson–Drinfeld
Grassmannian with a square root of its relative determinant to one for the second group: the bundles
are the induced ones and the image of the trivialisation trivialises the first of them.

## Main definitions

* `MainEquivalence.grassmannianPoint`: the functor of points.
* `MainEquivalence.grassmannianMap`: the morphism of prestacks.
* `MainEquivalence.grassmannianFibreMap`: the morphism of the fibres over a point of the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))} (n : ℕ)

section

variable [IsSmoothProjectiveCurve X.hom]

variable (X) in
/-- **Points of the Grassmannian along a map of groups.** -/
def grassmannianPoint : RootedGrassmannianPoint k H₁ X n ⥤ RootedGrassmannianPoint k H₂ X n where
  obj A :=
    { point := (rootedFunctor hφ X).obj A.point
      operation_eq := A.operation_eq
      frame := A.frame ≫ ((induced φ A.point.chain).along _).hom
      frame_proj := (Category.assoc _ _ _).trans
        ((congrArg (A.frame ≫ ·) (TorsorMapAlong.hom_proj _)).trans A.frame_proj) }
  map {A B} f :=
    { hom := (rootedFunctor hφ X).map f.hom
      operation_eq := f.operation_eq
      frame_eq := (Category.assoc _ _ _).trans
        ((congrArg (B.frame ≫ ·) (((CommSq.mk (InducedBundles.along_mapTorsor
          (induced φ A.point.chain) (induced φ B.point.chain) f.hom.chain _).symm).horiz_comp
            ⟨(induced φ A.point.chain).restrict_along _⟩).w).symm).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) f.frame_eq).trans
            (Category.assoc _ _ _)))) }
  map_id A := RootedGrassmannianPoint.Hom.ext ((rootedFunctor hφ X).map_id A.point)
  map_comp f g := RootedGrassmannianPoint.Hom.ext ((rootedFunctor hφ X).map_comp f.hom g.hom)

end

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)]
  [IsSmoothProjectiveCurve X.hom] (hH₂ : IsReductive k H₂)

/-- **The Grassmannian along a map of groups**, with square roots. -/
def grassmannianMap : (grassmannianGerbe k H₁ X n).toBasedCategory ⥤ᵇ
    (grassmannianGerbe k H₂ X n).toBasedCategory where
  toFunctor := ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ grassmannianPoint hφ X n)
    fun _ => LanglandsTheory.Grassmannian.hasBaseChanges_point hH₂ _
  w := rfl

variable (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The affine Grassmannian at a point of the curve along a map of groups, with square roots. -/
def grassmannianFibreMap : (grassmannianGerbeAt (H := H₁) x).toBasedCategory ⥤ᵇ
    (grassmannianGerbeAt (H := H₂) x).toBasedCategory where
  toFunctor := ObjectProperty.lift _
    ((RootedGrassmannianPoint.IsAt x).ι ⋙ (grassmannianMap hφ 0 hH₂).toFunctor) fun A => A.property
  w := rfl

/-- The maps of the fibres are restrictions of the map of the Grassmannians. -/
theorem grassmannianFibreMap_comp_inclusion :
    (grassmannianFibreMap hφ hH₂ x).comp (grassmannianGerbeAt.inclusion x) =
      (grassmannianGerbeAt.inclusion x).comp (grassmannianMap hφ 0 hH₂) :=
  rfl

end MainEquivalence
