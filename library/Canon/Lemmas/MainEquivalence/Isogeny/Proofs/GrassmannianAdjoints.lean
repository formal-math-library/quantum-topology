import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianDescent
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianEmbedding
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.GrassmannianSlices
import Canon.Lemmas.SatakeTheory.HeckeAssembly.Proofs.TargetBaseChange

/-!
# Universal left adjoints for the Grassmannians of an isogeny

An isogeny of reductive groups gives a map of the Beilinson–Drinfeld Grassmannians with square roots
that is a closed embedding on reduced points.  So pullback of crystals along it has a left adjoint
after all base changes, and so it has on the affine Grassmannians at a point of the curve.

## Main results

* `MainEquivalence.isUniversallyLeftAdjointable_grassmannianMap`
* `MainEquivalence.isUniversallyLeftAdjointable_grassmannianFibreMap`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsSpectral LanglandsTheory SatakeTheory
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProduct FiberProductPoint)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open SatakeTheory.MainEquivalence (isogenyHom)

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  (hφ : DetTransfer.{u, u + 1} φ) {X : Over (Spec (CommRingCat.of k))}
  [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H₂)] [IsSmoothProjectiveCurve X.hom]

section

variable (x : testScheme (CommAlgCat.of k k) ⟶ X) (hH₂ : IsReductive k H₂)

/-- The affine Grassmannian of the first group at a point of the curve maps to the 2-fibre product
of that of the second group and the Beilinson–Drinfeld Grassmannian of the first one. -/
def fibreToProduct : (grassmannianGerbeAt (H := H₁) x).toBasedCategory ⥤ᵇ
    (fiberProduct (grassmannianMap hφ 0 hH₂)
      ((grassmannianGerbeAt.inclusion (H := H₂) x).comp (BasedFunctor.id _))).toBasedCategory where
  obj A := ⟨A.obj, (grassmannianFibreMap hφ hH₂ x).obj A, Iso.refl _, IsHomLift.id rfl⟩
  map m := ⟨m.hom, (grassmannianFibreMap hφ hH₂ x).map m,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  map_id _ := FiberProductPoint.Hom.ext rfl ((grassmannianFibreMap hφ hH₂ x).toFunctor.map_id _)
  map_comp _ _ :=
    FiberProductPoint.Hom.ext rfl ((grassmannianFibreMap hφ hH₂ x).toFunctor.map_comp _ _)
  w := rfl

local instance : (fibreToProduct hφ x hH₂).toFunctor.Faithful where
  map_injective h := ObjectProperty.hom_ext _ (congrArg FiberProductPoint.Hom.fst h)

local instance : (fibreToProduct hφ x hH₂).toFunctor.Full where
  map_surjective m := ⟨ObjectProperty.homMk m.fst, FiberProductPoint.Hom.ext rfl
    (ObjectProperty.hom_ext _ ((Category.comp_id _).symm.trans (m.w.trans (Category.id_comp _))))⟩

/-- This map is an equivalence over every algebra. -/
theorem isEquivalence_fibreToProduct (R : CommAlgCat.{u} k) :
    (Functor.Fiber.inducedFunctor
      (ClassicalPrestack.fiberInclusion_comp_eq (fibreToProduct hφ x hH₂) R)).IsEquivalence := by
  refine BunPicard.isEquivalence_fibre_of_fullyFaithful _ (fun y => ?_) R
  let b : (grassmannianGerbeAt (H := H₁) x).obj := ⟨y.fst, (RootedGrassmannianPoint.IsAt.of_hom
    (B := (grassmannianMap hφ 0 hH₂).obj y.fst) y.iso.inv y.snd.property :)⟩
  exact ⟨b, ⟨𝟙 y.fst, ObjectProperty.homMk y.iso.hom, congrArg (· ≫ y.iso.hom)
    ((grassmannianMap hφ 0 hH₂).toFunctor.map_id y.fst)⟩,
      IsHomLift.of_fac' (fiberProduct _ _).p _ _ rfl rfl
        (((grassmannianGerbe k H₁ X 0).p.map_id _).trans
          ((Category.id_comp _).trans (Category.id_comp _)).symm)⟩

end

variable [ConnectedSpace (PrimeSpectrum H₁)]

/-- **Pullback of crystals along the map of the Grassmannians** of an integral map of groups has a
left adjoint, after all base changes. -/
theorem isUniversallyLeftAdjointable_grassmannianMap (hi : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) (n : ℕ) :
    IsUniversallyLeftAdjointable (deRhamMap (grassmannianMap (X := X) hφ n hH₂)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  refine isUniversallyLeftAdjointable_deRhamMap_of_slices _ fun x hx => ?_
  obtain ⟨a, m, ha, hm⟩ := exists_grassmannianPoint_descend hH₂ x.obj
  have : _root_.IsReduced x.obj.point.chain.algebra := hx
  have ha' : _root_.IsReduced a.point.chain.algebra := isReduced_of_injective _ hm
  exact ⟨⟨a, Grassmannian.hasBaseChanges_point hH₂ _⟩, ⟨ObjectProperty.homMk m⟩,
    (hasClosedSlice_grassmannianMap hφ hH₁ hH₂ _ ha ha').isUniversallyLeftAdjointable_sliceMap
      (bijective_grassmannianMap_map hφ hi hH₁ hH₂ n) ha ha'⟩

/-- **The same for the affine Grassmannians** at a point of the curve. -/
theorem isUniversallyLeftAdjointable_grassmannianFibreMap
    (x : testScheme (CommAlgCat.of k k) ⟶ X) (hi : IsIntegralHom (isogenyHom φ).left)
    (hH₁ : IsReductive k H₁) (hH₂ : IsReductive k H₂) :
    IsUniversallyLeftAdjointable (deRhamMap (grassmannianFibreMap hφ hH₂ x)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have : SSet.Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  exact isUniversallyLeftAdjointable_deRhamMap_of_square
    (isUniversallyLeftAdjointable_grassmannianMap hφ hi hH₁ hH₂ 0) (fibreToProduct hφ x hH₂) rfl
      fun R _ => isEquivalence_fibreToProduct hφ x hH₂ R

end MainEquivalence

end
