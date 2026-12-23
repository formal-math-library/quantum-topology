import Canon.Lemmas.DerivedGeometry.DG.UnaryPartCancel
import Canon.Lemmas.DerivedGeometry.DGModule.UnaryQuasiIso
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.FibreFamily
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DGModule.Proofs.TransformationFamilies
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# The semifree replacements of the fibres are the resolved comparison

Where the semifree resolution of a complex gives a quasi-isomorphism of fibres, both the resolved
comparison and the semifree replacement of the fibre receive a quasi-isomorphism from one tuple,
naturally and over the identity of the models, so their families of modules are equivalent.

## Main results

* `DerivedGeometry.SmoothCrystals.isQuasiIso_replacedToFibres`;
* `DerivedGeometry.SmoothCrystals.areNaturallyEquivalentOver_fibreFamily`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

noncomputable section

open CategoryTheory InfinityCat DerivedGeometry.Koszul
open DerivedGeometry.ModuleTuple (fibre_id)

namespace SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

open _root_.DerivedGeometry _root_.DerivedGeometry.SmoothCrystals

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
  [∀ n, Module.Finite R (PrincipalParts k R n)] [∀ n, Module.Projective R (PrincipalParts k R n)]

attribute [local instance] functionsModule

variable (p : ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)

/-- A quasi-isomorphism of semifree tuples over one algebra gives an invertible edge. -/
theorem isInvertibleEdge_edge_of_isQuasiIso {A : {A : CommDGAlgCat.{u} k // IsSemifree A}}
    {X Y : SemifreeOperators A.1}
    (f : @Quiver.Hom (SemifreeTuples k) _ X.toTuple Y.toTuple) (hA : f.hom.algHom = 𝟙 A.1)
    (hf : ModuleTuple.IsQuasiIso f.hom) :
    (moduleFamily k).IsInvertibleEdge (SemifreeTuples.edge f) :=
  SemifreeTuples.isInvertibleEdge_edge (⟨f.hom, hA⟩ : X ⟶ Y) hf

/-- The map to the fibre over the model is a quasi-isomorphism. -/
theorem isQuasiIso_toRestrictedFibreApp [QuasiIso (fibreAugmentation p)] :
    ModuleTuple.IsQuasiIso (toRestrictedFibreApp p) := by
  have : IsIso (toRestrictedFibreApp p).indexHom := inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} 1)))
  exact ModuleTuple.isQuasiIso_of_maps_eq (R := ((resolvedPairs k R).obj p).alg.1)
    (toRestrictedFibreApp p) id (fun j => fibre_id j) (fun _ => toRestrictedFibreHom p)
    (fun _ => (DGModule.quasiIsomorphisms _).comp_mem _ _
      (DGModule.Resolution.isAcyclicSurjection_totalMap _).quasiIsomorphisms
      (DGModule.quasiIsomorphisms_restrictHom _ (DGModule.quasiIsomorphisms_ofComplexMap _)))
    fun _ _ => rfl

/-- The map to the replacement of the fibre is a quasi-isomorphism. -/
theorem isQuasiIso_replacedToFibres [QuasiIso (fibreAugmentation p)] :
    ModuleTuple.IsQuasiIso ((replacedToFibres k R).app p).hom := by
  let θ := toRestrictedFibreApp p
  let r := ModuleTuple.replacementMap k
  have hc : ModuleTuple.IsQuasiIso (r.app ((resolvedModules k R).obj p) ≫ θ) :=
    ModuleTuple.IsQuasiIso.comp (R := ((resolvedPairs k R).obj p).alg.1)
      (ModuleTuple.isQuasiIso_replacementMap _) (isQuasiIso_toRestrictedFibreApp p) rfl rfl
  rw [show r.app ((resolvedModules k R).obj p) ≫ θ = _ from (r.naturality θ).symm] at hc
  have hq := ModuleTuple.isQuasiIso_replacementMap
    (ModuleTuple.restrictObj (resolutionProjNat k) ((fibreTuple k R).obj p))
  refine ⟨inferInstanceAs (IsIso (𝟙 (FinPtd.of.{u} 1))), fun a j _ => ?_⟩
  obtain rfl : a = j := Subsingleton.elim (α := Fin 1) a j
  exact ModuleTuple.isQuasiIsoAt_of_comp (q := r.app _) (fibre_id (n := FinPtd.of.{u} 1) a)
    (fibre_id (n := FinPtd.of.{u} 1) a) (fibre_id (n := FinPtd.of.{u} 1) a) (hc.2 a a rfl)
    (hq.2 a a rfl)

variable {C : Type (u + 1)} [Category.{u} C]
  (F : C ⥤ ClassicalPoint k R × CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ)

/-- **The families of the fibres and of the resolved comparison agree** where the resolutions
give quasi-isomorphisms of fibres. -/
theorem areNaturallyEquivalentOver_fibreFamily
    (hF : ∀ c, QuasiIso (fibreAugmentation (F.obj c))) :
    AreNaturallyEquivalentOver (moduleFamilyProj k)
      (nerveMap (F ⋙ fibreTuple k R ⋙ ModuleTuple.toSemifreeTuples k) ≫ SemifreeTuples.toFamily k)
      (nerveMap F ≫ (PointModels.standard k R).resolvedComparison) := by
  have hq := isCoCartesianFibration_moduleFamilyProj (k := k)
  have h₁ := SemifreeTuples.areNaturallyEquivalentOver_toFamily
    (Functor.whiskerLeft F (replacedToFibres k R))
    (fun c => ⟨rfl, InducedCategory.hom_ext rfl⟩) (fun c => ⟨rfl, rfl⟩) fun c =>
      have := hF c
      isInvertibleEdge_edge_of_isQuasiIso
        (X := ⟨FinPtd.of 1, ((replacedPairs k R).obj (F.obj c)).obj⟩)
        (Y := ⟨FinPtd.of 1,
          ((fibreTuple k R ⋙ ModuleTuple.toSemifreeTuples k).obj (F.obj c)).obj⟩)
        ((replacedToFibres k R).app (F.obj c)) rfl (isQuasiIso_replacedToFibres _)
  have h₂ := SemifreeTuples.areNaturallyEquivalentOver_toFamily
    (Functor.whiskerLeft F (replacedToResolved k R))
    (fun c => ⟨rfl, InducedCategory.hom_ext rfl⟩) (fun c => ⟨rfl, rfl⟩) fun c =>
      isInvertibleEdge_edge_of_isQuasiIso
        (X := ⟨FinPtd.of 1, ((replacedPairs k R).obj (F.obj c)).obj⟩)
        (Y := ⟨FinPtd.of 1, fun _ => ((resolvedPairs k R).obj (F.obj c)).module⟩)
        ((replacedToResolved k R).app (F.obj c)) rfl (ModuleTuple.isQuasiIso_replacementMap _)
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₁) h₂

end SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals

end
