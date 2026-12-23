import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.KernelFunctor
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.UnitAction

/-!
# Values of the kernel at the unit

Let `r` be a monoidal functor to the sheaves over one label on the tuples with a bundle for each
class of labels, with the structure sheaf as its value at the unit, and `S` one to the crystals on
the local Hecke spaces.  The product of the value of `r` at the unit with a value of the kernel is
that value.  At the unit in the first variable the kernel has the values of `S`, and the dual of `U`
in the first variable may be moved to the functor `r`.

## Main results

* `SatakeTheory.exists_iso_actionFunctor`: products of isomorphic values.
* `SatakeTheory.exists_iso_kernelFunctor_unit`: values of the kernel at the unit.
* `SatakeTheory.exists_iso_actionFunctor_kernelFunctor`: the dual moves to the first factor.
-/

universe u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H) {W : Prestack k} (τ : PointwiseTensor (moduleFamilyProj k))

/-- **Products by the action of isomorphic objects** are isomorphic. -/
theorem exists_iso_actionFunctor {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] {C' : Type u₃} [Category.{v₃} C']
    [MonoidalCategory C'] {D' : Type u₄} [Category.{v₄} D'] [MonoidalCategory D']
    {F : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
    {G : OneLabelFunctor D (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}
    {F' : OneLabelFunctor C' (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
    {G' : OneLabelFunctor D' (indexFunctor (middleSheaves.proj k H (spectralSpace X W)))}
    {V : C × D} {V' : C' × D'} (e₁ : F.toFunctor.obj V.1 ≅ F'.toFunctor.obj V'.1)
    (h₁ : (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) e₁.hom)
    (e₂ : G.toFunctor.obj V.2 ≅ G'.toFunctor.obj V'.2)
    (h₂ : (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      e₂.hom) :
    ∃ i : (actionFunctor hH W τ F G).toFunctor.obj V ≅
        (actionFunctor hH W τ F' G').toFunctor.obj V',
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
        i.hom := by
  have := quasicategory_middleSheaves (X := X) hH W
  have := quasicategory_actionPairs (X := X) hH W
  have h := isPullbackFunctor_fibreProduct (spaceSheaves.proj (spectralSpace X W))
    (middleSheaves.proj k H (spectralSpace X W))
  obtain ⟨i, hi⟩ := PairOver.exists_iso h (OneLabelFunctor.prodObj h F G V)
    (OneLabelFunctor.prodObj h F' G' V') h₁ h₂
  let Θ := mapHomotopyCategory ((truncation 2).map (spaceAction (spectralSpace X W) H τ))
  refine ⟨Θ.mapIso i, ?_⟩
  have : (Θ ⋙ indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
      i.hom := by
    rwa [mapHomotopyCategory_comp_indexFunctor, spaceAction_proj,
      ← mapHomotopyCategory_comp_indexFunctor]
  exact isHomLift_map_of_comp Θ _ _ i.hom

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  [RightRigidCategory C] {S : OneLabelFunctor C (indexFunctor (sheafFamily.proj
    (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X)))}
  {r : OneLabelFunctor C (indexFunctor (spaceSheaves.proj (spectralSpace X W)))}
  (hr : ∀ {V : C}, (V ≅ 𝟙_ C) → ∃ O, IsStructureSheaf O ∧
    ∃ e : r.toFunctor.obj V ≅ HomotopyCategory.mk O,
      (indexFunctor (spaceSheaves.proj (spectralSpace X W))).IsHomLift (𝟙 (steps 1)) e.hom)

include hr

/-- **At the unit** in the first variable the kernel has the values of the second functor. -/
theorem exists_iso_kernelFunctor_unit (V : C) :
    ∃ i : (middleFunctor hH W S).toFunctor.obj V ≅
        (kernelFunctor hH W S τ r).toFunctor.obj (op (𝟙_ C), V),
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
        i.hom := by
  obtain ⟨O, hO, e, he⟩ := hr (dualUnitIso C).symm
  obtain ⟨i, hi⟩ := hO.exists_iso_actionFunctor hH τ
    (F := r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor C))
    (G := middleFunctor hH W S) (V := (op (𝟙_ C), V)) e he
  exact ⟨i.symm, IsHomLift.lift_id_inv _ _ i⟩

/-- **The dual moves to the first factor** of the products with the kernel. -/
theorem exists_iso_actionFunctor_kernelFunctor (U U' : C) [ExactPairing U' U] :
    ∃ θ : (actionFunctor hH W τ r (kernelFunctor hH W S τ r)).toFunctor.obj
          (𝟙_ C, (op U', 𝟙_ C)) ≅
        (actionFunctor hH W τ r (kernelFunctor hH W S τ r)).toFunctor.obj (U, (op (𝟙_ C), 𝟙_ C)),
      (indexFunctor (middleSheaves.proj k H (spectralSpace X W))).IsHomLift (𝟙 (steps 1))
        θ.hom := by
  obtain ⟨O, hO, e, he⟩ := hr (Iso.refl _)
  obtain ⟨i, hi⟩ := hO.exists_iso_actionFunctor hH τ (F := r) (G := kernelFunctor hH W S τ r)
    (V := (𝟙_ C, (op U', 𝟙_ C))) e he
  obtain ⟨j, hj⟩ := exists_iso_kernelFunctor_unit hH τ (S := S) hr (𝟙_ C)
  let d : (opRightDualFunctor C).obj (op U') ≅ U := rightDualIso (dualPairing (op U')) ‹_›
  obtain ⟨l, hl⟩ := exists_iso_actionFunctor hH τ
    (F := r.precomp (hasTuples_spectralSheaves X W) (opRightDualFunctor C))
    (G := middleFunctor hH W S) (F' := r) (G' := kernelFunctor hH W S τ r) (V := (op U', 𝟙_ C))
    (V' := (U, (op (𝟙_ C), 𝟙_ C))) (r.toFunctor.mapIso d) (r.isHomLift_map d.hom) j hj
  exact ⟨i ≪≫ l, isHomLift_comp hi hl (Category.comp_id _).symm⟩

end SatakeTheory
