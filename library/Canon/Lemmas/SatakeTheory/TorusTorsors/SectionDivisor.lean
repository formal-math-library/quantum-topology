import Canon.Lemmas.ClassicalLanglands.CurveBridge.MapOrder
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameOrders

/-!
# The divisor of a rational section of a torsor of a split torus

## Main definition

* `LanglandsStatement.curvePointEquiv`: the points of a curve over the ground field are its closed
  points.

## Main results

* `LanglandsStatement.infinite_curvePoint`, `LanglandsStatement.finite_setOf_curvePoint_notMem`
* `LanglandsStatement.hasLineFrames_associatedBundle`: the lines of a torsor have frames.
* `LanglandsStatement.exists_divisor_sectionFrame`: the orders of the frames of a rational section
  are a divisor with values in the cocharacters.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.Scheme.Modules AlgebraicSet ClassicalLanglands
open CurveBridge
open scoped MonObj

namespace LanglandsStatement

section Points

variable {k : Type u} [Field k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- The points of a curve over the ground field are its closed points. -/
def curvePointEquiv : (testScheme (.of k k) ⟶ X) ≃ closedPoints X.left where
  toFun p := pointEquivClosedPoint X.hom ⟨p.left, SatakeTheory.PointFibre.pointMap_hom p⟩
  invFun x := Over.homMk (pointOfClosedPoint X.hom x.1 x.2)
    ((pointOfClosedPoint_comp X.hom x.1 x.2).trans SatakeTheory.PointFibre.testScheme_hom_self.symm)
  left_inv p := Over.OverMorphism.ext (congrArg Subtype.val
    ((pointEquivClosedPoint X.hom).symm_apply_apply
      ⟨p.left, SatakeTheory.PointFibre.pointMap_hom p⟩))
  right_inv x := Subtype.ext (pointOfClosedPoint_apply X.hom x.1 x.2 _)

variable {X} in
theorem coe_curvePointEquiv (p : testScheme (.of k k) ⟶ X) :
    (curvePointEquiv X p : X.left) = p.left (IsLocalRing.closedPoint k) :=
  rfl

/-- A curve has infinitely many points. -/
theorem infinite_curvePoint : Infinite (testScheme (.of k k) ⟶ X) := by
  have := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have := CurveField.infinite_place (k := k) (K := X.left.functionField)
  exact .of_injective _ ((placeEquiv X.hom).symm.trans (curvePointEquiv X).symm).injective

variable {X} in
/-- Finitely many points are outside of an open subset. -/
theorem finite_setOf_curvePoint_notMem (U : X.left.Opens) [Nonempty U] :
    {p : testScheme (.of k k) ⟶ X | p.left (IsLocalRing.closedPoint k) ∉ U}.Finite := by
  have := CurveBridge.isIntegral X.hom
  exact ((finite_compl_of_nonempty X.hom U (Set.nonempty_coe_sort.1 ‹_›)).preimage
    (Subtype.val_injective.comp (curvePointEquiv X).injective).injOn).subset
      fun p hp ↦ ⟨trivial, hp⟩

end Points

/-- The lines of a torsor have frames. -/
theorem hasLineFrames_associatedBundle {k : Type u} [Field k] {M : Type u} [AddCommGroup M]
    [Module.Free ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsLocallyNoetherian X.left]
    (F : SchemeTorsor (scheme k M) X) (χ : M) :
    HasLineFrames (F.associatedBundle (FDComod.character k χ)) := fun x ↦
  have ⟨U, hx, _, he⟩ := exists_local_sections F x
  ⟨U, hx, _, isFrame_single_of_isTrivializingSection (isTrivializingSection_sectionFrame F he χ)⟩

/-- **The divisor of a rational section** of a torsor of a split torus. -/
theorem exists_divisor_sectionFrame {k : Type u} [Field k] [IsAlgClosed k] {M : Type u}
    [AddCommGroup M] [Module.Free ℤ M] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] [IsIntegral X.left] [IsLocallyNoetherian X.left]
    (F : SchemeTorsor (scheme k M) X) {U : X.left.Opens} [Nonempty U] {σ : openOver U ⟶ F.tot}
    (hσ : σ ≫ F.proj = openι U) : ∃ D : (testScheme (.of k k) ⟶ X) →₀ (M →+ ℤ),
      (∀ p χ, (F.associatedBundle (FDComod.character k χ)).orderAt (sectionFrame F hσ χ)
        (p.left (IsLocalRing.closedPoint k)) = D p χ) ∧
      ∀ p, p.left (IsLocalRing.closedPoint k) ∈ U → D p = 0 := by
  have hdvr (p : testScheme (.of k k) ⟶ X) : IsDiscreteValuationRing
      (X.left.presheaf.stalk (p.left (IsLocalRing.closedPoint k))) :=
    isDiscreteValuationRing_stalk X.hom (curvePointEquiv X p).2
  let l (p : testScheme (.of k k) ⟶ X) : M →+ ℤ :=
    trivialisedOrder (M := M) (U := U) (p.left (IsLocalRing.closedPoint k)) ⟨F, σ, hσ⟩
  have h0 (p) (hp : p.left (IsLocalRing.closedPoint k) ∈ U) : l p = 0 :=
    AddMonoidHom.ext fun χ ↦ (orderAt_sectionFrame F hσ _ χ).symm.trans
      (orderAt_eq_zero_of_isTrivializingSection (hasLineFrames_associatedBundle F χ)
        (isTrivializingSection_sectionFrame F hσ χ) hp)
  exact ⟨Finsupp.ofSupportFinite l ((finite_setOf_curvePoint_notMem U).subset
    fun p hp hpU ↦ hp (h0 _ hpU)), fun p χ ↦ orderAt_sectionFrame F hσ _ χ, h0⟩

end LanglandsStatement
