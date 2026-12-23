import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.DerivedPointClass.Proofs.TrivialAlongPoint
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.GeneratorDetects

/-!
# The universal bundle at a point of the derived point

A map into the rigidified local systems with the value of the constant family at the ground field
pulls the universal bundle back to the trivial one over every point.  So along a derived point it
is the bundle of a class, and of a non-zero class if it is not trivial.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13; Ben-Zvi,
Francis and Nadler, Proposition 3.10.

## Main results

* `LanglandsSpectral.RK1.pullbackClass_universalBundle_point`: trivial over every point.
* `LanglandsSpectral.RK1.exists_class_universalBundle`: the class on a derived point.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open InfinityFoundations InfinityCat.SymmetricMonoidalInfinityCategory LanglandsStatement
  SatakeTheory.RankOne.LanglandsStatement LanglandsSpectral.RankOne
  SatakeTheory.RankOne.LanglandsSpectral.RankOne
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours

variable {k : Type u} [Field k] [CharZero k]

variable (k) in
/-- The resolution of the ground field is strongly initial. -/
theorem isStronglyInitial_resolvedPoint_ground :
    IsStronglyInitial (resolvedPoint (CommDGAlgCat.ofAlgebra k k)) := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨e, he⟩ := (areNaturallyEquivalent_resolvedPoints_toAnimated (k := k)).exists_edge
    (ComposableArrows.mk₀ (CommAlgCat.of k k))
  obtain ⟨I⟩ := he.nonempty_invStruct
  exact ((congrArg ((resolvedPoints k ≫ toAnimated k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl :
      ComposableArrows.mk₀ (CommAlgCat.of k k) = nerveEquiv.symm (CommAlgCat.of k k))).trans
    (resolvedPoints_app_vertex (CommAlgCat.of k k))).subst (motive := IsStronglyInitial)
      ((isStronglyInitial_ofAlgebraFunctor_self (isEquivalence_toAnimated k)).of_invStruct
        (e := I.inv) { inv := e, homInvId := I.invHomId, invHomId := I.homInvId })

variable {X : Over (Spec (CommRingCat.of k))} {Z O : Prestack k}
  {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj}
  {b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e}
  (hbk : ∀ s, SSet.mapπ₀ (overFibreMap b (resolvedPoint (CommDGAlgCat.ofAlgebra k k))) s =
    SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _))
  {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L)

include hbk hL in
/-- **Over every point the universal bundle is trivial.** -/
theorem pullbackClass_universalBundle_point (o : Prestack.point k ⟶ O) :
    pullbackClass (Prestack.prod.map
        (o ≫ (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z))
        (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) = 1 := by
  have := animatedAlgebras.quasicategory k
  have := (localSystems X Z).property.innerFibration
  refine Eq.trans ?_ (pullbackClass_constants_eq_one p e (Prestack.point k) hL)
  refine congrArg (fun φ : _ →* _ => φ _) (pullbackClass_prodMap_eq ?_)
  change AreNaturallyEquivalentOver _ (o.hom ≫ b ≫ pathFibreProduct.fst _ e).left _
  rw [← Category.assoc]
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (r := (localSystems X Z).obj.hom)
    (pathFibreProduct.fst (mappingFibration.evalSection (pointSection p) Z.obj) e).left
    (Over.w _) ?_
  obtain ⟨c, hc⟩ := exists_fibre_point (W := (Prestack.point k).obj)
    (u := resolvedPoint (CommDGAlgCat.ofAlgebra k k))
    (resolvedPoint (CommDGAlgCat.ofAlgebra k k)) rfl
  refine areNaturallyEquivalentOver_of_mapπ₀_eq (pathFibreProduct.leftFibrations_hom _ e
    (localSystems X Z).property (leftFibrations_id _) Z.property) (c := c)
    (hc.symm ▸ isStronglyInitial_resolvedPoint_ground k) ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine Eq.trans ?_ ((hbk (SSet.π₀.mk ((overFibreMap o.hom _).app _ c))).trans
    (congrArg SSet.π₀.mk (overFibreMap_toBase_comp_app (O := (Prestack.point k).obj)
      (rigidifiedUnit p e) c).symm))
  rw [SSet.mapπ₀_mk]
  exact congrArg SSet.π₀.mk
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pathFibreProduct.overFibreMap_comp_eq _ _) _)
        c)

include hbk hL in
/-- **The bundle of a non-trivial map along a derived point is that of a non-zero class.** -/
theorem exists_class_universalBundle [SSet.Quasicategory (DGAlgebra k)]
    {hq : IsCoCartesianFamily (moduleFamilyProj k)} (D : DerivedPoint hq O)
    (hne : pullbackClass (Prestack.prod.map
        (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
        (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1) :
    ∃ (M : SSet.hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}))
      (δ : colourFromPoint hq D.base M ≅ D.baseTriangle.degree)
      (_ : letI := hasShift_hoSheaves (Prestack.point k);
        M ≅ (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
      (c : unitSheaf (schemeDeRham X) ⟶
        (hoPullback (Prestack.toPoint (schemeDeRham X))).obj M),
      letI := preadditive_hoSheaves (schemeDeRham X)
      c ≠ 0 ∧ D.IsBundleOfClass δ (Prestack.prod.fst O (schemeDeRham X))
        (Prestack.prod.snd O (schemeDeRham X)) c
        (pullbackClass (Prestack.prod.map
          (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
          (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) := by
  let := hasShift_hoSheaves (Prestack.point k)
  obtain ⟨δ⟩ := D.nonempty_colourFromPoint_iso_degree
    (L := (unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧) (Iso.refl _)
  obtain ⟨o, ho⟩ := D.exists_point_detecting
  obtain ⟨c, hc⟩ := D.exists_isBundleOfClass_of_pullback_eq_one δ (ho _ _ (show
      pullbackClass (Prestack.prod.lift (Prestack.toPoint (schemeDeRham X) ≫ o) (𝟙 _))
        (pullbackClass (Prestack.prod.map
          (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
          (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L))) = 1 by
    rw [Prestack.pullbackClass_pullbackClass,
      show Prestack.prod.lift (Prestack.toPoint (schemeDeRham X) ≫ o) (𝟙 _) ≫
          Prestack.prod.map (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) :
            O ⟶ localSystems X Z) (𝟙 (schemeDeRham X)) =
        Prestack.prod.lift (Prestack.toPoint (schemeDeRham X)) (𝟙 _) ≫
          Prestack.prod.map (o ≫ ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e))
            (𝟙 (schemeDeRham X)) by
        refine Prestack.prod.hom_ext ?_ ?_
        · rw [Category.assoc, Category.assoc, Prestack.prod.map_fst, Prestack.prod.map_fst,
            ← Category.assoc, Prestack.prod.lift_fst, ← Category.assoc (Prestack.prod.lift _ _),
            Prestack.prod.lift_fst, Category.assoc]
        · rw [Category.assoc, Category.assoc, Prestack.prod.map_snd, Prestack.prod.map_snd,
            ← Category.assoc, Prestack.prod.lift_snd, ← Category.assoc (Prestack.prod.lift _ _),
            Prestack.prod.lift_snd],
      ← Prestack.pullbackClass_pullbackClass,
      pullbackClass_universalBundle_point hbk hL o, map_one]))
  exact ⟨_, δ, Iso.refl _, c, fun h0 => hne (hc.eq_one_iff_prod.2 h0), hc⟩

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end
