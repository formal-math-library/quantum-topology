import Canon.Lemmas.LanglandsSpectral.RK1.InitialObjectUnique
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.PoincareOfModel
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.RigidifiedDeformations

/-!
# A class of the universal bundle detects the corepresenting point

Two maps from a left fibration corepresented by a point into one over the same base are
equivalent once their values at the point are in one component of the fibre.  So a map into the
rigidified local systems with the value of the constant family at the point pulls the universal
bundle back to the class of the constant family, which is trivial: a map with another class is
not the constant family at the corepresenting point.

See more: Gaitsgory–Raskin, Proof of the geometric Langlands conjecture I, p. 13.

## Main results

* `LanglandsSpectral.areNaturallyEquivalentOver_of_mapπ₀_eq`
* `LanglandsSpectral.pullbackClass_constants_eq_one`
* `LanglandsSpectral.mapπ₀_ne_sectionValue_of_pullbackClass_ne_one`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial Opposite DerivedGeometry
  SatakeTheory.RankOne.DerivedGeometry InfinityCat SatakeTheory.RankOne.InfinityCat
open LanglandsStatement SatakeTheory.RankOne.LanglandsStatement
open SatakeTheory.RankOne.DerivedGeometry.Prestack (sheafClass pullbackClass)
open SSet (overFibreMap leftFibrations)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

section Fibrations

variable {B : SSet.{u}} {O W : Over B}

/-- The constant map of a section has the value of the section at every point. -/
theorem overFibreMap_toBase_comp_app (ε : Over.mk (𝟙 B) ⟶ W) {v : B _⦋0⦌}
    (c : (pullback O.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌) :
    (overFibreMap ((Over.homMk O.hom : O ⟶ Over.mk (𝟙 B)) ≫ ε) v).app _ c =
      LanglandsSpectral.sectionValue ε v := by
  refine fibre_point_ext ?_
  rw [fst_app_overFibreMap, LanglandsSpectral.sectionValue, fst_app_overFibreMap,
    ← eq_identityFibrePoint ((overFibreMap (Over.homMk O.hom : O ⟶ Over.mk (𝟙 B)) v).app _ c),
    fst_app_overFibreMap]
  rfl

/-- **Maps out of a corepresented fibration are known at the corepresenting point.** -/
theorem areNaturallyEquivalentOver_of_mapπ₀_eq [SSet.Quasicategory B] (hW : leftFibrations W.hom)
    {v : B _⦋0⦌} {c : (pullback O.hom (SSet.const (X := Δ[0]) v)) _⦋0⦌}
    (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ O.left).app _ c)) {b b' : O ⟶ W}
    (h : SSet.mapπ₀ (overFibreMap b v) (SSet.π₀.mk c) =
      SSet.mapπ₀ (overFibreMap b' v) (SSet.π₀.mk c)) :
    AreNaturallyEquivalentOver W.hom b.left b'.left := by
  have := kanComplex_fibre_of_leftFibration hW v
  refine hW.areNaturallyEquivalentOver_of_vertex _
    (SSet.yonedaEquiv_symm_zero _ ▸ hc.leftAnodyne) ((Over.w b).trans (Over.w b').symm) ?_
  have hfst : ∀ f : O ⟶ W,
      SSet.yonedaEquiv.symm ((overFibreMap f v).app _ c) ≫ pullback.fst _ _ =
        SSet.const (f.left.app _ ((pullback.fst _ _ : _ ⟶ O.left).app _ c)) := fun f => by
    rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, fst_app_overFibreMap]
  rw [← hfst b, ← hfst b']
  refine areNaturallyEquivalentOver_of_π₀_eq hW v ?_
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h

end Fibrations

section Evaluation

variable {S : SSet.{u}} {N T W : Over S}

/-- Evaluation is natural in the target. -/
theorem uncurry_comp_postcomp {W' : Over S} (f : T ⟶ mappingFibration N W) (g : W ⟶ W') :
    mappingFibration.uncurry (f ≫ mappingFibration.postcomp N g) =
      mappingFibration.uncurry f ≫ g := by
  refine Over.OverMorphism.ext (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun q => ?_)
  let m : pullback T.hom N.hom ⟶ pullback (mappingFibration N W).hom N.hom :=
    pullback.lift (pullback.fst T.hom N.hom ≫ f.left) (pullback.snd T.hom N.hom)
      (by rw [Category.assoc, Over.w f, pullback.condition])
  let m' : pullback T.hom N.hom ⟶ pullback (mappingFibration N W').hom N.hom :=
    pullback.lift (pullback.fst T.hom N.hom ≫ (f ≫ mappingFibration.postcomp N g).left)
      (pullback.snd T.hom N.hom) (by rw [Category.assoc, Over.w, pullback.condition])
  change (mappingFibration.evalMap N W').app n (m'.app n q) =
    g.left.app n ((mappingFibration.evalMap N W).app n (m.app n q))
  let x := mappingFibration.pairLeft (m.app n q)
  have hl : mappingFibration.pairLeft (m'.app n q) = ⟨x.base, x.map ≫ g⟩ := by
    have h : m' ≫ pullback.fst _ _ =
        (m ≫ pullback.fst _ _) ≫ (mappingFibration.postcomp N g).left := by
      rw [pullback.lift_fst, pullback.lift_fst, Over.comp_left, Category.assoc]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) q
  have hr : mappingFibration.pairRight (m'.app n q) = mappingFibration.pairRight (m.app n q) := by
    have h : m' ≫ pullback.snd _ _ = m ≫ pullback.snd _ _ := by
      rw [pullback.lift_snd, pullback.lift_snd]
    exact congrArg SSet.yonedaEquiv.symm (ConcreteCategory.congr_hom (NatTrans.congr_app h n) q)
  refine (mappingFibration.evalSimplex_congr hl hr
    (h := mappingFibration.pairRight_hom (m'.app n q))
    (h' := mappingFibration.pairRight_hom (m.app n q))).trans ?_
  simp only [mappingFibration.evalSimplex]
  exact (congrArg SSet.yonedaEquiv (by simp only [Category.assoc]; rfl)).trans
    (SSet.yonedaEquiv_comp _ g.left)

/-- The constant families of a section are evaluated to its values. -/
theorem uncurry_constantsSection (g : Over.mk (𝟙 S) ⟶ W) :
    mappingFibration.uncurry ((Over.homMk T.hom : T ⟶ Over.mk (𝟙 S)) ≫
        mappingFibration.constantsSection N g) =
      Over.homMk (pullback.snd T.hom N.hom ≫ N.hom) ≫ g := by
  conv_lhs => rw [← Category.id_comp g, mappingFibration.constantsSection_comp,
    ← Category.assoc, uncurry_comp_postcomp]
  refine congrArg (· ≫ g) (Over.OverMorphism.ext ?_)
  exact (Category.comp_id _).symm.trans (Over.w _)

end Evaluation

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {Z : Prestack k}
  (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  (e : Over.mk (𝟙 (animatedAlgebras k : SSet.{u + 1})) ⟶ Z.obj)

attribute [local instance] DivisionRing.toRatAlgebra

/-- The constant family on `O`. -/
abbrev constantFamilyMap (O : Prestack k) : O ⟶ localSystems X Z :=
  ObjectProperty.homMk ((Over.homMk O.obj.hom ≫ rigidifiedUnit p e) ≫
    pathFibreProduct.fst (mappingFibration.evalSection (pointSection p) Z.obj) e)

/-- **The universal bundle is trivial on the constant family.** -/
theorem pullbackClass_constants_eq_one (O : Prestack k)
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L) :
    pullbackClass (Prestack.prod.map (constantFamilyMap p e O) (𝟙 (schemeDeRham X)))
      (sheafClass (universalBundle L)) = 1 := by
  have hmap : Prestack.prod.map (constantFamilyMap p e O) (𝟙 (schemeDeRham X)) ≫
      (ObjectProperty.homMk (universalLocalSystem X Z) :
        Prestack.prod (localSystems X Z) (schemeDeRham X) ⟶ Z) =
      Prestack.toPoint (Prestack.prod O (schemeDeRham X)) ≫
        (ObjectProperty.homMk e : Prestack.point k ⟶ Z) := by
    refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
    have h := congrArg CommaMorphism.left (uncurry_constantsSection (T := O.obj)
      (N := (schemeDeRham X).obj) e)
    refine Eq.trans ?_ h
    refine congrArg (· ≫ mappingFibration.evalMap (schemeDeRham X).obj Z.obj) ?_
    refine pullback.hom_ext ?_ ?_
    · erw [pullback.lift_fst, pullback.lift_fst]
      change _ ≫ Over.Hom.left ((Over.homMk O.obj.hom ≫ rigidifiedUnit p e) ≫
        pathFibreProduct.fst _ e) = _
      rw [Category.assoc, rigidifiedUnit, mappingFibration.constantsRigidSection,
        pathFibreProduct.ofPath_fst, Category.id_comp]
      rfl
    · erw [pullback.lift_snd, pullback.lift_snd]
      exact Category.comp_id _
  rw [universalBundle, ← Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_pullbackClass,
    hmap, ← Prestack.pullbackClass_pullbackClass, Prestack.pullbackClass_sheafClass _ L,
    Prestack.sheafClass_eq_iff.2 (Prestack.nonempty_iso_structureSheaf_point _ (hL.pullback _)),
    Prestack.sheafClass_structureSheaf, map_one]

/-- **A class other than one detects the corepresenting point.** -/
theorem mapπ₀_ne_sectionValue_of_pullbackClass_ne_one {O : Prestack k}
    (b : O.obj ⟶ pathFibreProduct (mappingFibration.evalSection (pointSection p) Z.obj) e)
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsLineBundle Z L)
    (hC : pullbackClass (Prestack.prod.map
        (ObjectProperty.homMk (b ≫ pathFibreProduct.fst _ e) : O ⟶ localSystems X Z)
        (𝟙 (schemeDeRham X))) (sheafClass (universalBundle L)) ≠ 1)
    {A : CommDGAlgCat.{u} k} (c : (algebraFibre O.obj A) _⦋0⦌)
    (hc : IsStronglyInitial ((pullback.fst _ _ : _ ⟶ O.obj.left).app _ c)) :
    SSet.mapπ₀ (overFibreMap b (resolvedPoint A)) (SSet.π₀.mk c) ≠
      SSet.π₀.mk (LanglandsSpectral.sectionValue (rigidifiedUnit p e) _) := by
  intro h
  have := animatedAlgebras.quasicategory k
  have := (localSystems X Z).property.innerFibration
  refine hC (Eq.trans ?_ (pullbackClass_constants_eq_one p e O hL))
  refine congrArg (fun φ : _ →* _ => φ _) (pullbackClass_prodMap_eq ?_)
  refine CatTransfer.areNaturallyEquivalentOver_comp_right (r := (localSystems X Z).obj.hom)
    (pathFibreProduct.fst (mappingFibration.evalSection (pointSection p) Z.obj) e).left
    (Over.w _) ?_
  refine areNaturallyEquivalentOver_of_mapπ₀_eq (pathFibreProduct.leftFibrations_hom _ e
    (localSystems X Z).property (leftFibrations_id _) Z.property) hc (h.trans ?_)
  exact congrArg SSet.π₀.mk (overFibreMap_toBase_comp_app (rigidifiedUnit p e) c).symm

end SatakeTheory.RankOne.LanglandsSpectral
