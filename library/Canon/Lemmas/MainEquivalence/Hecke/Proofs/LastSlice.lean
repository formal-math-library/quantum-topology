import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepChains
import Canon.Lemmas.MainEquivalence.Hecke.ModifiedBundles
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartSlice
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.EndPart
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LastRoot
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ProductSlice
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassLevel

/-!
# Chains with a given last bundle

Let one colour act.  The chains with a root of the last bundle alone, whose last bundle comes from a
given one over an algebra, are the modifications of this bundle at the point of the colour.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 1.4.

## Main definitions and results

* `SatakeTheory.MainEquivalence.lastSlice`: the chains.
* `SatakeTheory.MainEquivalence.lastModification`: their first bundle as a modification.
* `SatakeTheory.MainEquivalence.isModifications_lastSlice`: all modifications occur.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral LanglandsStatement
open ClassicalLanglands LanglandsStatement.ModuleOperation LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre
open SatakeTheory.OpenWindow

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} (h : Y ⟶ Z)
  (v : (rootedCurveFibre L (identityOperation Z)).obj)

/-- The chains with a root of the last bundle alone whose last bundle comes from a given one. -/
abbrev lastSlice : ClassicalPrestack k :=
  sliceTotal (lastChain L h) v

/-- Their first bundle as a modification of the given one. -/
abbrev lastStep : (lastSlice h v).toBasedCategory ⥤ᵇ
    (sliceTotal (curveTransport X (hopfGroup k H) (toEnd h))
      ((forgetCurveRoots L (identityOperation Z)).obj v)).toBasedCategory :=
  productSlice (curveTransport X (hopfGroup k H) (toEnd h))
    ((forgetCurveRoots L (identityOperation Z)).comp (BasedFunctor.id _)) v

variable {h v} {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

/-- The modification of a point. -/
def lastModification (y : (lastSlice h v).obj) :
    Modification ((lastSlice h v).p.obj y)
      (stepPoints (endNode h a) ((forgetCurveRoots L (identityOperation Z)).obj v))
      (stepBundle ((forgetCurveRoots L (identityOperation Z)).obj v)).torsor :=
  stepModification rfl (isLeastOverStart_endNode ha).start_le ((lastStep h v).obj y)

theorem isPush_lastModification {y z : (lastSlice h v).obj} (f : y ⟶ z) :
    Modification.IsPush ((lastSlice h v).p.map f).hom (lastModification ha y)
      (lastModification ha z) :=
  isPush_stepModification rfl (isLeastOverStart_endNode ha).start_le ((lastStep h v).map f)

/-- Points of a prestack with an invariant that determines those over one algebra. -/
theorem existsUnique_hom_of_invariant {W : ClassicalPrestack k}
    {F : CommAlgCat.{u} k ⥤ Type (u + 1)} {c : ∀ w : W.obj, F.obj (W.p.obj w)}
    (hc : ∀ {w w' : W.obj} (φ : w ⟶ w'), F.map (W.p.map φ) (c w) = c w')
    (hiso : ∀ {w w' : W.obj} (e : W.p.obj w = W.p.obj w'),
      F.map (eqToHom e) (c w) = c w' → ∃! φ : w ⟶ w', W.p.map φ = eqToHom e)
    {w w' : W.obj} (g : W.p.obj w ⟶ W.p.obj w') (h : F.map g (c w) = c w') :
    ∃! φ : w ⟶ w', W.p.map φ = g := by
  obtain ⟨w₁, l, hl⟩ := W.exists_lift w g
  have h₁ : W.p.obj w₁ = W.p.obj w' := IsHomLift.codomain_eq W.p g l
  have hg : W.p.map l ≫ eqToHom h₁ = g := by
    rw [IsHomLift.fac' W.p g l]
    simp
  obtain ⟨χ, hχ, hu⟩ := hiso h₁ (by rw [← hc l, ← Functor.map_comp_apply, hg, h])
  refine ⟨l ≫ χ, (W.p.map_comp _ _).trans ((congrArg (_ ≫ ·) hχ).trans hg), fun φ hφ => ?_⟩
  obtain ⟨χ', ⟨hχ', rfl⟩, -⟩ := W.existsUnique_factor l φ (eqToHom h₁) (hg.trans hφ.symm)
  exact congrArg (l ≫ ·) (hu _ hχ')

/-- The parameters of the modification are those of the point. -/
theorem lastParam (y : (lastSlice h v).obj) :
    (CommAlgCat.ofHom (lastModification ha y).map :
      (rootedCurveFibre L (identityOperation Z)).p.obj v ⟶ (lastSlice h v).p.obj y) =
      (rootedCurveFibre L (identityOperation Z)).p.map y.2 ≫
        eqToHom ((lastChain L h).w_obj y.1) := by
  let x := (lastStep h v).obj y
  have h₁ : CommAlgCat.ofHom (lastModification ha y).map = stepParam x := rfl
  refine h₁.trans ?_
  rw [stepParam, IsIso.comp_inv_eq]
  have h₂ : GlobalChain.Hom.map (stepTarget x).1 =
      (rootedCurveFibre L (identityOperation Z)).p.map y.2 ≫
        (curveFibre X (hopfGroup k H) (identityOperation Z)).p.map y.1.iso.inv :=
    (curveFibre X (hopfGroup k H) (identityOperation Z)).p.map_comp _ _
  have h₃ : (curveFibre X (hopfGroup k H) (identityOperation Z)).p.map y.1.iso.inv = eqToHom _ :=
    map_inv_eq_eqToHom _ y.1.iso (map_iso_hom y.1)
  rw [h₂, h₃, map_stepSource, Category.assoc]
  exact congrArg (_ ≫ ·) (eqToHom_trans _ _).symm

/-- The parameters of the modification are the point of the scheme under the point. -/
theorem valueAt_chartMap_lastChain (y : (lastSlice h v).obj) :
    ClassicalPrestack.valueAt (chartMap (lastChain L h) v) y =
      IsModifications.param (P := stepBundle ((forgetCurveRoots L (identityOperation Z)).obj v))
        (y := stepPoints (endNode h a) ((forgetCurveRoots L (identityOperation Z)).obj v))
        (lastModification ha) y := by
  have e : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (lastModification ha y).map :
      (rootedCurveFibre L (identityOperation Z)).p.obj v ⟶ (lastSlice h v).p.obj y).op =
        ClassicalPrestack.valueAt (chartMap (lastChain L h) v) y := by
    rw [lastParam]
    exact (valueAt_chartMap _ v y).symm
  exact e.symm

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {Y Z : HeckeActionOperad.{u + 1}} {h : Y ⟶ Z}
  {v : (rootedCurveFibre L (identityOperation Z)).obj}
  {a : Fin Y.points.index.card} (ha : actingInputs (mapOperation h) = {a})

/-- **Maps of points are the maps of algebras that push forward the modifications.** -/
theorem existsUnique_lastHom {y z : (lastSlice h v).obj}
    (g : (lastSlice h v).p.obj y ⟶ (lastSlice h v).p.obj z)
    (hg : Modification.IsPush g.hom (lastModification ha y) (lastModification ha z)) :
    ∃! f : y ⟶ z, (lastSlice h v).p.map f = g := by
  refine existsUnique_hom_of_invariant (W := lastSlice h v) (F := modificationClasses _ _)
    (c := fun y => Quotient.mk _ (lastModification ha y))
    (fun f => modificationClasses_map_mk_eq_iff.2 (isPush_lastModification ha f))
    (fun {y z} e he => ?_) g (modificationClasses_map_mk_eq_iff.2 hg)
  obtain ⟨ψ, hψ, hu⟩ := existsUnique_hom_of_isPush_stepModification (isNodeExtension_toEnd ha) rfl
    (isLeastOverStart_endNode ha).start_le ((lastStep h v).obj y) ((lastStep h v).obj z) e
    (modificationClasses_map_mk_eq_iff.1 he)
  obtain ⟨f, rfl⟩ := (bijective_map_productSlice y z).2 ψ
  exact ⟨f, hψ, fun f' hf' => (bijective_map_productSlice y z).1 (hu _ hf')⟩

/-- **Every modification is that of a point.** -/
theorem exists_lastModification {A : CommAlgCat.{u} k} (hA : IsReduced A)
    (M : Modification A (stepPoints (endNode h a)
      ((forgetCurveRoots L (identityOperation Z)).obj v))
        (stepBundle ((forgetCurveRoots L (identityOperation Z)).obj v)).torsor) :
    ∃ (y : (lastSlice h v).obj) (e : (lastSlice h v).p.obj y = A),
      Modification.IsPush (eqToHom e).hom (lastModification ha y) M := by
  obtain ⟨x, e, hx⟩ := exists_stepModification_of_chains (o := toEnd h) rfl
    (isLeastOverStart_endNode ha).start_le
    (fun b _ S s => exists_chain_over_node (isNodeExtension_toEnd ha)
      (isLeastOverStart_endNode ha) b S s) A hA M
  obtain ⟨y, rfl⟩ := exists_productSlice_eq x
  exact ⟨y, e, hx⟩

variable (h v) in
/-- **The chains with a given last bundle are the modifications of this bundle.** -/
theorem isModifications_lastSlice : IsModifications (lastSlice h v)
    (stepBundle ((forgetCurveRoots L (identityOperation Z)).obj v))
    (stepPoints (endNode h a) ((forgetCurveRoots L (identityOperation Z)).obj v))
    (lastModification ha) :=
  ⟨isPush_lastModification ha, existsUnique_lastHom ha, exists_lastModification ha⟩

end Curve

end SatakeTheory.MainEquivalence

end
