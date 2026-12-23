import Canon.Lemmas.MainEquivalence.Crystals.Proofs.InverseAtPoints
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.MainEquivalence.StackBundles.Proofs.FrameTower

/-!
# Compact crystals on prestacks of elements

Restriction of crystals to an open part keeps compact ones. The elements of a functor over a class
of points are a class of elements, and at an element the pullback of a crystal is the crystal at the
point under it. So compactness on a part of a prestack of elements may be seen at points of the
prestack, or on a greater part.

## Main results

* `SatakeTheory.MainEquivalence.factorsFiniteSums_restrictCrystals`: open parts.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_chartRestriction_elements`: points.
* `SatakeTheory.MainEquivalence.factorsFiniteSums_restrict_elements`: greater parts.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite SSet DerivedGeometry
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (underlyingPullback isStableCategory_qcoh isCocomplete_qcoh)
open LanglandsTheory.Kashiwara (CutOut)
open SatakeTheory.CoarseFunctor
open SatakeTheory.CoarseFunctor.Joint (chartRestriction)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- **Restriction to an open part** keeps compact crystals. -/
theorem factorsFiniteSums_restrictCrystals {U : ObjectProperty X.obj}
    (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b) {S : Set X.obj} (hS : CutOut X S {a | U a})
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : factorsFiniteSums.{u} _ M) :
    factorsFiniteSums.{u} _ ((restrictCrystals U hU).obj M) := by
  obtain ⟨R, adj, -, -, hR⟩ := exists_rightAdjoint_restrictCrystals hU hS
  have (Z : Prestack k) : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Z)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have := adj.rightAdjoint_preservesLimits
  have : R.Additive := Functor.additive_of_preserves_binary_products R
  exact Triangulated.factorsFiniteSums_obj adj hM

/-- **The pullback of a crystal to a prestack of elements**, restricted to a class of elements, is
compact at an element if the crystal is compact at the point under it. -/
theorem factorsFiniteSums_chartRestriction_elements {F : X.obj ⥤ Type u}
    {O : ObjectProperty (elementsPrestack X F).obj}
    (hO : ∀ {a b : (elementsPrestack X F).obj}, (a ⟶ b) → O a → O b)
    (z : (restrictPoints (elementsPrestack X F) O hO).obj)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : factorsFiniteSums.{u} _ ((chartRestriction ((elementsProj X F).obj z.obj)).obj M)) :
    factorsFiniteSums.{u} _ ((chartRestriction z).obj
      ((restrictCrystals O hO).obj ((pullbackCrystals (elementsProj X F)).obj M))) := by
  let Φ := (restrictPointsι (elementsPrestack X F) O hO).comp (elementsProj X F)
  let e := 𝟙 (pointSpec z)
  let e' : (algSpec (CommRingCat.of k)).obj (op (X.p.obj (Φ.obj z))) ⟶ pointSpec z := e
  have : IsIso e' := inferInstanceAs (IsIso e)
  have h : InfinityCat.AreNaturallyEquivalent
      (underlyingPullback (deRhamMap Φ) ≫ Frame.pointRestriction _ z)
      (Frame.pointRestriction X ((elementsProj X F).obj z.obj)) :=
    Frame.areNaturallyEquivalent_pointFunctor_comp Φ e e'
      ((Category.comp_id _).trans ((algSpec (CommRingCat.of k)).map_id _))
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh _) h
  have hΦ : underlyingPullback (deRhamMap Φ) = underlyingPullback (deRhamMap (elementsProj X F)) ≫
      underlyingPullback (deRhamMap (restrictPointsι (elementsPrestack X F) O hO)) :=
    LanglandsTheory.dmodPullback_comp_eq _ _
  rw [hΦ, StableHomotopy.map_comp (hD := isStableCategory_qcoh _),
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at i
  exact (factorsFiniteSums.{u} _).prop_of_iso (i.app M).symm hM

/-- **Compact crystals on elements over a part** are compact on those over an open part in it. -/
theorem factorsFiniteSums_restrict_elements {F : X.obj ⥤ Type u} {P U : ObjectProperty X.obj}
    (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) (hU : ∀ {a b : X.obj}, (a ⟶ b) → U a → U b)
    {S : Set X.obj} (hS : CutOut X S {a | U a}) (h : U ≤ P)
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hM : factorsFiniteSums.{u} _ ((pullbackCrystals
      (elementsProj (restrictPoints X P hP) (P.ι ⋙ F))).obj ((restrictCrystals P hP).obj M))) :
    factorsFiniteSums.{u} _ ((restrictCrystals (fun a => U ((elementsProj X F).obj a))
      fun f => hU ((elementsProj X F).map f)).obj
        ((pullbackCrystals (elementsProj X F)).obj M)) := by
  let T := elementsPrestack (restrictPoints X P hP) (P.ι ⋙ F)
  let O : ObjectProperty T.obj := fun a => U a.1.obj
  have hO {a b : T.obj} (f : a ⟶ b) : O a → O b := hU f.1.hom
  have hM' := factorsFiniteSums_restrictCrystals (U := O) hO (S := {a : T.obj | a.1.obj ∈ S})
    (fun a ha => by
      obtain ⟨t, ht⟩ := hS a.1.obj ha
      exact ⟨t, fun b φ hb => ht _ φ.1.hom hb⟩) hM
  let Θ : (restrictPoints (elementsPrestack X F) (fun a => U ((elementsProj X F).obj a))
      fun f => hU ((elementsProj X F).map f)).toBasedCategory ⥤ᵇ
        (restrictPoints T O hO).toBasedCategory :=
    { toFunctor :=
        { obj a := ⟨⟨⟨a.obj.1, h _ a.property⟩, a.obj.2⟩, a.property⟩
          map f := ⟨⟨⟨f.hom.1⟩, f.hom.2⟩⟩ }
      w := rfl }
  have := isEquivalence_pullback_of_surjective (Φ := Θ)
    (fun a b => ⟨fun f g h => ObjectProperty.hom_ext _ (CategoryOfElements.ext _ _ _
      (congrArg (fun f => f.hom.1.hom) h)), fun f => ⟨⟨⟨f.hom.1.hom, f.hom.2⟩⟩, rfl⟩⟩)
    fun a => ⟨⟨⟨a.obj.1.obj, a.obj.2⟩, a.property⟩, rfl⟩
  have e : restrictCrystals P hP ⋙
      pullbackCrystals (elementsProj (restrictPoints X P hP) (P.ι ⋙ F)) ⋙
      restrictCrystals O hO ⋙ pullbackCrystals Θ = pullbackCrystals (elementsProj X F) ⋙
        restrictCrystals (fun a => U ((elementsProj X F).obj a))
          fun f => hU ((elementsProj X F).map f) := by
    simp only [← StableHomotopy.map_comp, ← Prestack.underlyingPullback_comp]
    rfl
  have (Z : Prestack k) : HasCoproducts.{u} (StableHomotopy (isStableCategory_qcoh Z)) :=
    FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (isCocomplete_qcoh _)
  have : (pullbackCrystals Θ).asEquivalence.inverse.Additive :=
    Functor.additive_of_preserves_binary_products _
  exact (factorsFiniteSums.{u} _).prop_of_iso ((eqToIso e).app M)
    (Triangulated.factorsFiniteSums_obj (pullbackCrystals Θ).asEquivalence.toAdjunction hM')

end SatakeTheory.MainEquivalence

end
