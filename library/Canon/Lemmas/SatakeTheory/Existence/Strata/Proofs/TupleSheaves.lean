import Canon.Lemmas.LanglandsTheory.Sections.Fibres.SummandClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafTransport
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.ModuleObjectFibre
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Proofs.VertexRestriction

/-!
# Sheaves over a tuple of colours

Sheaves over a tuple of colours form a stable infinity-category, and its homotopy category is the
product of those of the sheaves on the points over the colours.

## Main results

* `SatakeTheory.isStableCategory_tupleFibre`
* `SatakeTheory.preservesSmallColimits_positionSheaf`, `SatakeTheory.isEquivalence_pi'_positionSheaf`
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.MarkedPair DerivedGeometry LanglandsStatement LanglandsSpectral
open SSet.Truncated (mapHomotopyCategory)
open LanglandsTheory.Sections (toParts toParts_bijective)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} (ω : W ⟶ nerve (Operation π))
  (β : W ⟶ DGAlgebra k) (σ₀ : ComposableArrows O 0)

/-- The sections of modules over a tuple are stable. -/
theorem isStableCategory_vertexSections :
    IsStableCategory (vertexSections ω β (moduleFamilyProj k) σ₀) := by
  have h : baseAt (fst _ (Δ[0] : SSet.{u + 1}) ≫ vertexBase ω β σ₀)
      (stdSimplex.obj₀Equiv.symm 0) =
        baseAt ((pullback.snd _ ω ≫ β) ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) := by
    rw [baseAt_fst, LanglandsTheory.vertexBase_eq, baseAt, lift_whiskerRight, Category.id_comp,
      comp_lift, Category.comp_id, SSet.comp_const]
  obtain ⟨G, hG⟩ := exists_restrict (q := moduleFamilyProj k) (𝟙 _)
    ((Category.id_comp _).trans h)
  have := isIso_of_restrict_id h hG
  exact isStableCategory_of_iso (asIso G).symm
    (LanglandsTheory.isStableCategory_fibre_sectionsOn (pullback.snd _ ω ≫ β))

/-- **Modules over a tuple are stable.** -/
theorem isStableCategory_tupleFibre
    [InnerFibration (correspondenceFamily.proj ω β (moduleFamilyProj k))] :
    IsStableCategory (tupleFibre ω β (moduleFamilyProj k) σ₀) := by
  have : Quasicategory (tupleFibre ω β (moduleFamilyProj k) σ₀) := quasicategory_fibre _ _
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have hs := isStableCategory_vertexSections ω β σ₀
  have := hs.quasicategory
  exact isStableCategory_of_isEquivalence (LanglandsTheory.LevelFibre.isEquivalence_toFibre ω β
    (moduleFamilyProj k) σ₀ (isCoCartesianFibration_moduleFamilyProj k))
      hs

end

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  (hV : leftFibrations (lift ω a)) (Y : FactorisationOperad.{u + 1})

/-- The sheaf at a colour preserves small colimits. -/
theorem preservesSmallColimits_positionSheaf (i : Fin Y.index.card) :
    SSet.PreservesSmallColimits.{u} (positionSheaf hV (.mk₀ Y) i) := by
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have := (isStableCategory_vertexSections (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (ComposableArrows.mk₀ Y)).quasicategory
  have := (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)).quasicategory
  have := quasicategory_dgAlgebra k
  have := quasicategory_sectionsOver hp.1 (LanglandsTheory.Sections.positionBase
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (ComposableArrows.mk₀ Y) i)
  exact PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_restriction_vertexBase _ _ _ _ _)
    (InfinityCat.isEquivalence_of_isIso _).preservesSmallColimits

/-- **Sheaves over a tuple are families of sheaves over its colours**, on homotopy categories. -/
theorem isEquivalence_pi'_positionSheaf :
    (Functor.pi' fun i =>
      (hoFunctor.map (positionSheaf hV (.mk₀ Y) i)).toFunctor).IsEquivalence := by
  have hp := innerFibration_moduleFamilyProj k
  let A := fun i => (hoFunctor.map (valueAt (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y) i)).toFunctor
  have hA : (Functor.pi' A).IsEquivalence := LanglandsTheory.Sections.isEquivalence_pi'_restriction
    (u := vertexBase (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (ComposableArrows.mk₀ Y)) (toParts _ _) (toParts_bijective _ _)
  let G := fun i => (hoFunctor.map (inv (ofPositionSheaf (σ₀ := .mk₀ Y) hV i))).toFunctor
  have : ∀ i, (G i).IsEquivalence := fun i =>
    have := quasicategory_sectionsOver hp (LanglandsTheory.Sections.positionBase
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
        (ComposableArrows.mk₀ Y) i)
    have := (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)).quasicategory
    isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso _)
  have e : Functor.pi' A ⋙ Functor.pi G =
      Functor.pi' fun i => (hoFunctor.map (positionSheaf hV (.mk₀ Y) i)).toFunctor :=
    Functor.pi_ext _ _ fun i => (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  have hG : (Functor.pi G).IsEquivalence := inferInstance
  exact e ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ (Functor.pi' A) (Functor.pi G) hA hG

section

variable {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
  {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
  [InnerFibration (sheafFamily.proj ω a)]

variable (ω a) in
/-- Sections over a tuple are the objects of the fibre. -/
theorem isEquivalence_toFibre_sheafFamily (Y : FactorisationOperad.{u + 1}) :
    InfinityCat.IsEquivalence (toFibre (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) := by
  have : InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
      inferInstanceAs (InnerFibration (sheafFamily.proj ω a))
  have : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :=
      quasicategory_fibre _ _
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  exact LanglandsTheory.LevelFibre.isEquivalence_toFibre _ _ (moduleFamilyProj k) _
    (isCoCartesianFibration_moduleFamilyProj k)

/-- The objects of the fibre over a tuple, as sections. -/
def fromFibre (Y : FactorisationOperad.{u + 1}) :
    (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      sheavesOver ω a (.mk₀ Y) :=
  (isEquivalence_toFibre_sheafFamily ω a Y).2.2.choose

theorem toFibre_fromFibre (Y : FactorisationOperad.{u + 1}) : AreNaturallyEquivalent (𝟙 _)
    (toFibre _ _ _ (ComposableArrows.mk₀ Y) ≫ fromFibre (ω := ω) (a := a) Y) :=
  (isEquivalence_toFibre_sheafFamily ω a Y).2.2.choose_spec.1

theorem fromFibre_toFibre (Y : FactorisationOperad.{u + 1}) : AreNaturallyEquivalent
    (fromFibre (ω := ω) (a := a) Y ≫ toFibre _ _ _ (ComposableArrows.mk₀ Y)) (𝟙 _) :=
  (isEquivalence_toFibre_sheafFamily ω a Y).2.2.choose_spec.2

/-- This is an equivalence. -/
theorem isEquivalence_fromFibre (Y : FactorisationOperad.{u + 1}) :
    InfinityCat.IsEquivalence (fromFibre (ω := ω) (a := a) Y) := by
  obtain ⟨hX, hY, -⟩ := isEquivalence_toFibre_sheafFamily ω a Y
  exact ⟨hY, hX, _, (fromFibre_toFibre Y).symm, (toFibre_fromFibre Y).symm⟩

variable (hV : leftFibrations (lift ω a)) (Y : FactorisationOperad.{u + 1})

/-- **The sheaf at a colour** of an object over a tuple. -/
def colourSheaf (i : Fin Y.index.card) :
    (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      Prestack.QCoh (colourPrestack hV Y i) :=
  fromFibre Y ≫ positionSheaf hV (.mk₀ Y) i

theorem preservesSmallColimits_colourSheaf (i : Fin Y.index.card) :
    SSet.PreservesSmallColimits.{u} (colourSheaf hV Y i) := by
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have := (isEquivalence_fromFibre (ω := ω) (a := a) Y).2.1
  have := (Prestack.isStableCategory_qcoh (colourPrestack hV Y i)).quasicategory
  exact PresentableObj.preservesSmallColimits_comp
    (isEquivalence_fromFibre Y).preservesSmallColimits (preservesSmallColimits_positionSheaf hV Y i)

/-- **Objects over a tuple are families of sheaves over its colours**, on homotopy categories. -/
theorem isEquivalence_pi'_colourSheaf :
    (Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor).IsEquivalence := by
  have h₁ := isEquivalence_hoFunctor_map (isEquivalence_fromFibre (ω := ω) (a := a) Y)
  have h₂ := isEquivalence_pi'_positionSheaf hV Y
  have e : (hoFunctor.map (fromFibre Y)).toFunctor ⋙
      Functor.pi' (fun i => (hoFunctor.map (positionSheaf hV (.mk₀ Y) i)).toFunctor) =
        Functor.pi' fun i => (hoFunctor.map (colourSheaf hV Y i)).toFunctor :=
    Functor.pi_ext _ _ fun i => (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm
  exact e ▸ @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h₁ h₂

/-- Over a tuple with one colour this is an equivalence. -/
theorem isEquivalence_colourSheaf {Y : FactorisationOperad.{u + 1}} {i : Fin Y.index.card}
    (hi : ∀ i', i' = i) : InfinityCat.IsEquivalence (colourSheaf hV Y i) := by
  have hf := isEquivalence_fromFibre (ω := ω) (a := a) Y
  have := hf.2.1
  have := isIso_valueAt (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (ComposableArrows.mk₀ Y) (r := i) fun s => (hi s).symm
  have : IsIso (positionSheaf hV (.mk₀ Y) i) := IsIso.comp_isIso
  exact hf.comp (InfinityCat.isEquivalence_of_isIso _)

variable {Y} {i : Fin Y.index.card} {Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
  {c : Fin Z.index.card}

/-- **Transport along a restriction of one colour**, in terms of sheaves. -/
theorem areNaturallyEquivalent_colourSheaf (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
    (hc : ∀ c', c' = c)
    (hi : ∀ i', positionMap FactorisationOperad.toFinPtd f i' = some c ↔ i' = i)
    {hin : operationPrestack ω a hV (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) ⟶
      colourPrestack hV Y i}
    (hin' : IsPointTransport hV (toInputIdentity ((hi i).2 rfl)) hin)
    {hout : operationPrestack ω a hV (⟨Y, Z, f, c⟩ : FactorisationOperation.{u + 1}) ⟶
      colourPrestack hV Z c}
    (hout' : IsPointTransport hV (toOutputIdentity c f) hout)
    (hE : Prestack.IsPointwiseEquivalence hout)
    {F : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y) : SSet.{u + 1}) ⟶
      fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z)}
    (hF : Carries (sheafFamily.proj ω a) f (𝟙 _) F) :
    AreNaturallyEquivalent (F ≫ colourSheaf hV Z c ≫ Prestack.underlyingPullback hout)
      (colourSheaf hV Y i ≫ Prestack.underlyingPullback hin) := by
  have := (innerFibration_moduleFamilyProj k)
  have := quasicategory_moduleFamily k
  have := isIso_valueAt (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
    (moduleFamilyProj k) (ComposableArrows.mk₀ Z) (r := c) fun s => (hc s).symm
  have : IsIso (positionSheaf hV (.mk₀ Z) c) := IsIso.comp_isIso
  have hY : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ Y)) :=
      (isEquivalence_fromFibre (ω := ω) (a := a) Y).1
  have hZ := (isEquivalence_fromFibre (ω := ω) (a := a) Z).2.1
  have hO : InfinityCat.IsEquivalence (Prestack.underlyingPullback hout) :=
    Prestack.isEquivalence_underlying_pullback_of_fibrewise hout hE
  obtain ⟨-, hQ, R, -, hR⟩ :=
    (InfinityCat.isEquivalence_of_isIso (positionSheaf hV (.mk₀ Z) c)).comp hO
  let G := colourSheaf hV Y i ≫ Prestack.underlyingPullback hin
  have hG : AreNaturallyEquivalent
      (((G ≫ R) ≫ positionSheaf hV (.mk₀ Z) c) ≫ Prestack.underlyingPullback hout) G := by
    simpa using hR.comp_left G
  let T : sheavesOver ω a (.mk₀ Z) ⟶
    (fibre (sheafFamily.proj ω a) (nerveEquiv.symm Z) : SSet.{u + 1}) := toFibre _ _ _ _
  have h : AreNaturallyEquivalent F ((G ≫ R) ≫ T) :=
    hF.unique hq ((carries_of_isPointTransport hV hq hc hi hin' hout' hE (s := fromFibre Y)
      hG.symm).of_source (fromFibre_toFibre Y).symm)
  have h' : AreNaturallyEquivalent (T ≫ fromFibre Z) (𝟙 _) := (toFibre_fromFibre Z).symm
  refine (h.comp_right _).trans (.trans ?_ hG)
  simpa only [colourSheaf, Category.assoc, Category.id_comp] using (h'.comp_left (G ≫ R)).comp_right
    (positionSheaf hV (.mk₀ Z) c ≫ Prestack.underlyingPullback hout)

end

end SatakeTheory

end
