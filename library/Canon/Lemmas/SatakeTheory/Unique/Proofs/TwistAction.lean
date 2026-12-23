import Canon.Lemmas.SatakeTheory.Unique.Proofs.CurveAction
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules
import Canon.Lemmas.SatakeTheory.Unique.Proofs.TwistedEntries

/-!
# Twists of representations as the action of crystals on the curve

Let the twist by `τ` multiply the sheaf of a representation by the pullback of a crystal on the
curve.  Then the twist of the object over one step that the representation gives is the action of
this crystal on it.

## Main results

* `SatakeTheory.exists_iso_twist`: the sheaf of the twist.
* `SatakeTheory.isAction_twist`: the action.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits CartesianMonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory

/-- The action takes isomorphic objects to isomorphic ones. -/
theorem IsAction.congr {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u}}
    {A y z y' z' : 𝒳} (h : IsAction P A y z) (e : y ≅ y')
    (he : P.IsHomLift (𝟙 (FactorisationOperad.single (FactorisationColour.whole 0 true))) e.hom)
    (i : z ≅ z')
    (hi : P.IsHomLift (𝟙 (FactorisationOperad.single (FactorisationColour.whole 0 true))) i.hom) :
    IsAction P A y' z' := by
  let j : ∀ a, (![A, y] : Fin 2 → 𝒳) a ≅ (![A, y'] : Fin 2 → 𝒳) a :=
    Fin.cons (Iso.refl A) (Fin.cons e finZeroElim)
  exact ⟨h.1, h.2.congr j (Fin.forall_fin_two.2 ⟨IsHomLift.id (h.obj_eq 0), he⟩) i hi⟩

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H] {BG BZ : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj}
  (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) (τ : schemeDeRham X ⟶ BZ)
  {V : FDComod.{u, u} k H} {c : SheafClasses BG} {v : (representationFamily X BG) _⦋0⦌}

/-- **The twist of the object given by a representation.** -/
theorem exists_iso_twist (hη : IsClassifyingStack k H η)
    (hc : IsRepresentationClass η (degreeZero V) c)
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {N : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hN : sheafClass N = pullbackClass (prod.lift (Tori.entryValue X BG ⟨0⟩)
      ((spreadProj X BG _ ≫ Tori.entryPoint X ⟨0⟩) ≫ τ) ≫ centralActionMap m) c) :
    ∃ e : HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG))
        ((representationFamily.twist X m τ).app _ v) ≅
          representationObject ((fromSpreadSheaves X BG 0).app _ N),
      (indexFunctor (representationFamily.proj X BG)).IsHomLift (𝟙 (oneColour 0 true)) e.hom := by
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1
  have hq := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨x, rfl⟩ := exists_sheafClass_eq c
  let M := (underlyingPullback (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0))).app _ x
  obtain ⟨h, h', e⟩ := LanglandsTheory.areNaturallyEquivalentOver_of_isGivenByRepresentation X 0 hη hv
    (isGivenByRepresentation_ofComodule hc (M := M) (pullbackClass_sheafClass _ x).symm)
  obtain ⟨σ, s, hs⟩ := v
  obtain rfl : σ = wholeVertex 0 := h
  have ha : (representationTwist X m τ).left ≫ representationPoints.toAlgebras X BG =
      representationPoints.toAlgebras X BG :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ)))
  have hω : dgPointsOverMap (representationTwist X m τ).left ha ≫
      pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG =
      pullback.fst (representationPoints.toAlgebras X BG) (toAnimated k) ≫
        representationPoints.toOperation X BG := by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (pullback.fst _ _ ≫ ·) ?_))
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m τ)))
  refine exists_iso_of_modules (LanglandsSpectral.leftFibrations_representationPoints X BG)
    (Y := oneColour 0 true) rfl rfl (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left
        (LanglandsTheory.twistPoints X m τ 0 ha hω) e) ?_)
  have hx (f : spreadPrestack X BG (Labels.{u} 0) ⟶ BG) := sectionMap_pullback f x
  let F := prod.lift (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0))
    ((spreadProj X BG _ ≫ Tori.entryPoint X ⟨0⟩) ≫ τ) ≫ centralActionMap m
  have key : LanglandsTheory.twistPoints X m τ 0 ha hω ≫ ((fromSpreadSheaves X BG 0).app _ M).1.2.1 =
      wholeIdentity X BG 0 ≫ colourPoints.toDgPoints X BG 0 ≫
        sectionMap _ ((underlyingPullback F).app _ x) := by
    rw [fromSpreadSheaves_section, hx, hx]
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).symm.trans ((congrArg (· ≫ sectionMap _ x)
        (twistPoints_entryValue X 0 m τ ha hω 0)).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) (Category.assoc _ _ _))))
  have eN := CatTransfer.areNaturallyEquivalentOver_comp_left (wholeIdentity X BG 0)
    (CatTransfer.areNaturallyEquivalentOver_comp_left (colourPoints.toDgPoints X BG 0)
      (areNaturallyEquivalentOver_sectionMap (hN.trans (pullbackClass_sheafClass F x)).symm))
  rwa [← key, ← fromSpreadSheaves_section] at eN

variable {m τ}

/-- **The twist of the object given by a representation** is the action of a crystal on the curve,
when the twist multiplies the sheaf of the representation by this crystal. -/
theorem isAction_twist (hη : IsClassifyingStack k H η)
    (hc : IsRepresentationClass η (degreeZero V) c)
    (hv : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
    {l : SheafClasses (schemeDeRham X)}
    (hl : ∀ {Y : Prestack k} (b : Y ⟶ BG) (x : Y ⟶ schemeDeRham X),
      pullbackClass (prod.lift b (x ≫ τ) ≫ centralActionMap m) c =
        pullbackClass x l * pullbackClass b c)
    {M : (QCoh (tuplesDeRham X (Labels.{u} 0)) : SSet.{u + 1}) _⦋0⦌}
    (hM : sheafClass M = pullbackClass (Tori.entryPoint X ⟨0⟩) l) :
    IsAction (indexFunctor (representationFamily.proj X BG))
      (representationObject ((crystalColour X BG 0).app _ M))
      (HomotopyCategory.mk (V := (truncation 2).obj (representationFamily X BG)) v)
      (HomotopyCategory.mk ((representationFamily.twist X m τ).app _ v)) := by
  let z : Labels.{u} 0 := ⟨0⟩
  obtain ⟨E, hE⟩ := exists_sheafClass_eq (pullbackClass (Tori.entryValue X BG z) c)
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (pullbackClass (prod.lift (Tori.entryValue X BG z)
    ((spreadProj X BG _ ≫ Tori.entryPoint X z) ≫ τ) ≫ centralActionMap m) c)
  obtain ⟨i, hi⟩ := exists_iso_twist m τ hη hc hv hN
  obtain ⟨j, hj⟩ := exists_iso_of_isGivenByRepresentation hη
    (isGivenByRepresentation_ofComodule hc hE) hv
  have h := isAction_crystalColour (M := M) (V := E) (N := N) (by
    rw [hN, hl, hM, hE, pullbackClass_pullbackClass])
  exact h.congr j hj i.symm (have := hi; IsHomLift.lift_id_inv _ (oneColour 0 true) i)

end SatakeTheory

end
