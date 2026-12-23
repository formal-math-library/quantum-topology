import Canon.Lemmas.MicrolocalSheaf.Derived.CutPlus

/-!
# A cut depends only on the locally closed subset

The cut to an open and a closed subset depends only on their intersection, on sheaves and on
bounded below derived categories.
-/

universe w u

open CategoryTheory Limits TopologicalSpace Topology

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X : TopCat.{u}}

/-- Open cuts of sheaves supported in a closed subset depend only on the trace on it. -/
def cutClosedOpenCongr (C : Closeds X) {U V : Opens X} (h : ∀ x ∈ C, x ∈ U ↔ x ∈ V) :
    cutClosed R C ⋙ cutOpen R V ≅ cutClosed R C ⋙ cutOpen R U :=
  cutOpenIsoOfStalk _ (Functor.whiskerLeft _ (cutOpenMap R V) ≫ (Functor.rightUnitor _).hom)
    (fun G x hx ↦ by
      by_cases hV : x ∈ V
      · have := isIso_stalk_cutOpenMap V hV ((cutClosed R C).obj G)
        exact (isSupportedIn_cutClosed C G x fun hC ↦ hx ((h x hC).2 hV)).of_iso
          (asIso ((moduleStalk R x).map ((cutOpenMap R V).app ((cutClosed R C).obj G))))
      · exact isSupportedIn_cutOpen V _ x hV)
    (fun G x hx ↦ by
      by_cases hC : x ∈ C
      · have := isIso_stalk_cutOpenMap V ((h x hC).1 hx) ((cutClosed R C).obj G)
        simpa using this
      · have hz := isSupportedIn_cutClosed C G x hC
        refine ⟨0, IsZero.eq_of_src ?_ _ _, hz.eq_of_src _ _⟩
        by_cases hV : x ∈ V
        · have := isIso_stalk_cutOpenMap V hV ((cutClosed R C).obj G)
          exact hz.of_iso
            (asIso ((moduleStalk R x).map ((cutOpenMap R V).app ((cutClosed R C).obj G))))
        · exact isSupportedIn_cutOpen V _ x hV)

/-- A cut to an open and a closed subset supported in another closed subset absorbs its cut. -/
def cutOpenClosedAbsorb {U : Opens X} {C D : Closeds X} (h : ∀ x, x ∈ U → x ∈ C → x ∈ D) :
    cutClosed R C ⋙ cutOpen R U ≅ cutClosed R (C ⊓ D) ⋙ cutOpen R U :=
  (cutClosedIsoOfStalk D (S := cutClosed R C ⋙ cutOpen R U) (T := cutClosed R C ⋙ cutOpen R U)
      (𝟙 _)
      (fun G x hx ↦ by
        by_cases hU : x ∈ U
        · have := isIso_stalk_cutOpenMap U hU ((cutClosed R C).obj G)
          exact (isSupportedIn_cutClosed C G x fun hC ↦ hx (h x hU hC)).of_iso
            (asIso ((moduleStalk R x).map ((cutOpenMap R U).app ((cutClosed R C).obj G))))
        · exact isSupportedIn_cutOpen U _ x hU)
      (fun G x hx ↦ @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.id _))).symm ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (cutOpenClosedIso U D) ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (cutClosedCompIso C D).symm _

/-- The cut to a locally closed subset depends only on the subset. -/
def cutLocallyClosedCongr {U U' : Opens X} {C C' : Closeds X}
    (h : ∀ x, x ∈ U ∧ x ∈ C ↔ x ∈ U' ∧ x ∈ C') :
    cutClosed R C ⋙ cutOpen R U ≅ cutClosed R C' ⋙ cutOpen R U' :=
  cutOpenClosedAbsorb (D := C') (fun x hU hC ↦ ((h x).1 ⟨hU, hC⟩).2) ≪≫
    cutClosedOpenCongr (C ⊓ C') (U := U') (V := U)
      (fun x hx ↦ ⟨fun hU' ↦ ((h x).2 ⟨hU', hx.2⟩).1, fun hU ↦ ((h x).1 ⟨hU, hx.1⟩).1⟩) ≪≫
    Functor.isoWhiskerRight (eqToIso (congrArg (cutClosed R) (inf_comm C C'))) _ ≪≫
    (cutOpenClosedAbsorb (D := C) (fun x hU hC ↦ ((h x).2 ⟨hU, hC⟩).2)).symm

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} R) X)]

/-- The cut to a locally closed subset depends only on the subset, on bounded below derived
categories. -/
def cutLocallyClosedPlusCongr {U U' : Opens X} {C C' : Closeds X}
    (h : ∀ x, x ∈ U ∧ x ∈ C ↔ x ∈ U' ∧ x ∈ C') :
    cutClosedPlus R C ⋙ cutOpenPlus R U ≅ cutClosedPlus R C' ⋙ cutOpenPlus R U' :=
  Functor.mapDerivedPlusSquare _ _ _ _ (cutLocallyClosedCongr h)

end TopCat.Sheaf.Microlocal
