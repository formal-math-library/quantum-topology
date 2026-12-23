import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageProjectionHolonomic
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Resolution.KFlatLocalization
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.PullbackTuples

/-!
# Inverse images of quasi-coherent D-modules

The tensor product with the transfer bimodule keeps quasi-coherent D-modules, and along a smooth map
it is exact.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Remarks 6.2, 6.6; Example 6.11; Miličić, Lectures
on Algebraic Theory of D-Modules, 3; Schapira, An introduction to D-modules, Definition 2.2.4.

## Main definitions and results

* `SatakeTheory.transferDModule`: the inverse image.
* `SatakeTheory.preservesFiniteLimits_transferDModule`: exactness.
* `SatakeTheory.nonempty_fromKFlat_transfer_iso`: on K-flat complexes it is `transferKFlat`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
open DerivedGeometry.SmoothCrystals (fromKFlat)

noncomputable section

namespace SatakeTheory

section Lift

variable {C D : Type*} [Category* C] [Category* D] {P : ObjectProperty C} {Q : ObjectProperty D}
  {T : C ⥤ D} (h : ∀ M : P.FullSubcategory, Q ((P.ι ⋙ T).obj M))

/-- A functor between full subcategories preserves the finite limits that it preserves outside. -/
theorem preservesFiniteLimits_lift
    (hP : ∀ (J : Type) [SmallCategory J] [FinCategory J], PreservesLimitsOfShape J P.ι)
    (hT : PreservesFiniteLimits T) : PreservesFiniteLimits (Q.lift (P.ι ⋙ T) h) :=
  ⟨fun J _ _ =>
    have := hP J
    have : PreservesLimitsOfShape J (Q.lift (P.ι ⋙ T) h ⋙ Q.ι) :=
      inferInstanceAs (PreservesLimitsOfShape J (P.ι ⋙ T))
    preservesLimitsOfShape_of_reflects_of_preserves _ Q.ι⟩

/-- A functor between full subcategories preserves the finite colimits that it preserves outside. -/
theorem preservesFiniteColimits_lift
    (hP : ∀ (J : Type) [SmallCategory J] [FinCategory J], PreservesColimitsOfShape J P.ι)
    (hT : PreservesFiniteColimits T) : PreservesFiniteColimits (Q.lift (P.ι ⋙ T) h) :=
  ⟨fun J _ _ =>
    have := hP J
    have : PreservesColimitsOfShape J (Q.lift (P.ι ⋙ T) h ⋙ Q.ι) :=
      inferInstanceAs (PreservesColimitsOfShape J (P.ι ⋙ T))
    preservesColimitsOfShape_of_reflects_of_preserves _ Q.ι⟩

end Lift

section Complexes

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {P : ObjectProperty C} {Q : ObjectProperty D}

/-- Complexes with terms in a full subcategory, as complexes in it. -/
@[reducible]
def liftComplexes {E : Type*} [Category* E] (F : E ⥤ CochainComplex C ℤ)
    (h : ∀ e n, P ((F.obj e).X n)) : E ⥤ CochainComplex P.FullSubcategory ℤ where
  obj e :=
    { X := fun n => ⟨(F.obj e).X n, h e n⟩
      d := fun i j => P.homMk ((F.obj e).d i j)
      shape := fun i j hij => InducedCategory.hom_ext ((F.obj e).shape i j hij)
      d_comp_d' := fun i j l _ _ => InducedCategory.hom_ext ((F.obj e).d_comp_d i j l) }
  map φ :=
    { f := fun n => P.homMk ((F.map φ).f n)
      comm' := fun i j _ => InducedCategory.hom_ext ((F.map φ).comm i j) }
  map_id e := HomologicalComplex.hom_ext _ _ fun n =>
    InducedCategory.hom_ext congr(($(F.map_id e)).f n)
  map_comp φ ψ := HomologicalComplex.hom_ext _ _ fun n =>
    InducedCategory.hom_ext congr(($(F.map_comp φ ψ)).f n)

/-- Functors of complexes with terms in full subcategories, term by term. -/
theorem nonempty_liftComplexes_iso {T : C ⥤ D} [T.Additive]
    (hT : ∀ M : P.FullSubcategory, Q (T.obj M.obj))
    [(Q.lift (P.ι ⋙ T) hT).Additive] {M : CochainComplex C ℤ ⥤ CochainComplex D ℤ}
    (hM : T.mapHomologicalComplex _ = M) {R : ObjectProperty (CochainComplex C ℤ)}
    {S : ObjectProperty (CochainComplex D ℤ)} (hR : ∀ (K : R.FullSubcategory) n, P (K.obj.X n))
    (hS : ∀ (K : S.FullSubcategory) n, Q (K.obj.X n))
    (hRS : ∀ {K}, R K → S (M.obj K)) :
    Nonempty (liftComplexes R.ι hR ⋙ (Q.lift (P.ι ⋙ T) hT).mapHomologicalComplex _ ≅
      mapFullSubcategory M hRS ⋙ liftComplexes S.ι hS) := by
  subst hM
  exact ⟨NatIso.ofComponents (fun _ => HomologicalComplex.Hom.isoOfComponents (fun _ => Iso.refl _)
    fun _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    fun _ => HomologicalComplex.hom_ext _ _ fun _ =>
      (Category.comp_id _).trans (Category.id_comp _).symm⟩

end Complexes

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
  [Smooth X.hom]

/-- The inverse image of quasi-coherent D-modules. -/
def transferDModule : DModule X ⥤ DModule Y :=
  (isQuasicoherentDModule Y).lift
    ((isQuasicoherentDModule X).ι ⋙ (transferBimodule f).sheafTensorOnSheaves)
    fun M => isQuasicoherent_transferPullback f M.obj M.property

instance : (transferDModule f).Additive where
  map_add := InducedCategory.hom_ext ((transferBimodule f).sheafTensorOnSheaves.map_add)

/-- On K-flat complexes it is the inverse image of K-flat complexes. -/
theorem nonempty_fromKFlat_transfer_iso :
    Nonempty (fromKFlat X ⋙ (transferDModule f).mapHomologicalComplex _ ≅
      transferKFlat f ⋙ fromKFlat Y) :=
  nonempty_liftComplexes_iso (M := transferComplex f)
    (fun M => isQuasicoherent_transferPullback f M.obj M.property) rfl
    (fun K n => K.property.1 n) (fun K n => K.property.1 n)
    (isKFlatDModuleComplex_transferComplex f)

variable [Smooth f.left]

/-- The inverse image along a smooth map is exact. -/
theorem preservesFiniteLimits_transferDModule : PreservesFiniteLimits (transferDModule f) :=
  preservesFiniteLimits_lift _ (fun _ _ _ => inferInstance)
    (isStalkFlat_transferBimodule f).preservesFiniteLimits_sheafTensorOnSheaves

theorem preservesFiniteColimits_transferDModule : PreservesFiniteColimits (transferDModule f) :=
  preservesFiniteColimits_lift _ (fun _ _ _ => inferInstance)
    (isStalkFlat_transferBimodule f).preservesFiniteColimits_sheafTensorOnSheaves

end SatakeTheory

end
