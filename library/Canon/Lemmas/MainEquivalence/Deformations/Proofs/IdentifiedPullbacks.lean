import Canon.Lemmas.MainEquivalence.Deformations.PastedSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.ProductArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Identified monoidal functors

Inverse images along a composite are composites of inverse images, as monoidal functors.

## Main definitions and results

* `SatakeTheory.MainEquivalence.AreIdentified`: equal monoidal functors, up to coherence.
* `SatakeTheory.MainEquivalence.areIdentified_colourPullback`: inverse images along a composite.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory DerivedGeometry LanglandsStatement LanglandsSpectral
  SatakeTheory.Tori DerivedGeometry.Prestack SatakeTheory.CoarseFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {C D E E' : Type*} [Category* C] [Category* D] [Category* E] [Category* E']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory E']

/-- Monoidal functors with equal values: the identifications are a monoidal isomorphism. -/
def AreIdentified (F G : C ⥤ D) [F.Monoidal] [G.Monoidal] : Prop :=
  ∃ e : F ≅ G, NatTrans.IsMonoidal e.hom ∧ ∀ A, ∃ h, e.hom.app A = eqToHom h

namespace AreIdentified

variable {F F' F'' : C ⥤ D} [F.Monoidal] [F'.Monoidal] [F''.Monoidal]

theorem symm (h : AreIdentified F F') : AreIdentified F' F := by
  obtain ⟨e, _, he⟩ := h
  refine ⟨e.symm, by rw [Iso.symm_hom]; infer_instance, fun A => ?_⟩
  obtain ⟨h, hA⟩ := he A
  refine ⟨h.symm, (cancel_epi (e.hom.app A)).1 ?_⟩
  rw [Iso.symm_hom, Iso.hom_inv_id_app, hA, eqToHom_trans, eqToHom_refl]

theorem trans (h : AreIdentified F F') (h' : AreIdentified F' F'') : AreIdentified F F'' := by
  obtain ⟨e, _, he⟩ := h
  obtain ⟨e', _, he'⟩ := h'
  refine ⟨e ≪≫ e', by rw [Iso.trans_hom]; infer_instance, fun A => ?_⟩
  obtain ⟨h, hA⟩ := he A
  obtain ⟨h', hA'⟩ := he' A
  exact ⟨h.trans h', by simp [hA, hA']⟩

/-- Identified functors after a functor. -/
theorem comp_left (K : E ⥤ C) [K.Monoidal] (h : AreIdentified F F') :
    AreIdentified (K ⋙ F) (K ⋙ F') := by
  obtain ⟨e, _, he⟩ := h
  exact ⟨Functor.isoWhiskerLeft K e, by rw [Functor.isoWhiskerLeft_hom]; infer_instance,
    fun A => he (K.obj A)⟩

/-- A functor after identified functors. -/
theorem comp_right (h : AreIdentified F F') (K : D ⥤ E) [K.Monoidal] :
    AreIdentified (F ⋙ K) (F' ⋙ K) := by
  obtain ⟨e, _, he⟩ := h
  refine ⟨Functor.isoWhiskerRight e K, by rw [Functor.isoWhiskerRight_hom]; infer_instance,
    fun A => ?_⟩
  obtain ⟨h, hA⟩ := he A
  exact ⟨congrArg K.obj h, by simp [hA, eqToHom_map]⟩

/-- Identified functors have equal values. -/
theorem obj_eq (h : AreIdentified F F') (A : C) : F.obj A = F'.obj A :=
  (h.choose_spec.2 A).choose

theorem assoc (F : C ⥤ D) (G : D ⥤ E) (K : E ⥤ E') [F.Monoidal] [G.Monoidal] [K.Monoidal] :
    AreIdentified ((F ⋙ G) ⋙ K) (F ⋙ G ⋙ K) :=
  ⟨Functor.associator F G K, inferInstance, fun _ => ⟨rfl, rfl⟩⟩

end AreIdentified

variable {k : Type u} [Field k] [CharZero k] {X Y Z Z' : Prestack k}

/-- **Inverse images along a composite.** -/
theorem areIdentified_colourPullback {φ : X ⟶ Y} {ψ : Y ⟶ Z} {χ : X ⟶ Z} (w : φ ≫ ψ = χ) :
    AreIdentified (colourPullback ψ ⋙ colourPullback φ) (colourPullback χ) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  refine ⟨eqToIso (pullbackColourMap_comp hm w), isMonoidal_pullbackColourMap_comp hm w,
    fun A => ?_⟩
  rw [eqToIso.hom, eqToHom_app]
  exact ⟨_, rfl⟩

/-- Inverse images along the composite of three maps. -/
theorem areIdentified_colourPullback₃ {φ : X ⟶ Y} {ψ : Y ⟶ Z} {ρ : Z ⟶ Z'} {χ : X ⟶ Z'}
    (w : φ ≫ ψ ≫ ρ = χ) :
    AreIdentified (colourPullback ρ ⋙ colourPullback ψ ⋙ colourPullback φ) (colourPullback χ) :=
  ((areIdentified_colourPullback rfl).comp_left _).trans
    (areIdentified_colourPullback ((Category.assoc _ _ _).trans w))

end SatakeTheory.MainEquivalence
