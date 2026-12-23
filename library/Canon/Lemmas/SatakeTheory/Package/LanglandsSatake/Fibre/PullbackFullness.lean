import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem

/-!
# Inverse image along an isomorphism and fullness

Inverse image along an isomorphism of smooth schemes is an equivalence, so fullness of inverse
image along a map passes to its composites with isomorphisms.

## Main results

* `LanglandsSatake.surjective_map_transferPullback_iso_comp`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k] {X Y Z : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- A functor with an inverse up to isomorphism is full. -/
theorem full_of_iso_comp {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
    (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D) : F.Full :=
  inferInstanceAs (CategoryTheory.Equivalence.mk F G η ε).functor.Full

/-- Inverse image along an isomorphism is full. -/
theorem full_transferPullback_iso (e : X ≅ Y) :
    (transferBimodule e.hom).sheafTensorOnSheaves.Full := by
  have η := (transferPullbackIdIso Y).symm ≪≫
    transferPullbackCompareIso e.inv e.hom e.inv_hom_id
  have ε := (transferPullbackCompareIso e.hom e.inv e.hom_inv_id).symm ≪≫ transferPullbackIdIso X
  exact full_of_iso_comp (F := (transferBimodule e.hom).sheafTensorOnSheaves)
    (G := (transferBimodule e.inv).sheafTensorOnSheaves) η ε

omit [CharZero k] [Smooth X.hom] [Smooth Y.hom] in
/-- Fullness passes along a composite with a full functor. -/
theorem surjective_map_of_iso_comp {A B C : Type*} [Category A] [Category B] [Category C]
    {F : A ⥤ B} {E : B ⥤ C} {G : A ⥤ C} (c : G ≅ F ⋙ E) [E.Full] {K K' : A}
    (hF : Function.Surjective (F.map : (K ⟶ K') → _)) :
    Function.Surjective (G.map : (K ⟶ K') → _) := by
  intro φ
  obtain ⟨ψ, hψ⟩ := E.map_surjective (X := F.obj K) (Y := F.obj K')
    (c.inv.app K ≫ φ ≫ c.hom.app K')
  obtain ⟨h, rfl⟩ := hF ψ
  refine ⟨h, ?_⟩
  rw [← cancel_mono (c.hom.app K'), ← cancel_epi (c.inv.app K)]
  refine Eq.trans ?_ hψ
  simp

variable [Smooth Z.hom]

/-- **Fullness passes to composites with isomorphisms.** -/
theorem surjective_map_transferPullback_iso_comp (e : X ≅ Y) (f : Y ⟶ Z) {g : X ⟶ Z}
    (hg : e.hom ≫ f = g) {K K' : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (hf : Function.Surjective ((transferBimodule f).sheafTensorOnSheaves.map :
      (K ⟶ K') → (transferPullback f K ⟶ transferPullback f K'))) :
    Function.Surjective ((transferBimodule g).sheafTensorOnSheaves.map :
      (K ⟶ K') → (transferPullback g K ⟶ transferPullback g K')) :=
  have := full_transferPullback_iso e
  surjective_map_of_iso_comp (F := (transferBimodule f).sheafTensorOnSheaves)
    (E := (transferBimodule e.hom).sheafTensorOnSheaves)
    (transferPullbackCompareIso e.hom f hg) hf

end SatakePackage.LanglandsSatake

end
