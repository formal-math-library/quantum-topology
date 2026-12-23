import Canon.Lemmas.MainEquivalence.Kernels.LoopActions
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.Families

/-!
# Pairings with translated crystals

The pairing of a crystal with translates of a second one is the pairing of its translates with the
second one.

## Main results

* `SatakeTheory.OneLabel.LoopFamily.nonempty_iso_moved`: translates move from one side of the pairing
  to the other.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral SatakeTheory.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)

namespace SatakeTheory.OneLabel.LoopFamily

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : ClassicalPrestack k} (u : LoopFamily H Y) (n : ℕ)

omit [CharZero k] in
/-- Translations by a loop and its inverse, on de Rham spaces. -/
theorem deRhamMap_act_comp_act : deRhamMap (u.act n) ≫ deRhamMap (u.inv.act n) = 𝟙 _ := by
  rw [LanglandsTheory.deRhamMap_comp_eq, act_comp_act]
  rfl

/-- **Pairings with translates** are pairings of translates. -/
theorem nonempty_iso_moved
    (hb : IsUniversallyLeftAdjointable (deRhamMap (prodSnd (framedChains k H n) Y)))
    {W : sheafColours (framedChains k H n).deRham}
    {Ψ Ψ' : sheafColours ((framedChains k H n).prod Y).deRham ⥤ sheafColours Y.deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Y))
      ((colourPullback (deRhamMap (prodFst _ Y))).obj W) Ψ)
    (hΨ' : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Y))
      ((colourPullback (deRhamMap (u.moved n))).obj W) Ψ')
    (G : sheafColours ((framedChains k H n).prod Y).deRham) :
    Nonempty (Ψ'.obj G ≅ Ψ.obj ((colourPullback (deRhamMap (u.inv.act n))).obj G)) := by
  have h := u.deRhamMap_act_comp_act n
  have h' := u.inv.deRhamMap_act_comp_act n
  rw [inv_inv] at h'
  have : IsIso (deRhamMap (u.act n)) := ⟨_, h, h'⟩
  have : IsIso (deRhamMap (u.act n)).hom.left := inferInstanceAs
    (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map (deRhamMap (u.act n))))
  have : IsIso (𝟙 Y.deRham : Y.deRham ⟶ Y.deRham).hom.left := inferInstanceAs (IsIso (𝟙 _))
  have w : deRhamMap (u.act n) ≫ deRhamMap (prodSnd _ Y) = deRhamMap (prodSnd _ Y) ≫ 𝟙 _ :=
    (LanglandsTheory.deRhamMap_comp_eq _ _).trans (Category.comp_id _).symm
  obtain ⟨i⟩ := hΨ.nonempty_iso_pullback hΨ' hb (ClassicalPrestack.leftFibrations_points_deRhamMap _
      (leftFibrations_prodSnd _ Y)) (h := deRhamMap (u.act n)) (x := deRhamMap (u.act n)) (y := 𝟙 _)
    (IsPullback.of_horiz_isIso ⟨congrArg Prestack.Hom.points w⟩)
    ((Category.comp_id _).trans (Category.id_comp _).symm)
    (eqToIso ((colourPullback_obj_eq ((LanglandsTheory.deRhamMap_comp_eq (u.act n)
      (prodFst _ Y)).trans (Category.id_comp _).symm) W).trans (colourPullback_id_obj _)))
  let σ := colourPullback (deRhamMap (u.inv.act n))
  have e₁ : (colourPullback (deRhamMap (u.act n))).obj (σ.obj G) = G :=
    colourPullback_obj_eq_self h G
  let i' : (colourPullback (𝟙 Y.deRham)).obj (Ψ.obj (σ.obj G)) ≅
    Ψ'.obj ((colourPullback (deRhamMap (u.act n))).obj (σ.obj G)) := i.app (σ.obj G)
  exact ⟨eqToIso (congrArg Ψ'.obj e₁.symm) ≪≫ i'.symm ≪≫ eqToIso (colourPullback_id_obj _)⟩

end SatakeTheory.OneLabel.LoopFamily

end
