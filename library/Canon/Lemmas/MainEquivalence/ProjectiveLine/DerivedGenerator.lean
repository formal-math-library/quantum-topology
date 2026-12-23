import Canon.Lemmas.Algebra.Homology.DerivedCategory.PerfectUniversalArrow
import Canon.Lemmas.MainEquivalence.ProjectiveLine.FreeGenerator

/-!
# The free module as a free generator

The free module of rank one is a free generator of the derived category of modules over a ring, for
the cohomology in degree zero. Equivalences that commute with shifts keep free generators.

## Main results

* `CategoryTheory.IsFreeGenerator.ofEquivalence`: equivalences.
* `DerivedCategory.isFreeGenerator_freeSection`: the free module.
-/

noncomputable section

universe u w

open CategoryTheory Limits

/-- **Free generators under equivalences** that commute with shifts. -/
theorem CategoryTheory.IsFreeGenerator.ofEquivalence {C C' D : Type*} [Category* C] [Category* C']
    [Ring D] [HasShift C ℤ] [HasShift C' ℤ] [HasZeroMorphisms C] [HasZeroMorphisms C']
    {H : C ⥤ ModuleCat.{w} D} {V : C} {e : H.obj V} (h : IsFreeGenerator H e) (E : C ⥤ C')
    [E.IsEquivalence] (hE : ∀ Y (n : ℤ), Nonempty (E.obj (Y⟦n⟧) ≅ (E.obj Y)⟦n⟧)) :
    IsFreeGenerator (E.inv ⋙ H) ((H.map (E.asEquivalence.unitIso.hom.app V)).hom e) := by
  let u : 𝟭 C ≅ E ⋙ E.inv := E.asEquivalence.unitIso
  let c : E.inv ⋙ E ≅ 𝟭 C' := E.asEquivalence.counitIso
  have hu (Y : C) : Function.Bijective (H.map (u.hom.app Y)).hom :=
    (ConcreteCategory.isIso_iff_bijective (H.map (u.hom.app Y))).1 inferInstance
  refine ⟨fun {Y} y => ?_, ?_, fun n hn => ?_, fun {Y} hY => ?_⟩
  · let a : (E.obj V ⟶ Y) ≃ (V ⟶ E.inv.obj Y) := E.asEquivalence.toAdjunction.homEquiv V Y
    have ha (x : E.obj V ⟶ Y) : ((E.inv ⋙ H).map x).hom ((H.map (u.hom.app V)).hom e) =
        (H.map (a x)).hom e := by
      rw [Functor.comp_map, ← ConcreteCategory.comp_apply, ← H.map_comp]
      rfl
    obtain ⟨x, hx, hx'⟩ := h.existsUnique (Y := E.inv.obj Y) y
    refine ⟨a.symm x, (ha _).trans ?_, fun x' hx'' => a.injective ?_⟩
    · rw [a.apply_symm_apply, hx]
    · rw [a.apply_symm_apply]
      exact hx' _ ((ha x').symm.trans hx'')
  · have h1 : (fun P : D => P • (H.map (u.hom.app V)).hom e) =
        (H.map (u.hom.app V)).hom ∘ fun P : D => P • e := by
      funext P
      rw [Function.comp_apply, map_smul]
    have h2 := (hu V).comp h.bijective
    rw [← h1] at h2
    exact h2
  · obtain ⟨i⟩ := hE V n
    have : Subsingleton (H.obj ((𝟭 C).obj (V⟦n⟧))) := h.subsingleton n hn
    exact (H.mapIso (u.app (V⟦n⟧) ≪≫ E.inv.mapIso i)).toLinearEquiv.symm.toEquiv.subsingleton
  · refine IsZero.of_full_of_faithful_of_isZero E.inv _ (h.isZero fun n => ?_)
    obtain ⟨i⟩ := hE (E.inv.obj Y) n
    let j : E.inv.obj (Y⟦n⟧) ≅ (E.inv.obj Y)⟦n⟧ :=
      E.preimageIso (c.app _ ≪≫ (shiftFunctor C' n).mapIso (c.app Y).symm ≪≫ i.symm)
    have : Subsingleton (H.obj (E.inv.obj (Y⟦n⟧))) := hY n
    exact (H.mapIso j).toLinearEquiv.symm.toEquiv.subsingleton

namespace DerivedCategory

variable (D : Type u) [Ring D] [HasDerivedCategory.{u} (ModuleCat.{u} D)]

/-- The unit section of the free module. -/
def freeSection : (homologyFunctor (ModuleCat.{u} D) 0).obj (freeObject D) :=
  (singleHomologyIso (ModuleCat.of D D)).inv.hom (1 : D)

/-- **The free module is a free generator** of the derived category. -/
theorem isFreeGenerator_freeSection :
    IsFreeGenerator (homologyFunctor (ModuleCat.{u} D) 0) (freeSection D) := by
  have : Projective (ModuleCat.of D D) := (IsProjective.iff_projective _).1 inferInstance
  let H := homologyFunctor (ModuleCat.{u} D) 0
  let i := singleHomologyIso (ModuleCat.of D D)
  have hi (P : D) : P • freeSection D = i.inv.hom P := by
    rw [freeSection, ← map_smul, smul_eq_mul, mul_one]
  have h {Y : DerivedCategory (ModuleCat.{u} D)} (y : H.obj Y) :
      ∃! x : freeObject D ⟶ Y, (H.map x).hom (freeSection D) = y := by
    obtain ⟨x, hx, hx'⟩ := existsUnique_map_homologyFunctor (P := ModuleCat.of D D) (Y := Y)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton D _ y))
    refine ⟨x, ?_, fun x' h => hx' x' ?_⟩
    · exact (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hx) (1 : D)).trans (one_smul D y)
    · ext
      exact h.trans (one_smul D y).symm
  refine ⟨h, ?_, fun n hn => ?_, fun {Y} hY => isZero_of_free_shift fun n f => ?_⟩
  · simp only [hi]
    exact (ConcreteCategory.isIso_iff_bijective i.inv).1 inferInstance
  · refine subsingleton_of_forall_eq 0 fun y => ?_
    obtain ⟨x, rfl, -⟩ := h y
    have hx : x = 0 := by
      rw [← cancel_epi ((shiftFunctorZero (DerivedCategory (ModuleCat.{u} D)) ℤ).hom.app _),
        comp_zero]
      exact free_shift_hom_single_eq_zero hn.symm _
    rw [hx, H.map_zero]
    rfl
  · refine (shiftFunctor _ (-n)).map_injective
      ((cancel_epi (shiftShiftNeg (freeObject D) n).inv).1 ((h _).unique ?_ rfl))
    have := hY (-n)
    exact Subsingleton.elim _ _

end DerivedCategory

end
