import Canon.Lemmas.WeightDuality.InducedSheaf

/-!
# The restriction of a sheaf to a terminal object

The restriction of a sheaf to an object of a site, extended by zero, has a map to the sheaf. For a
terminal object it is an isomorphism.

## Main definitions and results

* `WeightDuality.fromRestriction J R c`: the map.
* `WeightDuality.isIso_fromRestriction`: terminal objects.
-/

open CategoryTheory Limits Opposite WebsterWilliamson

noncomputable section

namespace WeightDuality

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R] (c : C)

/-- The map from the restriction of a sheaf to an object, extended by zero, to the sheaf. -/
def fromRestriction : (extendedRestriction J R).obj c ⟶ 𝟭 (Sheaf J (ModuleCat.{0} R)) where
  app N := (restrictedMapsEquiv c N N).symm (𝟙 _)
  naturality N N' φ := extendedRestriction_hom_ext fun {b} f s ↦ by
    have h (N : Sheaf J (ModuleCat.{0} R)) (s : N.obj.obj (op b)) : restrictedApp
        (restrictedMapsEquiv c N N ((restrictedMapsEquiv c N N).symm (𝟙 _))) f s = s :=
      congrArg (fun β ↦ restrictedApp β f s) (LinearEquiv.apply_symm_apply _ _)
    exact (restrictedApp_extendedRestriction_map φ _ f s).trans ((h N' _).trans
      ((congrArg (φ.hom.app (op b)) (h N s)).symm.trans (restrictedApp_comp _ φ f s).symm))

variable {J R c}

theorem restrictedApp_fromRestriction_comp {N I : Sheaf J (ModuleCat.{0} R)} (ψ : N ⟶ I) {b : C}
    (f : b ⟶ c) (s : N.obj.obj (op b)) :
    restrictedApp (restrictedMapsEquiv c N I ((fromRestriction J R c).app N ≫ ψ)) f s =
      ψ.hom.app (op b) s :=
  (restrictedApp_comp _ ψ f s).trans (congrArg (ψ.hom.app (op b))
    (congrArg (fun β ↦ restrictedApp β f s) (LinearEquiv.apply_symm_apply _ _)))

/-- The restriction of a sheaf to a terminal object is the sheaf. -/
theorem isIso_fromRestriction (hc : IsTerminal c) : IsIso (fromRestriction J R c) := by
  have (N : Sheaf J (ModuleCat.{0} R)) : IsIso ((fromRestriction J R c).app N) := by
    rw [isIso_iff_coyoneda_map_bijective]
    intro I
    rw [← (restrictedMapsEquiv c N I).toEquiv.comp_bijective]
    refine ⟨fun ψ ψ' h ↦ ?_, fun β ↦ ?_⟩
    · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun b ↦ ModuleCat.hom_ext
        (LinearMap.ext fun s ↦ ?_)))
      exact (restrictedApp_fromRestriction_comp ψ (hc.from b.unop) s).symm.trans
        ((congrArg (fun β ↦ restrictedApp β (hc.from b.unop) s) h).trans
          (restrictedApp_fromRestriction_comp ψ' (hc.from b.unop) s))
    · let ψ : N ⟶ I := ⟨{
        app b := ModuleCat.ofHom (restrictedApp β (hc.from b.unop))
        naturality b b' g := ModuleCat.hom_ext (LinearMap.ext fun s ↦ by
          have h := restrictedApp_map β (hc.from b.unop) g.unop s
          rw [hc.hom_ext (g.unop ≫ hc.from b.unop) (hc.from b'.unop)] at h
          exact h) }⟩
      refine ⟨ψ, NatTrans.ext (funext fun b ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦ ?_))⟩
      exact (restrictedApp_fromRestriction_comp ψ b.unop.hom s).trans (congrArg
        (fun f ↦ restrictedApp β f s) (hc.hom_ext (hc.from b.unop.left) b.unop.hom))
  exact NatIso.isIso_of_isIso_app _

end WeightDuality
