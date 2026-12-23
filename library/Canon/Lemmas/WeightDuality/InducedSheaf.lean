import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.WeightDuality.DerivedComparison
import Canon.Lemmas.WeightDuality.SiteRestriction

/-!
# Sheaves that come from a smaller site

Let `v` be a functor from a site `C` to a site `D`. The restriction of a sheaf on `D` to an object
`v c`, extended by zero, is compared with the restriction to `c` on the site `C`. A sheaf comes from
`C` over `c`, if the maps from it to sheaves over `v c` are those between the restrictions to `C`.

## Main definitions

* `WeightDuality.siteRestriction J K v R`: the restriction of sheaves of modules along `v`.
* `WeightDuality.compareRestriction J v c`: the comparison of the restrictions to `c` and to `v c`.
* `WeightDuality.IsInducedOver v c N`: the sheaf `N` comes from `C` over `c`.

## Main results

* `WeightDuality.IsInducedOver.isIso`: such a sheaf is determined by its restriction to `C`.
-/

open CategoryTheory Limits Opposite WebsterWilliamson MonoidalCategory

noncomputable section

namespace WeightDuality

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {K L L' : Sheaf J (ModuleCat.{0} R)} {X : C}

/-- The map between restrictions that belongs to a composite. -/
theorem restrictedApp_comp (ψ : ((extendedRestriction J R).obj X).obj K ⟶ L) (χ : L ⟶ L') {Y : C}
    (f : Y ⟶ X) (s : K.obj.obj (op Y)) : restrictedApp (restrictedMapsEquiv X K L' (ψ ≫ χ)) f s =
      χ.hom.app (op Y) (restrictedApp (restrictedMapsEquiv X K L ψ) f s) := by
  rw [restrictedApp_restrictedMapsEquiv, restrictedApp_restrictedMapsEquiv]
  rfl

/-- Maps from the restriction of a sheaf to an object are equal, if they agree on all sections. -/
theorem extendedRestriction_hom_ext {ψ ψ' : ((extendedRestriction J R).obj X).obj K ⟶ L}
    (h : ∀ {Y : C} (f : Y ⟶ X) (s : K.obj.obj (op Y)), restrictedApp (restrictedMapsEquiv X K L ψ)
      f s = restrictedApp (restrictedMapsEquiv X K L ψ') f s) : ψ = ψ' :=
  (restrictedMapsEquiv X K L).injective (NatTrans.ext (funext fun Y ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ h Y.unop.hom s)))

end

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} (v : C ⥤ D)
  [v.IsContinuous J K] {R : Type} [CommRing R]

section

variable {v} {P Q : Dᵒᵖ ⥤ ModuleCat.{0} R} {c : C}

/-- The restriction of a map between presheaves on the objects over `v c` to the objects over
`c`. -/
def restrictOver (β : (Over.forget (v.obj c)).op ⋙ P ⟶ (Over.forget (v.obj c)).op ⋙ Q) :
    (Over.forget c).op ⋙ v.op ⋙ P ⟶ (Over.forget c).op ⋙ v.op ⋙ Q :=
  Functor.whiskerLeft (Over.post v).op β

omit [EssentiallySmall.{0} C] [EssentiallySmall.{0} D] in
theorem restrictedApp_restrictOver
    (β : (Over.forget (v.obj c)).op ⋙ P ⟶ (Over.forget (v.obj c)).op ⋙ Q) {b : C} (f : b ⟶ c)
    (s : P.obj (op (v.obj b))) :
    restrictedApp (restrictOver β) f s = restrictedApp β (v.map f) s := rfl

end

variable (J K R) in
/-- The restriction of sheaves along a functor `v`. -/
abbrev siteRestriction : Sheaf K (ModuleCat.{0} R) ⥤ Sheaf J (ModuleCat.{0} R) :=
  v.sheafPushforwardContinuous (ModuleCat.{0} R) J K

variable (J) (c : C)

/-- The comparison of the restriction of a sheaf to `c`, on the smaller site, with that to `v c`. -/
def compareApp (N : Sheaf K (ModuleCat.{0} R)) :
    ((extendedRestriction J R).obj c).obj ((siteRestriction J K v R).obj N) ⟶
      (siteRestriction J K v R).obj (((extendedRestriction K R).obj (v.obj c)).obj N) :=
  (restrictedMapsEquiv c ((siteRestriction J K v R).obj N) ((siteRestriction J K v R).obj
    (((extendedRestriction K R).obj (v.obj c)).obj N))).symm
      (restrictOver (restrictedMapsEquiv (v.obj c) N _ (𝟙 _)))

theorem restrictedApp_compareApp (N : Sheaf K (ModuleCat.{0} R)) {b : C} (f : b ⟶ c)
    (s : N.obj.obj (op (v.obj b))) :
    restrictedApp (restrictedMapsEquiv c ((siteRestriction J K v R).obj N)
      ((siteRestriction J K v R).obj (((extendedRestriction K R).obj (v.obj c)).obj N))
        (compareApp J v c N)) f s =
      restrictedApp (restrictedMapsEquiv (v.obj c) N
        (((extendedRestriction K R).obj (v.obj c)).obj N) (𝟙 _)) (v.map f) s := by
  have h : restrictedMapsEquiv c _ _ (compareApp J v c N) =
      restrictOver (restrictedMapsEquiv (v.obj c) N _ (𝟙 _)) := LinearEquiv.apply_symm_apply _ _
  exact congrArg (fun β ↦ restrictedApp β f s) h

theorem restrictedApp_compareApp_comp {N I : Sheaf K (ModuleCat.{0} R)}
    (ψ : ((extendedRestriction K R).obj (v.obj c)).obj N ⟶ I) {b : C} (f : b ⟶ c)
    (s : N.obj.obj (op (v.obj b))) :
    restrictedApp (restrictedMapsEquiv c ((siteRestriction J K v R).obj N)
      ((siteRestriction J K v R).obj I)
        (compareApp J v c N ≫ (siteRestriction J K v R).map ψ)) f s =
      restrictedApp (restrictedMapsEquiv (v.obj c) N I ψ) (v.map f) s := by
  refine (restrictedApp_comp (K := (siteRestriction J K v R).obj N) (compareApp J v c N)
    ((siteRestriction J K v R).map ψ) f s).trans ?_
  refine (congrArg (ψ.hom.app (op (v.obj b))) (restrictedApp_compareApp J v c N f s)).trans ?_
  exact (restrictedApp_comp (𝟙 _) ψ (v.map f) s).symm.trans
    (congrArg (fun ψ ↦ restrictedApp (restrictedMapsEquiv (v.obj c) N I ψ) (v.map f) s)
      (Category.id_comp ψ))

/-- The comparison of the restrictions to `c`, on the smaller site, with those to `v c`. -/
def compareRestriction : siteRestriction J K v R ⋙ (extendedRestriction J R).obj c ⟶
    (extendedRestriction K R).obj (v.obj c) ⋙ siteRestriction J K v R where
  app N := compareApp J v c N
  naturality {N N'} φ := extendedRestriction_hom_ext fun {b} f s ↦ by
    let T := (extendedRestriction K R).obj (v.obj c)
    have h₃ := restrictedApp_extendedRestriction_map φ (𝟙 (T.obj N')) (v.map f) s
    rw [Category.comp_id] at h₃
    exact (restrictedApp_extendedRestriction_map ((siteRestriction J K v R).map φ)
      (compareApp J v c N') f s).trans ((restrictedApp_compareApp J v c N' f _).trans
        (h₃.symm.trans (restrictedApp_compareApp_comp J v c (T.map φ) f s).symm))

/-- A sheaf comes from the site `C` over `c`, if the maps from its restriction to `v c` to the
restrictions of sheaves are the maps between the restrictions to the objects over `c`. -/
def IsInducedOver (N : Sheaf K (ModuleCat.{0} R)) : Prop :=
  ∀ I : Sheaf K (ModuleCat.{0} R), Function.Bijective
    (restrictOver : ((Over.forget (v.obj c)).op ⋙ N.obj ⟶ (Over.forget (v.obj c)).op ⋙ I.obj) → _)

variable {J v c}

/-- If a sheaf comes from the smaller site, then its restriction to `v c` is the image of that to
`c` under the left adjoint of the restriction. -/
theorem IsInducedOver.isIso {L : Sheaf J (ModuleCat.{0} R) ⥤ Sheaf K (ModuleCat.{0} R)}
    (adj : L ⊣ siteRestriction J K v R) {N : Sheaf K (ModuleCat.{0} R)} (hN : IsInducedOver v c N) :
    IsIso ((counitSquare adj (compareRestriction J v c)).app N) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro I
  let e := (restrictedMapsEquiv c ((siteRestriction J K v R).obj N)
    ((siteRestriction J K v R).obj I)).toEquiv
  rw [← ((adj.homEquiv _ _).trans e).comp_bijective]
  refine (congrArg Function.Bijective (funext fun ψ ↦ ?_)).mpr
    ((hN I).comp (restrictedMapsEquiv (v.obj c) N I).bijective)
  have h : adj.homEquiv _ _ ((counitSquare adj (compareRestriction J v c)).app N ≫ ψ) =
      compareApp J v c N ≫ (siteRestriction J K v R).map ψ := by
    refine (adj.homEquiv _ _).symm.injective ?_
    rw [Equiv.symm_apply_apply, adj.homEquiv_counit, L.map_comp, Category.assoc]
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (adj.counit.naturality ψ).symm)
  exact (congrArg e h).trans (NatTrans.ext (funext fun b ↦ ModuleCat.hom_ext
    (LinearMap.ext fun s ↦ restrictedApp_compareApp_comp J v c ψ b.unop.hom s)))

end WeightDuality
