/-
Stalks of inverse images of sheafified presheaves.
-/
import Canon.TopologicalTheories.SkeinFloer.CochainSheaf
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm

/-!
# Stalks of inverse images of sheafified presheaves

For a map `i : P → U` and a presheaf `F` on `U` the sheaf `i⁻¹ F⁺` on `P` has at `x` the stalk of
`F` at `i x`: every element of the stalk is the germ of a value of `F` on a neighbourhood of `i x`,
and such a germ is zero exactly when the value is zero on a smaller neighbourhood.

## Main definitions

* `FarTopology.SkeinFloer.restrictedSheafify`: the functor `F ↦ i⁻¹ F⁺`.
* `FarTopology.SkeinFloer.sheafifiedSection`: the section of `i⁻¹ F⁺` given by a value of `F`.

## Main results

* `FarTopology.SkeinFloer.exists_germ_sheafifiedSection_eq`.
* `FarTopology.SkeinFloer.germ_sheafifiedSection_eq_zero_iff`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U P : TopCat.{0}}

/-- Sheafification is left exact. -/
instance sheafify_preservesFiniteLimits (U : TopCat.{0}) :
    PreservesFiniteLimits (sheafify k U) :=
  inferInstanceAs
    (PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology U) (ModuleCat.{0} k)))

/-- Sheafification preserves finite colimits. -/
instance sheafify_preservesFiniteColimits (U : TopCat.{0}) :
    PreservesFiniteColimits (sheafify k U) :=
  ⟨fun _ _ _ => ⟨fun {K} =>
    ((sheafifyAdjunction k U).leftAdjoint_preservesColimits.preservesColimitsOfShape
      ).preservesColimit
      (K := K)⟩⟩

variable (i : P ⟶ U)

/-- The inverse image along `i` of the sheafification. -/
abbrev restrictedSheafify : U.Presheaf (ModuleCat.{0} k) ⥤ P.Sheaf (ModuleCat.{0} k) :=
  sheafify k U ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) i

/-- The map of a presheaf to the direct image of the inverse image of its sheafification. -/
def sheafifiedUnit (F : U.Presheaf (ModuleCat.{0} k)) :
    F ⟶ (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).obj
      ((restrictedSheafify k i).obj F).obj :=
  (sheafifyAdjunction k U).unit.app F ≫
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.app
      ((sheafify k U).obj F)).hom

/-- The section over `i⁻¹V` of the inverse image of a sheafification given by a value on `V`. -/
def sheafifiedSection (F : U.Presheaf (ModuleCat.{0} k)) (V : Opens U) :
    F.obj (op V) ⟶ ((restrictedSheafify k i).obj F).presheaf.obj (op ((Opens.map i).obj V)) :=
  (sheafifiedUnit k i F).app (op V)

variable {k i}

/-- Sections given by values commute with restriction. -/
theorem sheafifiedSection_res (F : U.Presheaf (ModuleCat.{0} k)) {V W : Opens U} (h : W ≤ V)
    (a : F.obj (op V)) :
    sheafifiedSection k i F W (F.map (homOfLE h).op a) =
      ((restrictedSheafify k i).obj F).presheaf.map ((Opens.map i).map (homOfLE h)).op
        (sheafifiedSection k i F V a) :=
  ConcreteCategory.congr_hom ((sheafifiedUnit k i F).naturality (homOfLE h).op) a

/-- The unit is natural in the presheaf. -/
theorem sheafifiedUnit_naturality {F F' : U.Presheaf (ModuleCat.{0} k)} (η : F ⟶ F') :
    η ≫ sheafifiedUnit k i F' = sheafifiedUnit k i F ≫
      (TopCat.Presheaf.pushforward (ModuleCat.{0} k) i).map ((restrictedSheafify k i).map η).hom :=
  by
  have h₁ := (sheafifyAdjunction k U).unit.naturality η
  have h₂ := congrArg (·.hom)
    ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i).unit.naturality
      ((sheafify k U).map η))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- Sections given by values are natural in the presheaf. -/
theorem map_sheafifiedSection {F F' : U.Presheaf (ModuleCat.{0} k)} (η : F ⟶ F') (V : Opens U)
    (a : F.obj (op V)) :
    ((restrictedSheafify k i).map η).hom.app (op ((Opens.map i).obj V))
        (sheafifiedSection k i F V a) = sheafifiedSection k i F' V (η.app (op V) a) :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (sheafifiedUnit_naturality (k := k) (i := i) η) (op V)) a).symm

variable (k i)

/-- The stalk of a presheaf at `i x` maps to the stalk at `x` of `i⁻¹` of its sheafification. -/
def sheafifiedStalkHom (F : U.Presheaf (ModuleCat.{0} k)) (x : P) :
    F.stalk (i x) ⟶ ((restrictedSheafify k i).obj F).presheaf.stalk x :=
  stalkTranspose i (sheafifiedUnit k i F) x

/-- The stalk at `x` of the inverse image of a sheafification is that of the presheaf at `i x`. -/
theorem isIso_sheafifiedStalkHom (F : U.Presheaf (ModuleCat.{0} k)) (x : P) :
    IsIso (sheafifiedStalkHom k i F x) := by
  have h : sheafifiedStalkHom k i F x =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) (i x)).map
        (toSheafify (Opens.grothendieckTopology U) F) ≫
          pullbackStalkHom i ((sheafify k U).obj F) x :=
    comp_stalkTranspose (g := i) _ _ x
  rw [h]
  exact IsIso.comp_isIso' (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso (i x) _ F)
    (isIso_pullbackStalkHom i _ x)

variable {k i}

/-- The germ of a section given by a value. -/
theorem germ_sheafifiedSection (F : U.Presheaf (ModuleCat.{0} k)) (V : Opens U) {x : P}
    (hx : i x ∈ V) (a : F.obj (op V)) :
    ((restrictedSheafify k i).obj F).presheaf.germ ((Opens.map i).obj V) x hx
        (sheafifiedSection k i F V a) =
      sheafifiedStalkHom k i F x (F.germ V (i x) hx a) :=
  (ConcreteCategory.congr_hom (germ_stalkTranspose (sheafifiedUnit k i F) x V hx) a).symm

/-- Every stalk element is the germ of a section given by a value. -/
theorem exists_germ_sheafifiedSection_eq (F : U.Presheaf (ModuleCat.{0} k)) (x : P)
    (s : ((restrictedSheafify k i).obj F).presheaf.stalk x) :
    ∃ (V : Opens U) (hx : i x ∈ V) (a : F.obj (op V)),
      ((restrictedSheafify k i).obj F).presheaf.germ ((Opens.map i).obj V) x hx
        (sheafifiedSection k i F V a) = s := by
  have := isIso_sheafifiedStalkHom k i F x
  obtain ⟨t, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2 s
  obtain ⟨V, hx, a, rfl⟩ := F.exists_germ_eq t
  exact ⟨V, hx, a, germ_sheafifiedSection F V hx a⟩

/-- The germ of a section given by a value is zero exactly when the value vanishes near `i x`. -/
theorem germ_sheafifiedSection_eq_zero_iff (F : U.Presheaf (ModuleCat.{0} k)) (V : Opens U) {x : P}
    (hx : i x ∈ V) (a : F.obj (op V)) :
    ((restrictedSheafify k i).obj F).presheaf.germ ((Opens.map i).obj V) x hx
        (sheafifiedSection k i F V a) = 0 ↔
      ∃ (W : Opens U) (h : W ≤ V), i x ∈ W ∧ F.map (homOfLE h).op a = 0 := by
  rw [germ_sheafifiedSection]
  have := isIso_sheafifiedStalkHom k i F x
  have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 this).1
  refine ⟨fun h => ?_, fun ⟨W, h, hxW, ha⟩ => ?_⟩
  · obtain ⟨W, hxW, i₁, i₂, he⟩ :=
      F.germ_eq (i x) hx hx a 0 ((hinj (h.trans (map_zero _).symm)).trans (map_zero _).symm)
    exact ⟨W, i₁.le, hxW, he.trans (map_zero _)⟩
  · rw [← F.germ_res_apply (homOfLE h) (i x) hxW a, ha, map_zero, map_zero]

/-- The inverse image of a sheafification is zero when values vanish near every point. -/
theorem isZero_restrictedSheafify (F : U.Presheaf (ModuleCat.{0} k))
    (h : ∀ (x : P) (V : Opens U), i x ∈ V → ∀ a : F.obj (op V),
      ∃ (W : Opens U) (hW : W ≤ V), i x ∈ W ∧ F.map (homOfLE hW).op a = 0) :
    IsZero ((restrictedSheafify k i).obj F) := by
  rw [IsZero.iff_id_eq_zero]
  refine CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun W => ?_))
  ext s
  refine TopCat.Presheaf.section_ext ((restrictedSheafify k i).obj F) W.unop _ _ fun x hx => ?_
  obtain ⟨V, hxV, a, ha⟩ := exists_germ_sheafifiedSection_eq F x
    (((restrictedSheafify k i).obj F).presheaf.germ W.unop x hx s)
  have h0 := ha.symm.trans ((germ_sheafifiedSection_eq_zero_iff F V hxV a).2 (h x V hxV a))
  change ((restrictedSheafify k i).obj F).presheaf.germ W.unop x hx s = _
  rw [h0]
  exact (map_zero _).symm

end FarTopology.SkeinFloer

end
