import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.MicrolocalSheaf.Manifold.RelativeMap
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Transfer of supported stalks along a functor on open sets

A continuous functor `Φ` between the posets of open sets has a left adjoint `G` of the functor
`F ↦ F ∘ Φ` on sheaves. `G` sends `k_V` to `k_{Φ V}`, so by adjunction relative classes of a
right adjoint of `G` are relative classes on the sets `Φ V`. This is used for the images along an
open embedding and for the preimages along a closed embedding.

## Main results

* `MicrolocalSheaf.sheafPullbackOpenSheafIso`, `MicrolocalSheaf.sheafPullbackRelativeIso`.
* `MicrolocalSheaf.supportStalkVanishes_mapDerived_iff`.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace MicrolocalSheaf

variable {k : Type u} [Ring k] {X Y : TopCat.{u}} (Φ : Opens X ⥤ Opens Y)
  [Φ.IsContinuous (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)]

variable (k) in
/-- The left adjoint of restriction of sheaves of modules along `Φ`. -/
abbrev sheafPullbackFunctor :
    TopCat.Sheaf (ModuleCat.{u} k) X ⥤ TopCat.Sheaf (ModuleCat.{u} k) Y :=
  Φ.sheafPullback (ModuleCat.{u} k) (Opens.grothendieckTopology X) (Opens.grothendieckTopology Y)

variable (k) in
/-- Restriction of sheaves of modules along `Φ`. -/
abbrev sheafRestrictFunctor :
    TopCat.Sheaf (ModuleCat.{u} k) Y ⥤ TopCat.Sheaf (ModuleCat.{u} k) X :=
  Φ.sheafPushforwardContinuous (ModuleCat.{u} k) (Opens.grothendieckTopology X)
    (Opens.grothendieckTopology Y)

variable (k) in
/-- The adjunction of the two functors along `Φ`. -/
def sheafPullbackRestrictAdjunction : sheafPullbackFunctor k Φ ⊣ sheafRestrictFunctor k Φ :=
  Φ.sheafAdjunctionContinuous (ModuleCat.{u} k) _ _

instance sheafRestrictFunctor_additive : (sheafRestrictFunctor k Φ).Additive where
  map_add := by intros; exact ObjectProperty.hom_ext _ (by ext; rfl)

instance sheafPullbackFunctor_additive : (sheafPullbackFunctor k Φ).Additive :=
  (sheafPullbackRestrictAdjunction k Φ).left_adjoint_additive

instance sheafPullbackFunctor_isLeftAdjoint : (sheafPullbackFunctor k Φ).IsLeftAdjoint :=
  (sheafPullbackRestrictAdjunction k Φ).isLeftAdjoint

instance sheafPullbackFunctor_preservesFiniteColimits :
    PreservesFiniteColimits (sheafPullbackFunctor k Φ) :=
  have := (sheafPullbackRestrictAdjunction k Φ).leftAdjoint_preservesColimits.{0, 0}
  inferInstance

/-- Morphisms out of `k_{Φ V}` are morphisms out of the image of `k_V`. -/
def openSheafHomEquiv (V : Opens X) (F : TopCat.Sheaf (ModuleCat.{u} k) Y) :
    ((openSheafFunctor k).obj (Φ.obj V) ⟶ F) ≃
      ((sheafPullbackFunctor k Φ).obj ((openSheafFunctor k).obj V) ⟶ F) :=
  (openSheafEquiv (Φ.obj V) F).trans
    ((openSheafEquiv V ((sheafRestrictFunctor k Φ).obj F)).symm.trans
      ((sheafPullbackRestrictAdjunction k Φ).homEquiv _ F).symm)

/-- The correspondence commutes with postcomposition. -/
theorem openSheafHomEquiv_comp (V : Opens X) {F F' : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (g : (openSheafFunctor k).obj (Φ.obj V) ⟶ F) (φ : F ⟶ F') :
    openSheafHomEquiv Φ V F' (g ≫ φ) = openSheafHomEquiv Φ V F g ≫ φ := by
  refine (congrArg ((sheafPullbackRestrictAdjunction k Φ).homEquiv _ F').symm ?_).trans
    ((sheafPullbackRestrictAdjunction k Φ).homEquiv_naturality_right_symm
      ((openSheafEquiv V ((sheafRestrictFunctor k Φ).obj F)).symm (openSheafEquiv _ F g)) φ)
  apply (openSheafEquiv V _).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (openSheafEquiv_comp V _ _).symm)
  erw [Equiv.apply_symm_apply]
  exact openSheafEquiv_comp _ g φ

/-- The correspondence commutes with the maps of inclusions. -/
theorem openSheafHomEquiv_map_comp {W V : Opens X} (i : W ⟶ V)
    {F : TopCat.Sheaf (ModuleCat.{u} k) Y}
    (g : (openSheafFunctor k).obj (Φ.obj V) ⟶ F) :
    openSheafHomEquiv Φ W F ((openSheafFunctor k).map (Φ.map i) ≫ g) =
      (sheafPullbackFunctor k Φ).map ((openSheafFunctor k).map i) ≫ openSheafHomEquiv Φ V F g := by
  refine (congrArg ((sheafPullbackRestrictAdjunction k Φ).homEquiv _ F).symm ?_).trans
    ((sheafPullbackRestrictAdjunction k Φ).homEquiv_naturality_left_symm
      ((openSheafFunctor k).map i)
      ((openSheafEquiv V ((sheafRestrictFunctor k Φ).obj F)).symm (openSheafEquiv _ F g)))
  apply (openSheafEquiv W _).injective
  refine (Equiv.apply_symm_apply _ _).trans (Eq.trans ?_ (openSheafEquiv_map_comp i _).symm)
  erw [Equiv.apply_symm_apply]
  exact openSheafEquiv_map_comp _ g

/-- The left adjoint sends `k_V` to `k_{Φ V}`. -/
def sheafPullbackOpenSheafIso (V : Opens X) :
    (sheafPullbackFunctor k Φ).obj ((openSheafFunctor k).obj V) ≅
      (openSheafFunctor k).obj (Φ.obj V) where
  hom := openSheafHomEquiv Φ V _ (𝟙 _)
  inv := (openSheafHomEquiv Φ V _).symm (𝟙 _)
  hom_inv_id := by rw [← openSheafHomEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (openSheafHomEquiv Φ V _).injective
    rw [openSheafHomEquiv_comp, Equiv.apply_symm_apply, Category.id_comp]

/-- The isomorphism commutes with the maps of inclusions. -/
theorem sheafPullbackOpenSheafIso_naturality {W V : Opens X} (i : W ⟶ V) :
    (sheafPullbackFunctor k Φ).map ((openSheafFunctor k).map i) ≫ (sheafPullbackOpenSheafIso Φ V).hom =
      (sheafPullbackOpenSheafIso Φ W).hom ≫ (openSheafFunctor k).map (Φ.map i) := by
  show (sheafPullbackFunctor k Φ).map ((openSheafFunctor k).map i) ≫ openSheafHomEquiv Φ V _ (𝟙 _) = _
  rw [← openSheafHomEquiv_map_comp, Category.comp_id]
  show _ = openSheafHomEquiv Φ W _ (𝟙 _) ≫ _
  rw [← openSheafHomEquiv_comp, Category.id_comp]

/-- The sheaf `k_{V ∖ Ω}` is zero for empty `V`. -/
theorem isZero_relativeOpenSheaf_of_eq_bot (Ω : Opens Y) {V : Opens Y} (hV : V = ⊥) :
    IsZero (relativeOpenSheaf k Ω V) := by
  subst hV
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (relativeπ k Ω ⊥), comp_zero]
  refine (openSheafEquiv ⊥ _).injective ?_
  have : IsZero ((relativeOpenSheaf k Ω ⊥).obj.obj (op ⊥)) :=
    (TopCat.Sheaf.isTerminalOfEmpty (relativeOpenSheaf k Ω ⊥)).isZero
  exact (ModuleCat.subsingleton_of_isZero this).elim _ _

variable {Ω : Opens X} {Ω' : Opens Y} (hΩ : ∀ V, Φ.obj (V ⊓ Ω) = Φ.obj V ⊓ Ω')

/-- The left adjoint sends `k_{V ∖ Ω}` to `k_{Φ V ∖ Ω'}`. -/
def sheafPullbackRelativeIso (V : Opens X) :
    (sheafPullbackFunctor k Φ).obj (relativeOpenSheaf k Ω V) ≅
      relativeOpenSheaf k Ω' (Φ.obj V) :=
  PreservesCokernel.iso (sheafPullbackFunctor k Φ) _ ≪≫ cokernel.mapIso _ _
    (sheafPullbackOpenSheafIso Φ (V ⊓ Ω) ≪≫
      (openSheafFunctor k).mapIso (eqToIso (hΩ V)))
    (sheafPullbackOpenSheafIso Φ V) (by
      rw [sheafPullbackOpenSheafIso_naturality, Iso.trans_hom, Category.assoc, Functor.mapIso_hom,
        ← Functor.map_comp]
      rfl)

/-- The defining property of the isomorphism. -/
theorem map_relativeπ_comp_sheafPullbackRelativeIso (V : Opens X) :
    (sheafPullbackFunctor k Φ).map (relativeπ k Ω V) ≫ (sheafPullbackRelativeIso Φ hΩ V).hom =
      (sheafPullbackOpenSheafIso Φ V).hom ≫ relativeπ k Ω' (Φ.obj V) := by
  unfold sheafPullbackRelativeIso relativeπ
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (PreservesCokernel.π_iso_hom (sheafPullbackFunctor k Φ) _)).trans
    (cokernel.π_desc _ _ _)

/-- The isomorphisms commute with the maps `k_{W ∖ Ω} ⟶ k_{V ∖ Ω}`. -/
theorem sheafPullbackRelativeIso_naturality {W V : Opens X} (h : W ≤ V) :
    (sheafPullbackFunctor k Φ).map (relativeOpenSheafMap k Ω h) ≫ (sheafPullbackRelativeIso Φ hΩ V).hom =
      (sheafPullbackRelativeIso Φ hΩ W).hom ≫
        relativeOpenSheafMap k Ω' (Φ.map (homOfLE h)).le := by
  rw [← cancel_epi ((sheafPullbackFunctor k Φ).map (relativeπ k Ω W)), ← Functor.map_comp_assoc,
    relativeπ_comp_map, Functor.map_comp_assoc, map_relativeπ_comp_sheafPullbackRelativeIso,
    reassoc_of% (sheafPullbackOpenSheafIso_naturality (k := k) Φ (homOfLE h)),
    reassoc_of% (map_relativeπ_comp_sheafPullbackRelativeIso (k := k) Φ hΩ W),
    relativeπ_comp_map]
  rfl

section Derived

variable {G : TopCat.Sheaf (ModuleCat.{u} k) X ⥤ TopCat.Sheaf (ModuleCat.{u} k) Y}
  {R : TopCat.Sheaf (ModuleCat.{u} k) Y ⥤ TopCat.Sheaf (ModuleCat.{u} k) X}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]
  (adj : G ⊣ R) (eG : G ≅ sheafPullbackFunctor k Φ)
  [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) Y)]

/-- Relative classes of `R F` on `V` are relative classes of `F` on `Φ V`. -/
def relativeClassEquiv (V : Opens X) (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y))
    (i : ℤ) :
    ((DerivedCategory.singleFunctor _ 0).obj (relativeOpenSheaf k Ω' (Φ.obj V)) ⟶ F⟦i⟧) ≃
      ((DerivedCategory.singleFunctor _ 0).obj (relativeOpenSheaf k Ω V) ⟶
        (R.mapDerivedCategory.obj F)⟦i⟧) :=
  (((G.mapDerivedCategorySingleFunctor 0).app (relativeOpenSheaf k Ω V) ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso
        (eG.app _ ≪≫ sheafPullbackRelativeIso Φ hΩ V)).homFromEquiv.symm).trans
    ((adj.mapDerived.homEquiv _ _).trans ((R.mapDerivedCategory.commShiftIso i).app F).homToEquiv)

/-- The correspondence commutes with restriction to a smaller open set. -/
theorem relativeClassEquiv_naturality {W V : Opens X} (h : W ≤ V)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) (i : ℤ)
    (s : (DerivedCategory.singleFunctor _ 0).obj (relativeOpenSheaf k Ω' (Φ.obj V)) ⟶ F⟦i⟧) :
    (DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω h) ≫
        relativeClassEquiv Φ hΩ adj eG V F i s =
      relativeClassEquiv Φ hΩ adj eG W F i ((DerivedCategory.singleFunctor _ 0).map
        (relativeOpenSheafMap k Ω' (Φ.map (homOfLE h)).le) ≫ s) := by
  simp only [relativeClassEquiv, Equiv.trans_apply, Iso.homFromEquiv_symm_apply,
    Iso.homToEquiv_apply, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Functor.map_comp]
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_left]
  congr 2
  rw [← Category.assoc]
  erw [(G.mapDerivedCategorySingleFunctor 0).hom.naturality (relativeOpenSheafMap k Ω h)]
  simp only [Functor.comp_map, Category.assoc, Iso.app_hom]
  rw [← Functor.map_comp_assoc, eG.hom.naturality, Functor.map_comp_assoc,
    ← Functor.map_comp_assoc (f := (sheafPullbackFunctor k Φ).map _),
    sheafPullbackRelativeIso_naturality, Functor.map_comp_assoc]

/-- The zero class corresponds to the zero class. -/
theorem relativeClassEquiv_zero (V : Opens X)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) (i : ℤ) :
    relativeClassEquiv Φ hΩ adj eG V F i 0 = 0 := by
  simp [relativeClassEquiv, Adjunction.homEquiv_unit]

include hΩ adj eG in
/-- The supported stalk of `R F` at `x` vanishes exactly when that of `F` at `y` does, if the sets
`Φ V` with `x ∈ V` form a neighbourhood basis of `y`. -/
theorem supportStalkVanishes_mapDerived_iff {x : X} {y : Y} (hmem : ∀ V, x ∈ V ↔ y ∈ Φ.obj V)
    (hbasis : ∀ W : Opens Y, y ∈ W → ∃ V : Opens X, x ∈ V ∧ Φ.obj V ≤ W)
    (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) :
    SupportStalkVanishes Ω x (R.mapDerivedCategory.obj F) ↔ SupportStalkVanishes Ω' y F := by
  constructor
  · intro h i W hyW s
    obtain ⟨V, hxV, hVW⟩ := hbasis W hyW
    obtain ⟨V', hV', hxV', hs⟩ := h i V hxV (relativeClassEquiv Φ hΩ adj eG V F i
      ((DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω' hVW) ≫ s))
    rw [relativeClassEquiv_naturality, ← relativeClassEquiv_zero Φ hΩ adj eG V' F i,
      EmbeddingLike.apply_eq_iff_eq, ← Functor.map_comp_assoc, relativeOpenSheafMap_comp] at hs
    exact ⟨Φ.obj V', _, (hmem V').1 hxV', hs⟩
  · intro h i V hxV s
    obtain ⟨W, hW, hyW, hs⟩ := h i (Φ.obj V) ((hmem V).1 hxV)
      ((relativeClassEquiv Φ hΩ adj eG V F i).symm s)
    obtain ⟨V', hxV', hV'W⟩ := hbasis W hyW
    refine ⟨V ⊓ V', inf_le_left, ⟨hxV, hxV'⟩, ?_⟩
    rw [← (relativeClassEquiv Φ hΩ adj eG V F i).apply_symm_apply s,
      relativeClassEquiv_naturality, ← relativeClassEquiv_zero Φ hΩ adj eG _ F i,
      EmbeddingLike.apply_eq_iff_eq,
      ← relativeOpenSheafMap_comp Ω' ((Φ.map (homOfLE inf_le_right)).le.trans hV'W) hW,
      Functor.map_comp_assoc, hs, comp_zero]

include hΩ adj eG in
/-- The supported stalk of `R F` vanishes at a point with a neighbourhood that `Φ` sends to the
empty set. -/
theorem supportStalkVanishes_mapDerived_of_eq_bot {x : X} {V₀ : Opens X} (hx : x ∈ V₀)
    (h₀ : Φ.obj V₀ = ⊥) (F : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) Y)) :
    SupportStalkVanishes Ω x (R.mapDerivedCategory.obj F) := by
  intro i V hxV s
  refine ⟨V ⊓ V₀, inf_le_left, ⟨hxV, hx⟩, ?_⟩
  have hbot : Φ.obj (V ⊓ V₀) = ⊥ := le_bot_iff.1 ((Φ.map (homOfLE inf_le_right)).le.trans h₀.le)
  rw [← (relativeClassEquiv Φ hΩ adj eG (V ⊓ V₀) F i).apply_symm_apply
      ((DerivedCategory.singleFunctor _ 0).map (relativeOpenSheafMap k Ω inf_le_left) ≫ s),
    ← relativeClassEquiv_zero Φ hΩ adj eG (V ⊓ V₀) F i]
  congr 1
  exact (Functor.map_isZero _ (isZero_relativeOpenSheaf_of_eq_bot Ω' hbot)).eq_of_src _ _

end Derived

end MicrolocalSheaf
