import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.CategoryTheory.Adjunction.Triple
import Mathlib.CategoryTheory.Monad.Adjunction
import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.Topology.Sets.Closeds

/-!
# Cutting sheaves of modules to open and closed subsets

For an open subset `U` the functor `cutOpen U` restricts to `U` and extends by zero, for a closed
subset `C` the functor `cutClosed C` restricts to `C` and pushes forward. Both are exact, come
with natural maps to, resp. from, the identity, and are characterised by their stalks. From the
characterisation: they commute with pullback along continuous maps, cuts compose by intersection,
and complementary cuts form a short exact sequence.
-/

universe u

open CategoryTheory Limits TopologicalSpace Topology Opposite

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}

/-- A sheaf of modules is supported in `S` if its stalks vanish outside `S`. -/
def IsSupportedIn (S : Set X) (G : TopCat.Sheaf (ModuleCat.{u} R) X) : Prop :=
  ∀ x, x ∉ S → IsZero ((moduleStalk R x).obj G)

/-- A morphism of sheaves of modules with isomorphisms on all stalks is an isomorphism. -/
theorem isIso_of_moduleStalk {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (f : F ⟶ G)
    (h : ∀ x, IsIso ((moduleStalk R x).map f)) : IsIso f :=
  haveI : ∀ x : X, IsIso ((Presheaf.stalkFunctor (ModuleCat.{u} R) x).map f.hom) := h
  Presheaf.isIso_of_stalkFunctor_map_iso f

/-- A sheaf of modules supported in a smaller set is supported in a larger one. -/
theorem IsSupportedIn.mono {S T : Set X} {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (h : IsSupportedIn S G) (hST : S ⊆ T) : IsSupportedIn T G :=
  fun x hx ↦ h x fun hxS ↦ hx (hST hxS)

/-- A sheaf of modules with vanishing stalks is zero. -/
theorem isZero_of_isSupportedIn_empty {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (h : IsSupportedIn (∅ : Set X) G) : IsZero G := by
  have : IsIso (0 : G ⟶ G) := isIso_of_moduleStalk _ fun x ↦
    ⟨0, (h x id).eq_of_src _ _, (h x id).eq_of_src _ _⟩
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (0 : G ⟶ G), zero_comp]

/-- Pullback turns a support into its preimage. -/
theorem IsSupportedIn.pullback {S : Set Y} {G : TopCat.Sheaf (ModuleCat.{u} R) Y}
    (h : IsSupportedIn S G) (f : X ⟶ Y) :
    IsSupportedIn (f ⁻¹' S) ((Sheaf.pullback (ModuleCat.{u} R) f).obj G) :=
  fun x hx ↦ (h (f x) hx).of_iso ((pullbackStalkIso f x).app G)

/-! ### Open cuts -/

/-- Restricting a push-forward along an open embedding gives the sheaf back. -/
def pushforwardRestrictIso {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    pushforward (ModuleCat.{u} R) j ⋙ openRestrict hj ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun G ↦ ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun V ↦ G.obj.mapIso (eqToIso (congrArg op
        (Opens.ext (hj.injective.preimage_image V.unop) :
          (Opens.map j).obj (hj.functor.obj V.unop) = V.unop))))
      (fun {V W} i ↦ by
        change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
        rw [← G.obj.map_comp, ← G.obj.map_comp]
        rfl)))
    (fun g ↦ ObjectProperty.hom_ext _ (by
      ext V : 2
      exact (g.hom.naturality _).symm))

/-- The counit of pullback and push-forward along an open embedding is an isomorphism. -/
theorem isIso_openCounit {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    IsIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) j).counit :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) j).isIso_counit_of_iso
    (Functor.isoWhiskerLeft _ (hj.sheafPullbackIso (ModuleCat.{u} R)) ≪≫ pushforwardRestrictIso hj)

/-- The unit of extension by zero and pullback along an open embedding is an isomorphism. -/
theorem isIso_extendByZeroUnit {j : X ⟶ Y} (hj : IsOpenEmbedding j) :
    IsIso (extendByZeroAdjunction (R := R) hj).unit :=
  (Adjunction.Triple.mk (extendByZeroAdjunction (R := R) hj)
    (pullbackPushforwardAdjunction (ModuleCat.{u} R) j)).isIso_unit_iff_isIso_counit.2
    (isIso_openCounit hj)

variable (R) in
/-- The open cut: restriction to an open subset followed by extension by zero. -/
def cutOpen (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  pullback (ModuleCat.{u} R) U.inclusion' ⋙ extendByZero U.isOpenEmbedding

instance cutOpen_additive (U : Opens X) : (cutOpen R U).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance cutOpen_preservesFiniteLimits (U : Opens X) : PreservesFiniteLimits (cutOpen R U) :=
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

instance cutOpen_preservesFiniteColimits (U : Opens X) : PreservesFiniteColimits (cutOpen R U) :=
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

variable (R) in
/-- The map from the open cut of a sheaf to the sheaf. -/
def cutOpenMap (U : Opens X) : cutOpen R U ⟶ 𝟭 _ :=
  (extendByZeroAdjunction U.isOpenEmbedding).counit

/-- An open cut is supported in the open subset. -/
theorem isSupportedIn_cutOpen (U : Opens X) (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsSupportedIn (U : Set X) ((cutOpen R U).obj G) :=
  fun x hx ↦ isZero_extendByZero_stalk U.isOpenEmbedding
    (fun ⟨z, hz⟩ ↦ hx (by rw [← hz]; exact z.2)) _

/-- On the open subset, the map from the open cut is an isomorphism on stalks. -/
theorem isIso_stalk_cutOpenMap (U : Opens X) {x : X} (hx : x ∈ U)
    (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsIso ((moduleStalk R x).map ((cutOpenMap R U).app G)) := by
  let adj := extendByZeroAdjunction (R := R) U.isOpenEmbedding
  have := isIso_extendByZeroUnit (R := R) U.isOpenEmbedding
  have h : IsIso ((pullback (ModuleCat.{u} R) U.inclusion').map (adj.counit.app G)) :=
    have : IsIso (adj.unit.app ((pullback (ModuleCat.{u} R) U.inclusion').obj G) ≫
        (pullback (ModuleCat.{u} R) U.inclusion').map (adj.counit.app G)) := by
      rw [adj.right_triangle_components]; exact IsIso.id _
    IsIso.of_isIso_comp_left (adj.unit.app _) _
  have h' : IsIso ((moduleStalk R (⟨x, hx⟩ : U)).map
      ((pullback (ModuleCat.{u} R) U.inclusion').map (adj.counit.app G))) := inferInstance
  exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) U.inclusion' ⟨x, hx⟩)
    (adj.counit.app G)).1 h'

/-- A sheaf supported in an open subset is its own open cut. -/
theorem isIso_cutOpenMap (U : Opens X) {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (h : IsSupportedIn (U : Set X) G) : IsIso ((cutOpenMap R U).app G) :=
  isIso_of_moduleStalk _ fun x ↦ by
    by_cases hx : x ∈ U
    · exact isIso_stalk_cutOpenMap U hx G
    · exact ⟨0, (isSupportedIn_cutOpen U G x hx).eq_of_src _ _, (h x hx).eq_of_src _ _⟩

/-- A map to a sheaf `G` from one supported in `U`, bijective on the stalks in `U`, identifies
the source with the open cut of `G`. -/
theorem isIso_cutOpen_map (U : Opens X) {H G : TopCat.Sheaf (ModuleCat.{u} R) X} (φ : H ⟶ G)
    (hφ : ∀ x ∈ U, IsIso ((moduleStalk R x).map φ)) : IsIso ((cutOpen R U).map φ) :=
  isIso_of_moduleStalk _ fun x ↦ by
    by_cases hx : x ∈ U
    · have := hφ x hx
      have := isIso_stalk_cutOpenMap U hx H
      have := isIso_stalk_cutOpenMap U hx G
      have : IsIso ((moduleStalk R x).map ((cutOpen R U).map φ) ≫
          (moduleStalk R x).map ((cutOpenMap R U).app G)) := by
        rw [← Functor.map_comp, (cutOpenMap R U).naturality φ, Functor.map_comp]
        exact inferInstanceAs (IsIso (_ ≫ (moduleStalk R x).map φ))
      exact IsIso.of_isIso_comp_right _ ((moduleStalk R x).map ((cutOpenMap R U).app G))
    · exact ⟨0, (isSupportedIn_cutOpen U H x hx).eq_of_src _ _,
        (isSupportedIn_cutOpen U G x hx).eq_of_src _ _⟩

/-- A functor with values supported in `U`, mapping to `T` bijectively on stalks in `U`, is the
open cut of `T`. -/
def cutOpenIsoOfStalk (U : Opens X) {C : Type*} [Category* C]
    {S T : C ⥤ TopCat.Sheaf (ModuleCat.{u} R) X} (α : S ⟶ T)
    (hS : ∀ c, IsSupportedIn (U : Set X) (S.obj c))
    (hα : ∀ c, ∀ x ∈ U, IsIso ((moduleStalk R x).map (α.app c))) :
    S ≅ T ⋙ cutOpen R U :=
  NatIso.ofComponents
    (fun c ↦ haveI := isIso_cutOpenMap U (hS c)
      haveI := isIso_cutOpen_map U (α.app c) (hα c)
      (asIso ((cutOpenMap R U).app (S.obj c))).symm ≪≫ asIso ((cutOpen R U).map (α.app c)))
    (fun {c d} g ↦ by
      have := isIso_cutOpenMap U (hS c)
      have := isIso_cutOpenMap U (hS d)
      dsimp
      rw [← cancel_epi ((cutOpenMap R U).app (S.obj c))]
      have hn := (cutOpenMap R U).naturality (S.map g)
      simp only [Functor.id_map] at hn
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
      rw [← reassoc_of% hn, IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp,
        α.naturality])

/-- An open cut commutes with pullback. -/
def cutOpenPullbackIso (f : X ⟶ Y) (U : Opens Y) :
    cutOpen R U ⋙ pullback (ModuleCat.{u} R) f ≅
      pullback (ModuleCat.{u} R) f ⋙ cutOpen R ((Opens.map f).obj U) :=
  cutOpenIsoOfStalk _
    (Functor.whiskerRight (cutOpenMap R U) (pullback (ModuleCat.{u} R) f) ≫
      (Functor.leftUnitor _).hom)
    (fun G ↦ (isSupportedIn_cutOpen U G).pullback f)
    (fun G x hx ↦ by
      have := isIso_stalk_cutOpenMap U (x := f x) hx G
      exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) f x) _).2 (by simpa using this))

/-- Two open cuts compose to the cut by the intersection. -/
def cutOpenCompIso (U V : Opens X) : cutOpen R U ⋙ cutOpen R V ≅ cutOpen R (U ⊓ V) :=
  cutOpenIsoOfStalk _
    (Functor.whiskerLeft (cutOpen R U) (cutOpenMap R V) ≫ (Functor.rightUnitor _).hom ≫
      cutOpenMap R U)
    (fun G x hx ↦ by
      by_cases hV : x ∈ V
      · have := isIso_stalk_cutOpenMap V hV ((cutOpen R U).obj G)
        exact (isSupportedIn_cutOpen U G x fun hU ↦ hx ⟨hU, hV⟩).of_iso
          (asIso ((moduleStalk R x).map ((cutOpenMap R V).app ((cutOpen R U).obj G))))
      · exact isSupportedIn_cutOpen V _ x hV)
    (fun G x hx ↦ by
      have := isIso_stalk_cutOpenMap V hx.2 ((cutOpen R U).obj G)
      have := isIso_stalk_cutOpenMap U hx.1 G
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app,
        Functor.map_comp]
      have : IsIso ((moduleStalk R x).map (𝟙 ((cutOpen R U).obj G))) :=
        @Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.id _)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _
        this inferInstance)) ≪≫ Functor.leftUnitor _

/-! ### Closed cuts -/

/-- The inclusion of a closed subset. -/
abbrev closedIncl (C : Closeds X) : TopCat.of (C : Set X) ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

/-- The inclusion of a closed subset is a closed embedding. -/
theorem isClosedEmbedding_closedIncl (C : Closeds X) : IsClosedEmbedding (closedIncl C) :=
  C.isClosed.isClosedEmbedding_subtypeVal

variable (R) in
/-- The closed cut: restriction to a closed subset followed by push-forward. -/
def cutClosed (C : Closeds X) :
    TopCat.Sheaf (ModuleCat.{u} R) X ⥤ TopCat.Sheaf (ModuleCat.{u} R) X :=
  pullback (ModuleCat.{u} R) (closedIncl C) ⋙ pushforward (ModuleCat.{u} R) (closedIncl C)

instance cutClosed_additive (C : Closeds X) : (cutClosed R C).Additive :=
  inferInstanceAs (_ ⋙ _).Additive

instance cutClosed_preservesFiniteLimits (C : Closeds X) :
    PreservesFiniteLimits (cutClosed R C) :=
  haveI : PreservesFiniteLimits (pushforward (ModuleCat.{u} R) (closedIncl C)) :=
    haveI := (pullbackPushforwardAdjunction (ModuleCat.{u} R)
      (closedIncl C)).rightAdjoint_preservesLimits.{0, 0}
    inferInstance
  inferInstanceAs (PreservesFiniteLimits (_ ⋙ _))

instance cutClosed_preservesFiniteColimits (C : Closeds X) :
    PreservesFiniteColimits (cutClosed R C) :=
  haveI := pushforward_preservesFiniteColimits (R := R) (isClosedEmbedding_closedIncl C)
  inferInstanceAs (PreservesFiniteColimits (_ ⋙ _))

variable (R) in
/-- The map from a sheaf to its closed cut. -/
def cutClosedMap (C : Closeds X) : 𝟭 _ ⟶ cutClosed R C :=
  (pullbackPushforwardAdjunction (ModuleCat.{u} R) (closedIncl C)).unit

/-- A closed cut is supported in the closed subset. -/
theorem isSupportedIn_cutClosed (C : Closeds X) (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsSupportedIn (C : Set X) ((cutClosed R C).obj G) :=
  fun x hx ↦ isZero_pushforward_stalk (isClosedEmbedding_closedIncl C)
    (fun ⟨z, hz⟩ ↦ hx (by rw [← hz]; exact z.2)) _

/-- Push-forward along an inducing map is fully faithful: every open subset of the source is a
preimage. -/
theorem pushforward_map_bijective {i : X ⟶ Y} (hi : IsInducing i)
    (F G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    Function.Bijective ((pushforward (ModuleCat.{u} R) i).map : (F ⟶ G) → _) := by
  have hs : ∀ W : Opens X, ∃ V : Opens Y, (Opens.map i).obj V = W := fun W ↦ by
    obtain ⟨V, hV, hVW⟩ := hi.isOpen_iff.1 W.isOpen
    exact ⟨⟨V, hV⟩, Opens.ext hVW⟩
  constructor
  · intro φ ψ h
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun W ↦ ?_))
    obtain ⟨W⟩ := W
    obtain ⟨V, rfl⟩ := hs W
    exact congrArg (fun η ↦ η.hom.app (op V)) h
  · intro θ
    let a (V : Opens Y) : F.obj.obj (op ((Opens.map i).obj V)) ⟶
        G.obj.obj (op ((Opens.map i).obj V)) := θ.hom.app (op V)
    have nat : ∀ (V V' : Opens Y) (e : V' ≤ V),
        F.obj.map ((Opens.map i).map (homOfLE e)).op ≫ a V' =
          a V ≫ G.obj.map ((Opens.map i).map (homOfLE e)).op :=
      fun V V' e ↦ θ.hom.naturality (homOfLE e).op
    have key : ∀ (V V' : Opens Y) (g : op ((Opens.map i).obj V) ⟶ op ((Opens.map i).obj V')),
        F.obj.map g ≫ a V' = a V ≫ G.obj.map g := fun V V' g ↦ by
      have hm : (Opens.map i).obj (V ⊓ V') = (Opens.map i).obj V' :=
        le_antisymm (fun z hz ↦ hz.2) fun z hz ↦ ⟨g.unop.le hz, hz⟩
      let r : op ((Opens.map i).obj V') ⟶ op ((Opens.map i).obj (V ⊓ V')) :=
        eqToHom (congrArg op hm.symm)
      have e₁ := nat V (V ⊓ V') inf_le_left
      have e₂ := nat V' (V ⊓ V') inf_le_right
      rw [Subsingleton.elim ((Opens.map i).map (homOfLE inf_le_left : V ⊓ V' ⟶ V)).op
        (g ≫ r)] at e₁
      rw [Subsingleton.elim ((Opens.map i).map (homOfLE inf_le_right : V ⊓ V' ⟶ V')).op r] at e₂
      rw [← cancel_mono (G.obj.map r), Category.assoc, ← e₂, ← F.obj.map_comp_assoc, e₁,
        Category.assoc, G.obj.map_comp]
    choose f hf using hs
    refine ⟨ObjectProperty.homMk
      { app := fun W ↦ F.obj.map (eqToHom (congrArg op (hf W.unop).symm)) ≫
          a (f W.unop) ≫ G.obj.map (eqToHom (congrArg op (hf W.unop)))
        naturality := fun W W' i' ↦ ?_ }, ?_⟩
    · let g : op ((Opens.map i).obj (f W.unop)) ⟶ op ((Opens.map i).obj (f W'.unop)) :=
        eqToHom (congrArg op (hf W.unop)) ≫ i' ≫ eqToHom (congrArg op (hf W'.unop).symm)
      have e := congrArg (fun z ↦ F.obj.map (eqToHom (congrArg op (hf W.unop).symm)) ≫ z ≫
        G.obj.map (eqToHom (congrArg op (hf W'.unop)))) (key _ _ g)
      simpa [g, Functor.map_comp, eqToHom_map] using e
    · refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun V ↦ ?_))
      obtain ⟨V⟩ := V
      let g : op ((Opens.map i).obj V) ⟶ op ((Opens.map i).obj (f ((Opens.map i).obj V))) :=
        eqToHom (congrArg op (hf ((Opens.map i).obj V)).symm)
      have e := congrArg (fun z ↦ z ≫ G.obj.map (eqToHom
        (congrArg op (hf ((Opens.map i).obj V))))) (key _ _ g)
      change _ = a V
      refine Eq.trans ?_ (Eq.trans e ?_)
      · simp [g, eqToHom_map]
        rfl
      · simp [g, eqToHom_map]

/-- The counit of pullback and push-forward along an inducing map is an isomorphism. -/
theorem isIso_inducingCounit {i : X ⟶ Y} (hi : IsInducing i) :
    IsIso (pullbackPushforwardAdjunction (ModuleCat.{u} R) i).counit :=
  have : (pushforward (ModuleCat.{u} R) i).Full :=
    ⟨fun θ ↦ (pushforward_map_bijective hi _ _).2 θ⟩
  have : (pushforward (ModuleCat.{u} R) i).Faithful :=
    ⟨fun h ↦ (pushforward_map_bijective hi _ _).1 h⟩
  inferInstance

/-- On the closed subset, the map to the closed cut is an isomorphism on stalks. -/
theorem isIso_stalk_cutClosedMap (C : Closeds X) {x : X} (hx : x ∈ C)
    (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    IsIso ((moduleStalk R x).map ((cutClosedMap R C).app G)) := by
  let adj := pullbackPushforwardAdjunction (ModuleCat.{u} R) (closedIncl C)
  have := isIso_inducingCounit (R := R) (isClosedEmbedding_closedIncl C).isInducing
  have : IsIso ((pullback (ModuleCat.{u} R) (closedIncl C)).map (adj.unit.app G) ≫
      adj.counit.app ((pullback (ModuleCat.{u} R) (closedIncl C)).obj G)) := by
    erw [adj.left_triangle_components]; exact IsIso.id _
  have : IsIso ((pullback (ModuleCat.{u} R) (closedIncl C)).map (adj.unit.app G)) :=
    IsIso.of_isIso_comp_right _ (adj.counit.app _)
  have h' : IsIso ((moduleStalk R (⟨x, hx⟩ : (C : Set X))).map
      ((pullback (ModuleCat.{u} R) (closedIncl C)).map (adj.unit.app G))) := inferInstance
  exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) (closedIncl C) ⟨x, hx⟩)
    (adj.unit.app G)).1 h'

/-- A sheaf supported in a closed subset is its own closed cut. -/
theorem isIso_cutClosedMap (C : Closeds X) {G : TopCat.Sheaf (ModuleCat.{u} R) X}
    (h : IsSupportedIn (C : Set X) G) : IsIso ((cutClosedMap R C).app G) :=
  isIso_of_moduleStalk _ fun x ↦ by
    by_cases hx : x ∈ C
    · exact isIso_stalk_cutClosedMap C hx G
    · exact ⟨0, (h x hx).eq_of_src _ _, (isSupportedIn_cutClosed C G x hx).eq_of_src _ _⟩

/-- A map bijective on the stalks in a closed subset is bijective on closed cuts. -/
theorem isIso_cutClosed_map (C : Closeds X) {H G : TopCat.Sheaf (ModuleCat.{u} R) X} (φ : G ⟶ H)
    (hφ : ∀ x ∈ C, IsIso ((moduleStalk R x).map φ)) : IsIso ((cutClosed R C).map φ) :=
  isIso_of_moduleStalk _ fun x ↦ by
    by_cases hx : x ∈ C
    · have := hφ x hx
      have := isIso_stalk_cutClosedMap C hx H
      have := isIso_stalk_cutClosedMap C hx G
      have : IsIso ((moduleStalk R x).map ((cutClosedMap R C).app G) ≫
          (moduleStalk R x).map ((cutClosed R C).map φ)) := by
        rw [← Functor.map_comp, ← (cutClosedMap R C).naturality φ, Functor.map_comp]
        exact inferInstanceAs (IsIso ((moduleStalk R x).map φ ≫ _))
      exact IsIso.of_isIso_comp_left ((moduleStalk R x).map ((cutClosedMap R C).app G)) _
    · exact ⟨0, (isSupportedIn_cutClosed C G x hx).eq_of_src _ _,
        (isSupportedIn_cutClosed C H x hx).eq_of_src _ _⟩

/-- A functor with values supported in `C`, receiving a map from `T` bijective on stalks in `C`,
is the closed cut of `T`. -/
def cutClosedIsoOfStalk (C : Closeds X) {D : Type*} [Category* D]
    {S T : D ⥤ TopCat.Sheaf (ModuleCat.{u} R) X} (α : T ⟶ S)
    (hS : ∀ c, IsSupportedIn (C : Set X) (S.obj c))
    (hα : ∀ c, ∀ x ∈ C, IsIso ((moduleStalk R x).map (α.app c))) :
    T ⋙ cutClosed R C ≅ S :=
  NatIso.ofComponents
    (fun c ↦ haveI := isIso_cutClosedMap C (hS c)
      haveI := isIso_cutClosed_map C (α.app c) (hα c)
      asIso ((cutClosed R C).map (α.app c)) ≪≫ (asIso ((cutClosedMap R C).app (S.obj c))).symm)
    (fun {c d} g ↦ by
      have := isIso_cutClosedMap C (hS c)
      have := isIso_cutClosedMap C (hS d)
      dsimp
      rw [← cancel_mono ((cutClosedMap R C).app (S.obj d))]
      have hn := (cutClosedMap R C).naturality (S.map g)
      simp only [Functor.id_map] at hn
      simp only [Category.assoc, hn, IsIso.inv_hom_id, Category.comp_id, IsIso.inv_hom_id_assoc]
      rw [← Functor.map_comp, ← Functor.map_comp, α.naturality])

/-- A closed cut commutes with pullback. -/
def cutClosedPullbackIso (f : X ⟶ Y) (C : Closeds Y) :
    pullback (ModuleCat.{u} R) f ⋙ cutClosed R (C.preimage f.hom.continuous) ≅
      cutClosed R C ⋙ pullback (ModuleCat.{u} R) f :=
  cutClosedIsoOfStalk _
    ((Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (cutClosedMap R C) (pullback (ModuleCat.{u} R) f))
    (fun G ↦ (isSupportedIn_cutClosed C G).pullback f)
    (fun G x hx ↦ by
      have := isIso_stalk_cutClosedMap C (x := f x) hx G
      exact (NatIso.isIso_map_iff (pullbackStalkIso (R := R) f x) _).2 (by simpa using this))

/-- Two closed cuts compose to the cut by the intersection. -/
def cutClosedCompIso (C D : Closeds X) :
    cutClosed R (C ⊓ D) ≅ cutClosed R C ⋙ cutClosed R D :=
  (Functor.leftUnitor _).symm ≪≫ cutClosedIsoOfStalk _
    (cutClosedMap R C ≫ (Functor.rightUnitor _).inv ≫
      Functor.whiskerLeft (cutClosed R C) (cutClosedMap R D))
    (fun G x hx ↦ by
      by_cases hD : x ∈ D
      · have := isIso_stalk_cutClosedMap D hD ((cutClosed R C).obj G)
        exact (isSupportedIn_cutClosed C G x fun hC ↦ hx ⟨hC, hD⟩).of_iso
          (asIso ((moduleStalk R x).map ((cutClosedMap R D).app ((cutClosed R C).obj G)))).symm
      · exact isSupportedIn_cutClosed D _ x hD)
    (fun G x hx ↦ by
      have := isIso_stalk_cutClosedMap D hx.2 ((cutClosed R C).obj G)
      have := isIso_stalk_cutClosedMap C hx.1 G
      simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_inv_app,
        Functor.map_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@IsIso.comp_isIso _ _ _ _ _ _ _
        (@Functor.map_isIso _ _ _ _ _ _ _ _ (IsIso.id _)) inferInstance))

/-! ### Mixed cuts and the short exact sequence -/

/-- Open and closed cuts commute. -/
def cutOpenClosedIso (U : Opens X) (C : Closeds X) :
    cutOpen R U ⋙ cutClosed R C ≅ cutClosed R C ⋙ cutOpen R U :=
  cutOpenIsoOfStalk _ (Functor.whiskerRight (cutOpenMap R U) (cutClosed R C) ≫
      (Functor.leftUnitor _).hom)
    (fun G x hx ↦ by
      by_cases hC : x ∈ C
      · have := isIso_stalk_cutClosedMap C hC ((cutOpen R U).obj G)
        exact (isSupportedIn_cutOpen U G x hx).of_iso
          (asIso ((moduleStalk R x).map ((cutClosedMap R C).app ((cutOpen R U).obj G)))).symm
      · exact isSupportedIn_cutClosed C _ x hC)
    (fun G x hx ↦ by
      by_cases hC : x ∈ C
      · have := isIso_stalk_cutClosedMap C hC ((cutOpen R U).obj G)
        have := isIso_stalk_cutClosedMap C hC G
        have := isIso_stalk_cutOpenMap U hx G
        have : IsIso ((moduleStalk R x).map ((cutClosedMap R C).app ((cutOpen R U).obj G)) ≫
            (moduleStalk R x).map ((cutClosed R C).map ((cutOpenMap R U).app G))) := by
          rw [← Functor.map_comp, ← (cutClosedMap R C).naturality, Functor.map_comp]
          exact @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_stalk_cutOpenMap U hx G) (isIso_stalk_cutClosedMap C hC G)
        have := IsIso.of_isIso_comp_left
          ((moduleStalk R x).map ((cutClosedMap R C).app ((cutOpen R U).obj G)))
          ((moduleStalk R x).map ((cutClosed R C).map ((cutOpenMap R U).app G)))
        simpa using this
      · exact ⟨0, (isSupportedIn_cutClosed C _ x hC).eq_of_src _ _,
          (isSupportedIn_cutClosed C _ x hC).eq_of_src _ _⟩)

/-- The composite of the maps from an open cut and to a disjoint closed cut vanishes. -/
theorem cutOpenMap_cutClosedMap_app {U : Opens X} {C : Closeds X} (h : ∀ x ∈ U, x ∉ C)
    (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    (cutOpenMap R U).app G ≫ (cutClosedMap R C).app G = 0 := by
  have hn : (cutOpenMap R U).app G ≫ (cutClosedMap R C).app G =
      (cutOpen R U).map ((cutClosedMap R C).app G) ≫ (cutOpenMap R U).app _ :=
    ((cutOpenMap R U).naturality ((cutClosedMap R C).app G)).symm
  rw [hn]
  suffices hz : IsZero ((cutOpen R U).obj ((cutClosed R C).obj G)) by
    rw [hz.eq_zero_of_src ((cutOpenMap R U).app ((cutClosed R C).obj G)), comp_zero]
  refine isZero_of_isSupportedIn_empty fun x _ ↦ ?_
  by_cases hx : x ∈ U
  · have := isIso_stalk_cutOpenMap U hx ((cutClosed R C).obj G)
    exact (isSupportedIn_cutClosed C G x (h x hx)).of_iso
      (asIso ((moduleStalk R x).map ((cutOpenMap R U).app _)))
  · exact isSupportedIn_cutOpen U _ x hx

/-- The sequence of an open cut and the complementary closed cut. -/
abbrev cutShortComplex {U : Opens X} {C : Closeds X} (h : ∀ x, x ∈ U ↔ x ∉ C)
    (G : TopCat.Sheaf (ModuleCat.{u} R) X) :
    ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X) :=
  ShortComplex.mk ((cutOpenMap R U).app G) ((cutClosedMap R C).app G)
    (cutOpenMap_cutClosedMap_app (fun x hx ↦ (h x).1 hx) G)

/-- The sequence of complementary cuts is short exact. -/
theorem cutShortComplex_shortExact {U : Opens X} {C : Closeds X} (h : ∀ x, x ∈ U ↔ x ∉ C)
    (G : TopCat.Sheaf (ModuleCat.{u} R) X) : (cutShortComplex h G).ShortExact where
  exact := (exact_iff_stalkFunctor_map_exact _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · have := isIso_stalk_cutOpenMap U hx G
      exact (ShortComplex.exact_iff_epi _
        ((isSupportedIn_cutClosed C G x ((h x).1 hx)).eq_of_tgt _ _)).2
        (inferInstanceAs (Epi ((moduleStalk R x).map ((cutOpenMap R U).app G))))
    · have := isIso_stalk_cutClosedMap C (not_not.1 (mt (h x).2 hx)) G
      exact (ShortComplex.exact_iff_mono _
        ((isSupportedIn_cutOpen U G x hx).eq_of_src _ _)).2
        (inferInstanceAs (Mono ((moduleStalk R x).map ((cutClosedMap R C).app G))))
  mono_f := (Presheaf.mono_iff_stalk_mono _).2 fun x ↦ by
    by_cases hx : x ∈ U
    · have := isIso_stalk_cutOpenMap U hx G
      exact inferInstanceAs (Mono ((moduleStalk R x).map ((cutOpenMap R U).app G)))
    · exact (isSupportedIn_cutOpen U G x hx).mono _
  epi_g := by
    suffices ∀ x, Epi ((moduleStalk R x).map ((cutClosedMap R C).app G)) from epi_of_stalk_epi _
    intro x
    by_cases hx : x ∈ U
    · exact (isSupportedIn_cutClosed C G x ((h x).1 hx)).epi _
    · have := isIso_stalk_cutClosedMap C (not_not.1 (mt (h x).2 hx)) G
      infer_instance

end TopCat.Sheaf.Microlocal
