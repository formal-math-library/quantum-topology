/-
Germs and inverse images of sheafified direct images along commutative squares.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.Homology

/-!
# Inverse images and germs along a square of bases

For a square `j ≫ i = i' ≫ G` the restricted sheafification of a direct image `G_* F` maps, after
inverse image along `j`, to that of `F`.  On germs of values this is the identity: a value on `W` is
carried to the same value, read on `G⁻¹W`.

## Main definitions

* `FarTopology.SkeinFloer.sheafifiedSquare`: the comparison.
* `FarTopology.SkeinFloer.pullbackStalkTrans`: pulling germs back, as a transformation.

## Main results

* `FarTopology.SkeinFloer.pullGerm_comp`: germs and composition of inverse images.
* `FarTopology.SkeinFloer.sheafifiedGerm_square`.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [Field k] {U U' P P' : TopCat.{0}}

/-- Pulling germs back, as a transformation of stalk functors. -/
def pullbackStalkTrans (g : P ⟶ U) (x : P) :
    moduleStalk k (g x) ⟶ TopCat.Sheaf.pullback (ModuleCat.{0} k) g ⋙ moduleStalk k x where
  app F := pullbackStalkHom g F x
  naturality _ _ f := (pullbackStalkHom_naturality g f x).symm

/-- The germ at `x` of the inverse image of a section over `W`. -/
def pullGerm (g : P ⟶ U) (F : U.Sheaf (ModuleCat.{0} k)) (W : Opens U) {x : P} (hx : g x ∈ W) :
    F.obj.obj (op W) ⟶
      (moduleStalk k x).obj ((TopCat.Sheaf.pullback (ModuleCat.{0} k) g).obj F) :=
  F.presheaf.germ W (g x) hx ≫ pullbackStalkHom g F x

/-- The germ of an inverse image is that of the section given by the unit. -/
theorem pullGerm_eq (g : P ⟶ U) (F : U.Sheaf (ModuleCat.{0} k)) (W : Opens U) {x : P}
    (hx : g x ∈ W) :
    pullGerm k g F W hx =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) g).unit.app F).hom.app (op W) ≫
        ((TopCat.Sheaf.pullback (ModuleCat.{0} k) g).obj F).presheaf.germ
          ((Opens.map g).obj W) x hx :=
  germ_stalkTranspose _ x W hx

/-- Germs of inverse images are natural in the sheaf. -/
theorem pullGerm_naturality (g : P ⟶ U) {F F' : U.Sheaf (ModuleCat.{0} k)} (f : F ⟶ F')
    (W : Opens U) {x : P} (hx : g x ∈ W) :
    pullGerm k g F W hx ≫ (moduleStalk k x).map ((TopCat.Sheaf.pullback _ g).map f) =
      f.hom.app (op W) ≫ pullGerm k g F' W hx :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullbackStalkHom_naturality g f x)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (TopCat.Presheaf.stalkFunctor_map_germ W (g x) hx f.hom)).trans (Category.assoc _ _ _))))

/-- Germs of inverse images along equal maps agree. -/
theorem pullGerm_eqToHom {g g' : P ⟶ U} (e : g = g') (F : U.Sheaf (ModuleCat.{0} k)) (W : Opens U)
    {x : P} (hx : g x ∈ W) (hx' : g' x ∈ W) :
    pullGerm k g F W hx ≫ (moduleStalk k x).map
        ((eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{0} k)) e)).hom.app F) =
      pullGerm k g' F W hx' := by
  subst e
  exact (congrArg (_ ≫ ·) ((moduleStalk k x).map_id _)).trans (Category.comp_id _)

/-- Pulling a germ back twice is pulling it back along the composite. -/
theorem pullGerm_comp (G : P ⟶ U') (H : U' ⟶ U) (F : U.Sheaf (ModuleCat.{0} k)) (W : Opens U)
    {x : P} (hx : H (G x) ∈ W) :
    pullGerm k H F W hx ≫ pullbackStalkHom G ((TopCat.Sheaf.pullback _ H).obj F) x ≫
        (moduleStalk k x).map ((sheafPullbackComp k G H).hom.app F) =
      pullGerm k (G ≫ H) F W hx := by
  let aH := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) H
  let aG := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G
  let S := (TopCat.Sheaf.pullback (ModuleCat.{0} k) H).obj F
  have hu := congrArg (fun α => α.hom.app (op W)) (Adjunction.unit_leftAdjointUniq_hom_app
    (aH.comp aG) (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) (G ≫ H)) F)
  rw [pullGerm_eq k (G ≫ H)]
  refine Eq.trans ?_ (congrArg (· ≫ _) hu)
  refine (congrArg (· ≫ _) (pullGerm_eq k H F W hx)).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pullGerm_eq k G S ((Opens.map H).obj W) hx)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ
        ((Opens.map G).obj ((Opens.map H).obj W)) x hx
        ((sheafPullbackComp k G H).hom.app F).hom)))))).trans ?_
  refine Eq.trans ?_ (congrArg
    (fun u => (u ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G ⋙
      TopCat.Sheaf.pushforward (ModuleCat.{0} k) H).map
        ((sheafPullbackComp k G H).hom.app F)).hom.app (op W) ≫
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) (G ≫ H)).obj F).presheaf.germ
        ((Opens.map (G ≫ H)).obj W) x hx)
    (Adjunction.comp_unit_app aH aG F).symm)
  exact ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans ((congrArg (· ≫ _) (Category.assoc _ _ _).symm).trans rfl)

/-- The inverse images of sheaves along the two sides of a commutative square. -/
def sheafPullbackSquareIso {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P} {i' : P' ⟶ U'}
    (h : j ≫ i = i' ≫ G) :
    TopCat.Sheaf.pullback (ModuleCat.{0} k) i ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) j ≅
      TopCat.Sheaf.pullback (ModuleCat.{0} k) G ⋙ TopCat.Sheaf.pullback (ModuleCat.{0} k) i' :=
  sheafPullbackComp k j i ≪≫ eqToIso (by rw [h]) ≪≫ (sheafPullbackComp k i' G).symm

/-- The comparison of restricted sheafifications along a square of bases. -/
def sheafifiedSquare {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P} {i' : P' ⟶ U'}
    (h : j ≫ i = i' ≫ G) :
    TopCat.Presheaf.pushforward (ModuleCat.{0} k) G ⋙ restrictedSheafify k i ⋙
        TopCat.Sheaf.pullback (ModuleCat.{0} k) j ⟶
      restrictedSheafify k i' :=
  Functor.whiskerLeft (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G ⋙ sheafify k U)
      (sheafPullbackSquareIso k h).hom ≫
    Functor.whiskerRight (pushforwardSheafifyCounit k G)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) i')

/-- On germs the counit of sheafified direct images is the identity of values. -/
theorem toSheafify_pullGerm_counit (G : U' ⟶ U) (F : U'.Presheaf (ModuleCat.{0} k)) (W : Opens U)
    {y : U'} (hy : G y ∈ W) :
    ((sheafifyAdjunction k U).unit.app
          ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).obj F)).app (op W) ≫
        pullGerm k G _ W hy ≫ (moduleStalk k y).map ((pushforwardSheafifyCounit k G).app F) =
      ((sheafifyAdjunction k U').unit.app F).app (op ((Opens.map G).obj W)) ≫
        ((sheafify k U').obj F).presheaf.germ ((Opens.map G).obj W) y hy := by
  let S := (sheafify k U').obj F
  let R := (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).obj F
  let GS := (TopCat.Sheaf.pushforward (ModuleCat.{0} k) G).obj S
  let aG := TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) G
  let f : (sheafify k U).obj R ⟶ GS :=
    (sheafify k U).map ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).map
        ((sheafifyAdjunction k U').unit.app F)) ≫ (sheafifyAdjunction k U).counit.app GS
  have hc : (pushforwardSheafifyCounit k G).app F =
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) G).map f ≫ aG.counit.app S :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Functor.map_comp _ _ _).symm)
  have hf : (sheafifyAdjunction k U).unit.app R ≫ f.hom =
      (TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).map
        ((sheafifyAdjunction k U').unit.app F) :=
    ((sheafifyAdjunction k U).homEquiv_unit R GS f).symm.trans
      (((sheafifyAdjunction k U).homEquiv R GS).eq_symm_apply.1
        ((sheafifyAdjunction k U).homEquiv_counit R GS _).symm)
  have ht : pullGerm k G GS W hy ≫ (moduleStalk k y).map (aG.counit.app S) =
      S.presheaf.germ ((Opens.map G).obj W) y hy := by
    refine (congrArg (· ≫ _) (pullGerm_eq k G GS W hy)).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) (TopCat.Presheaf.stalkFunctor_map_germ ((Opens.map G).obj W) y hy
      (aG.counit.app S).hom)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (congrArg (fun α => α.hom.app (op W))
      (aG.right_triangle_components S))).trans (Category.id_comp _)
  rw [hc, Functor.map_comp]
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (pullGerm_naturality k G f W hy)))).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht))).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (congrArg (fun α => α.app (op W)) hf))

/-- The germ of a value is that of its section of the sheafification. -/
theorem sheafifiedGerm_app_eq (i : P ⟶ U) (W : Opens U) {x : P} (hx : i x ∈ W)
    (F : U.Presheaf (ModuleCat.{0} k)) :
    (sheafifiedGerm (k := k) i W hx).app F =
      ((sheafifyAdjunction k U).unit.app F).app (op W) ≫
        pullGerm k i ((sheafify k U).obj F) W hx :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullGerm_eq k i _ W hx).symm)

/-- **On germs the comparison along a square carries a value to itself.** -/
theorem sheafifiedGerm_square {i : P ⟶ U} {G : U' ⟶ U} {j : P' ⟶ P} {i' : P' ⟶ U'}
    (h : j ≫ i = i' ≫ G) (W : Opens U) {x : P'} (hx : i (j x) ∈ W) (hx' : G (i' x) ∈ W)
    (F : U'.Presheaf (ModuleCat.{0} k)) :
    (sheafifiedGerm (k := k) i W hx).app ((TopCat.Presheaf.pushforward _ G).obj F) ≫
        pullbackStalkHom j _ x ≫ (moduleStalk k x).map ((sheafifiedSquare k h).app F) =
      (sheafifiedGerm (k := k) i' ((Opens.map G).obj W) hx').app F := by
  let R := (sheafify k U).obj ((TopCat.Presheaf.pushforward (ModuleCat.{0} k) G).obj F)
  let st := moduleStalk k x
  have h₁ : pullGerm k i R W hx ≫ pullbackStalkHom j _ x ≫
      st.map ((sheafPullbackSquareIso k h).hom.app R) =
    pullGerm k G R W hx' ≫ pullbackStalkHom i' _ x := by
    have e₃ := pullGerm_comp k i' G R W (x := x) hx'
    have e₁ := pullGerm_comp k j i R W (x := x) hx
    refine (congrArg (fun a => pullGerm k i R W hx ≫ pullbackStalkHom j _ x ≫ a)
      (((st.map_comp _ _)).trans (congrArg (_ ≫ ·) (st.map_comp _ _)))).trans ?_
    refine Eq.trans (by simp only [Category.assoc]; rfl) ((congrArg (fun a => a ≫
      (st.map ((eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{0} k)) h)).hom.app R) ≫
        st.map ((sheafPullbackComp k i' G).inv.app R))) e₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (pullGerm_eqToHom k h R W hx hx')).trans ?_)
    refine (congrArg (· ≫ _) e₃.symm).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    refine (Category.assoc _ _ _).trans ?_
    exact (congrArg (_ ≫ ·) ((st.map_comp _ _).symm.trans
      ((congrArg _ ((sheafPullbackComp k i' G).hom_inv_id_app R)).trans (st.map_id _)))).trans
        (Category.comp_id _)
  refine Eq.trans ?_ (sheafifiedGerm_app_eq k i' ((Opens.map G).obj W) hx' F).symm
  refine (congrArg (· ≫ _) (sheafifiedGerm_app_eq k i W hx _)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (fun a => _ ≫ pullGerm k i R W hx ≫ pullbackStalkHom j _ x ≫ a)
    (st.map_comp _ _)).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm)).trans ?_
  refine (congrArg (fun a => _ ≫ a ≫ _) h₁).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (pullbackStalkHom_naturality i' _ x)))).trans ?_
  refine (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
    ((Category.assoc _ _ _).symm.trans ?_)
  refine (congrArg (· ≫ _) (toSheafify_pullGerm_counit k G F W (y := i' x) hx')).trans ?_
  exact Category.assoc _ _ _

end FarTopology.SkeinFloer

end
