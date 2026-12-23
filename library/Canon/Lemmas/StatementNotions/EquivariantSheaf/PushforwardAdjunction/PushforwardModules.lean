/-
Pushforward of modules along the projection from a product.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackSndRestrict

/-!
# Pushforward of modules along the projection from a product

The pushforward of a module on `X × Y` along the projection to `Y` has as sections on an open `V`
the families of sections on the `U × V`, for `U` an open of `X`, that are compatible with
restriction.  It is the right adjoint of the pullback of modules.

## Main definitions

* `FurtherTheory.PushforwardAdjunction.pushforwardSnd`: the pushforward.
* `FurtherTheory.PushforwardAdjunction.pullbackSndAdjunction`: the adjunction.
-/

open CategoryTheory CategoryTheory.Linear Limits TensorProduct AlgebraicGeometry

open AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.PushforwardAdjunction

open PullbackExternal

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The families of sections over all opens of the first factor compatible with restriction. -/
def compatibleSections (M : (X.prod Y).Modules) (A : Y.Site) :
    Submodule ℂ (∀ U : P, M.obj.obj (siteAt X Y U A)) where
  carrier := {n | ∀ (U U' : P) (h : U ≤ U'), M.obj.map (siteHom h (𝟙 A)) (n U) = n U'}
  add_mem' hn hn' U U' h := (map_add _ _ _).trans (congrArg₂ (· + ·) (hn U U' h) (hn' U U' h))
  zero_mem' _ _ _ := map_zero _
  smul_mem' c _ hn U U' h := (map_smul _ c _).trans (congrArg (c • ·) (hn U U' h))

theorem map_siteHom_mem_compatibleSections (M : (X.prod Y).Modules) {A B : Y.Site} (f : A ⟶ B)
    {n : ∀ U : P, M.obj.obj (siteAt X Y U A)} (hn : n ∈ compatibleSections M A) :
    (fun U => M.obj.map (siteHom (le_refl U) f) (n U)) ∈ compatibleSections M B := by
  intro U U' h
  show M.obj.map (siteHom h (𝟙 B)) (M.obj.map (siteHom le_rfl f) (n U)) =
    M.obj.map (siteHom le_rfl f) (n U')
  rw [← hn U U' h, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← ConcreteCategory.comp_apply,
    ← M.obj.map_comp, siteHom_comp, siteHom_comp, Category.comp_id, Category.id_comp]

/-- The pushforward of a module. -/
def pushforwardSndObj (M : (X.prod Y).Modules) : Y.Modules where
  obj :=
    { obj := fun A => ModuleCat.of ℂ (compatibleSections M A)
      map := fun f => ModuleCat.ofHom
        ((LinearMap.pi fun U => (M.obj.map (siteHom (le_refl U) f)).hom ∘ₗ
          LinearMap.proj U).restrict fun _ hn => map_siteHom_mem_compatibleSections M f hn)
      map_id := fun A => ModuleCat.hom_ext <| LinearMap.ext fun n => Subtype.ext <| funext fun U => by
        show M.obj.map (siteHom le_rfl (𝟙 A)) (n.1 U) = n.1 U
        rw [siteHom_id, M.obj.map_id]
        rfl
      map_comp := fun f g => ModuleCat.hom_ext <| LinearMap.ext fun n => Subtype.ext <|
        funext fun U => by
          show M.obj.map (siteHom le_rfl (f ≫ g)) (n.1 U) =
            M.obj.map (siteHom le_rfl g) (M.obj.map (siteHom le_rfl f) (n.1 U))
          rw [← siteHom_comp le_rfl le_rfl, M.obj.map_comp]
          rfl }
  property A B r f g := ModuleCat.hom_ext <| LinearMap.ext fun n => Subtype.ext <| funext fun U => by
    show M.obj.map (siteHom le_rfl (r • f + g)) (n.1 U) =
      r • M.obj.map (siteHom le_rfl f) (n.1 U) + M.obj.map (siteHom le_rfl g) (n.1 U)
    rw [siteHom_linear, M.property]
    rfl

/-- The pushforward of modules along the projection `X × Y ⟶ Y`. -/
def pushforwardSnd (X : GradedRingDiagram P) (Y : GradedRingDiagram Q) :
    (X.prod Y).Modules ⥤ Y.Modules where
  obj := pushforwardSndObj
  map {M N} φ := ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom <|
        (LinearMap.pi fun U => (φ.hom.app (siteAt X Y U A)).hom ∘ₗ LinearMap.proj U).restrict
          fun n (hn : n ∈ compatibleSections M A) U U' h => by
            show N.obj.map (siteHom h (𝟙 A)) (φ.hom.app _ (n U)) = φ.hom.app _ (n U')
            rw [← hn U U' h]
            exact (app_map φ (siteHom h (𝟙 A)) (n U)).symm
      naturality := fun _ _ f => ModuleCat.hom_ext <| LinearMap.ext fun n => Subtype.ext <|
        funext fun U => app_map φ (siteHom le_rfl f) (n.1 U) }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (pushforwardSnd X Y).Additive where
  map_add := rfl

section Pairing

variable {M : (X.prod Y).Modules}

/-- A function on an open of the product as a morphism from an open of the second factor. -/
def ofHomTo (A : Y.Site) (B : (X.prod Y).Site) :
    ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B →ₗ[ℂ] (siteAt X Y B.pos.1 A ⟶ B) :=
  Submodule.inclusion (p := (Map.snd X Y).homTo A B) (p' := Site.homSubmodule (siteAt X Y B.pos.1 A) B)
    fun _ hf => ⟨hf.1, fun hn => hf.2 fun h => hn ⟨le_rfl, h⟩⟩

theorem siteHom_comp_ofHomTo {A' A : Y.Site} (f : A' ⟶ A) {B : (X.prod Y).Site}
    (y : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B) :
    siteHom le_rfl f ≫ ofHomTo A B y =
      ofHomTo A' B (((Map.snd X Y).bimodule.map f.op).hom.app B y) := by
  obtain ⟨⟨U, V⟩, d⟩ := B
  change (Map.snd X Y).homTo A ⟨(U, V), d⟩ at y
  refine Subtype.ext ?_
  by_cases h : A.pos ≤ V
  · refine (Site.compVal_eq (siteHom (X := X) (le_refl U) f).2.2 _
      (show ((U, A.pos) : P × Q) ≤ (U, V) from ⟨le_rfl, h⟩)).trans ?_
    show (X.prod Y).res _ (tmulFn (U := (U, A.pos)) (1 : X.ring U) f.1) * y.1 =
      (Map.snd X Y).pullFun f (U, V) * y.1
    rw [res_tmulFn X le_rfl h, map_one, (Map.snd X Y).pullFun_of_le (U := (U, V)) f h]
    rfl
  · refine (Site.compVal_of_not_le _ (ofHomTo A ⟨(U, V), d⟩ y) fun h' => h h'.2).trans ?_
    show 0 = (Map.snd X Y).pullFun f (U, V) * y.1
    rw [y.2.2 h, mul_zero]

theorem ofHomTo_comp (A : Y.Site) {B B' : (X.prod Y).Site} (g : B ⟶ B') (h : B.pos.1 ≤ B'.pos.1)
    (y : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B) :
    ofHomTo A B y ≫ g = siteHom h (𝟙 A) ≫
      ofHomTo A B' (((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.map g y) := by
  obtain ⟨⟨U, V⟩, d⟩ := B
  obtain ⟨⟨U', V'⟩, d'⟩ := B'
  change U ≤ U' at h
  by_cases hV : V ≤ V'
  swap
  · obtain rfl : g = 0 := Subtype.ext (g.2.2 fun h' => hV h'.2)
    have e : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.map
        (0 : (⟨(U, V), d⟩ : (X.prod Y).Site) ⟶ ⟨(U', V'), d'⟩) y = 0 :=
      Subtype.ext (LinearMap.congr_fun (dif_neg fun h' => hV h'.2)
        (show (Map.snd X Y).homTo A ⟨(U, V), d⟩ from y).1)
    rw [comp_zero, e, map_zero, comp_zero]
  by_cases hA : A.pos ≤ V'
  swap
  · obtain rfl : y = 0 := Subtype.ext
      ((show (Map.snd X Y).homTo A ⟨(U, V), d⟩ from y).2.2 fun h' => hA (h'.trans hV))
    rw [map_zero, map_zero, map_zero, zero_comp, comp_zero]
  have hBB : ((U, V) : P × Q) ≤ (U', V') := ⟨h, hV⟩
  refine Subtype.ext ?_
  refine (Site.compVal_eq (ofHomTo A ⟨(U, V), d⟩ y).2.2 g.1 hBB).trans (Eq.symm ?_)
  refine (Site.compVal_eq (siteHom (X := X) h (𝟙 A)).2.2 _
    (show ((U', A.pos) : P × Q) ≤ (U', V') from ⟨le_rfl, hA⟩)).trans ?_
  change (Map.snd X Y).homTo A ⟨(U, V), d⟩ at y
  show (X.prod Y).res _ (tmulFn (U := (U', A.pos)) (1 : X.ring U') (1 : Y.ring A.pos)) *
    Map.resMul g y.1 = (X.prod Y).res hBB y.1 * g.1
  rw [tmulFn_one, map_one, one_mul, Map.resMul_apply g hBB]

variable (M) in
/-- The pairing of the pushforward with the functions. -/
def pushforwardPairing : RightModule.Pairing (Map.snd X Y).bimodule ((pushforwardSnd X Y).obj M) M where
  app A B := (TensorProduct.curry (RightModule.actLin M (siteAt X Y B.pos.1 A) B) ∘ₗ
    LinearMap.proj B.pos.1 ∘ₗ (compatibleSections M A).subtype).compl₂ (ofHomTo A B)
  naturality A B B' g n y := by
    show M.obj.map (ofHomTo A B' (((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.map g y))
      (n.1 B'.pos.1) = M.obj.map g (M.obj.map (ofHomTo A B y) (n.1 B.pos.1))
    by_cases h : B.pos.1 ≤ B'.pos.1
    · rw [← n.2 _ _ h, ← ConcreteCategory.comp_apply, ← M.obj.map_comp, ← ofHomTo_comp A g h,
        M.obj.map_comp]
      rfl
    · obtain rfl : g = 0 := Subtype.ext (g.2.2 fun h' => h h'.1)
      rw [Functor.map_zero, Functor.map_zero]
      exact (congrArg (fun f => M.obj.map f (n.1 B'.pos.1)) (map_zero (ofHomTo A B'))).trans
        (congrArg (fun f : M.obj.obj (siteAt X Y B'.pos.1 A) ⟶ M.obj.obj B' => f (n.1 B'.pos.1))
          (Functor.map_zero M.obj _ _))
  balanced {A' A} f B n y := by
    show M.obj.map (ofHomTo A B y) (M.obj.map (siteHom le_rfl f) (n.1 B.pos.1)) =
      M.obj.map (ofHomTo A' B (((Map.snd X Y).bimodule.map f.op).hom.app B y)) (n.1 B.pos.1)
    rw [← siteHom_comp_ofHomTo, M.obj.map_comp]
    rfl

theorem descTensor_pushforwardPairing (A : Y.Site) (B : (X.prod Y).Site)
    (n : ((pushforwardSnd X Y).obj M).obj.obj A)
    (y : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B) :
    (pushforwardPairing M).descTensor.hom.app B
      (RightModule.tensorMk (Map.snd X Y).bimodule _ A B (n ⊗ₜ y)) =
        M.obj.map (ofHomTo A B y) (n.1 B.pos.1) :=
  (ConcreteCategory.congr_hom (congrArg (fun g => g.hom.app B)
    (pushforwardPairing M).tensorProj_descTensor) (RightModule.incl _ _ A B (n ⊗ₜ y))).trans
      ((pushforwardPairing M).desc_app_incl A B n y)

/-- The counit of the adjunction of pullback and pushforward. -/
def pushforwardCounit :
    pushforwardSnd X Y ⋙ RightModule.tensorWith (Map.snd X Y).bimodule ⟶ 𝟭 (X.prod Y).Modules where
  app M := (pushforwardPairing M).descTensor
  naturality M N φ := (pushforwardPairing M).map_comp_descTensor (pushforwardPairing N)
    ((pushforwardSnd X Y).map φ) φ fun A B n y => (app_map φ (ofHomTo A B y) (n.1 B.pos.1)).symm

/-- The function one, from an open of the second factor to the product over an open of the first. -/
def oneAt (U : P) (A : Y.Site) :
    ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj (siteAt X Y U A) :=
  ⟨1, by show (1 : (X.prod Y).ring (U, A.pos)) ∈ _; rw [sub_self]; exact one_mem_piece _,
    fun h => absurd le_rfl h⟩

theorem map_oneAt {U U' : P} (h : U ≤ U') {A A' : Y.Site} (f : A ⟶ A') :
    ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.map (siteHom h f) (oneAt U A) =
      ((Map.snd X Y).bimodule.map f.op).hom.app (siteAt X Y U' A') (oneAt U' A') := by
  refine Subtype.ext ?_
  show Map.resMul (siteHom h f) (1 : (X.prod Y).ring (U, A.pos)) =
    (Map.snd X Y).pullFun f (U', A'.pos) * (1 : (X.prod Y).ring (U', A'.pos))
  rw [mul_one, (Map.snd X Y).pullFun_of_le (U := (U', A'.pos)) f le_rfl]
  by_cases hA : A.pos ≤ A'.pos
  · rw [Map.resMul_apply (siteHom h f) (show ((U, A.pos) : P × Q) ≤ (U', A'.pos) from ⟨h, hA⟩),
      map_one, one_mul]
    exact congrArg (fun b => tmulFn (U := (U', A'.pos)) (1 : X.ring U') b) (Y.res_self _ f.1).symm
  · obtain rfl : f = 0 := Subtype.ext (f.2.2 hA)
    refine (LinearMap.congr_fun (dif_neg fun h' => hA h'.2) _).trans ?_
    show 0 = (Map.snd X Y).app (U', A'.pos) (Y.res le_rfl 0)
    rw [map_zero, map_zero]

theorem map_ofHomTo_oneAt (A : Y.Site) (B : (X.prod Y).Site)
    (y : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B) :
    ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.map (ofHomTo A B y) (oneAt B.pos.1 A) = y := by
  change (Map.snd X Y).homTo A B at y
  refine Subtype.ext ?_
  show Map.resMul (ofHomTo A B y) (1 : (X.prod Y).ring (B.pos.1, A.pos)) = y.1
  by_cases h : A.pos ≤ B.pos.2
  · rw [Map.resMul_apply (ofHomTo A B y) (show ((B.pos.1, A.pos) : P × Q) ≤ B.pos from ⟨le_rfl, h⟩),
      map_one, one_mul]
    rfl
  · exact (LinearMap.congr_fun (dif_neg fun h' => h h'.2) _).trans (y.2.2 h).symm

theorem ofHomTo_oneAt (U : P) (A : Y.Site) : ofHomTo A (siteAt X Y U A) (oneAt U A) = 𝟙 _ :=
  rfl

variable (N : Y.Modules)

/-- The unit of the adjunction at a module. -/
def pushforwardUnitApp : N ⟶
    (pushforwardSnd X Y).obj ((RightModule.tensorWith (Map.snd X Y).bimodule).obj N) :=
  ObjectProperty.homMk
    { app := fun A => ModuleCat.ofHom <| LinearMap.codRestrict _
        (LinearMap.pi fun U => RightModule.tensorMk (Map.snd X Y).bimodule N A (siteAt X Y U A) ∘ₗ
          (TensorProduct.mk ℂ _ _).flip (oneAt U A)) fun x U U' h => by
            refine (map_tensorMk (Map.snd X Y) N A (siteHom h (𝟙 A)) x (oneAt U A)).trans ?_
            refine congrArg (fun y => RightModule.tensorMk (Map.snd X Y).bimodule N A
              (siteAt X Y U' A) (x ⊗ₜ y)) ((map_oneAt h (𝟙 A)).trans ?_)
            rw [op_id, (Map.snd X Y).bimodule.map_id]
            rfl
      naturality := fun A A' f => ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <|
        funext fun U => by
          refine (RightModule.tensorMk_balanced (Map.snd X Y).bimodule N f (siteAt X Y U A') x
            (oneAt U A')).symm.trans ?_
          refine Eq.trans ?_ (map_tensorMk (Map.snd X Y) N A (siteHom le_rfl f) x (oneAt U A)).symm
          exact congrArg (fun y => RightModule.tensorMk (Map.snd X Y).bimodule N A
              (siteAt X Y U A') (x ⊗ₜ y)) (map_oneAt le_rfl f).symm }

variable {N} in
theorem counit_map_tensorMk (u : N ⟶ (pushforwardSnd X Y).obj M) (A : Y.Site)
    (B : (X.prod Y).Site) (x : N.obj.obj A)
    (y : ((Map.snd X Y).bimodule.obj (Opposite.op A)).obj.obj B) :
    ((RightModule.tensorWith (Map.snd X Y).bimodule).map u ≫
        (pushforwardPairing M).descTensor).hom.app B
          (RightModule.tensorMk (Map.snd X Y).bimodule N A B (x ⊗ₜ y)) =
      M.obj.map (ofHomTo A B y) ((u.hom.app A x).1 B.pos.1) :=
  (congrArg ((pushforwardPairing M).descTensor.hom.app B)
    (RightModule.tensorMk_map (Map.snd X Y).bimodule u A B x y)).trans
      (descTensor_pushforwardPairing A B _ y)

end Pairing

variable (X Y) in
/-- **Pullback of modules along the projection is left adjoint to pushforward.** -/
def pullbackSndAdjunction :
    RightModule.tensorWith (Map.snd X Y).bimodule ⊣ pushforwardSnd X Y where
  unit :=
    { app := pushforwardUnitApp
      naturality := fun N N' φ => ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
        ModuleCat.hom_ext <| LinearMap.ext fun x => Subtype.ext <| funext fun U =>
          (RightModule.tensorMk_map (Map.snd X Y).bimodule φ A (siteAt X Y U A) x
            (oneAt U A)).symm }
  counit := pushforwardCounit
  left_triangle_components N := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun B =>
    ModuleCat.hom_ext <| RightModule.tensorValue_ext _ fun A x y =>
      (counit_map_tensorMk (pushforwardUnitApp N) A B x y).trans <|
        (map_tensorMk (Map.snd X Y) N A (ofHomTo A B y) x (oneAt B.pos.1 A)).trans <|
          congrArg (fun y => RightModule.tensorMk (Map.snd X Y).bimodule N A B (x ⊗ₜ y))
            (map_ofHomTo_oneAt A B y)
  right_triangle_components M := ObjectProperty.hom_ext _ <| NatTrans.ext <| funext fun A =>
    ModuleCat.hom_ext <| LinearMap.ext fun n => Subtype.ext <| funext fun U => by
      refine (descTensor_pushforwardPairing A (siteAt X Y U A) n (oneAt U A)).trans ?_
      rw [ofHomTo_oneAt, M.obj.map_id]
      rfl

end FurtherTheory.PushforwardAdjunction

end
