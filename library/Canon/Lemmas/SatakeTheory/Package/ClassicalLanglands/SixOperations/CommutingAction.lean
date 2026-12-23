import Canon.ClassicalLanglands.DModule.GermAction
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsBimodule

/-!
# Commuting actions and local functors

Let a sheaf of rings `P` act on a sheaf of `S`-modules by `S`-linear endomorphisms over every open.
An additive functor which is local along a continuous map `f` takes such an action to one of
`f⁻¹P`: a section over `V` gives an endomorphism of the extension from `V`. Natural
transformations of local functors commute with these actions, so the adjuncts of commuting maps
commute.

## Main definitions

* `ClassicalLanglands.CommutingAction`: the actions.
* `ClassicalLanglands.CommutingAction.mapEnd`: the endomorphisms on the image under a local functor.
* `ClassicalLanglands.CommutingAction.map`: the action on it along the identity.
* `ClassicalLanglands.CommutingAction.pullback`: the action of `f⁻¹P` along any map.
* `ClassicalLanglands.CommutingAction.isHom_of_toGerms`: maps commuting with the germs of sections.
* `ClassicalLanglands.CommutingAction.isHom_homEquiv_iff`: adjuncts of commuting maps commute.
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

open SatakePackage

variable {X Y : TopCat.{u}} {f : X ⟶ Y}
  {S P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {S' S'' P' : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}

namespace IsLocalAlong

variable {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'}
  {Θ' : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S''}

variable (S) in
/-- The identity functor is local along the identity. -/
theorem id : IsLocalAlong (𝟙 Y) (𝟭 (SheafOfModules.{u} S)) :=
  fun _ _ _ _ h U hU => h U hU

/-- A composite with a functor local along the identity is local. -/
theorem comp (hΘ : IsLocalAlong f Θ) (hΘ' : IsLocalAlong (𝟙 X) Θ') : IsLocalAlong f (Θ ⋙ Θ') :=
  fun _ _ φ V h U hU => hΘ' (Θ.map φ) U (fun W hW => hΘ φ V h W (hW.trans hU)) U (le_refl U)

/-- The comparison of the values on the extensions from two opens. -/
theorem map_extendFromOpenMap_unitEquiv (hΘ : IsLocalAlong f Θ) {U : Opens X} {V V' : Opens Y}
    (h : V' ≤ V) (hU : U ≤ (Opens.map f).obj V) (hU' : U ≤ (Opens.map f).obj V')
    (M : SheafOfModules.{u} S) (x : (Θ.obj M).val.obj (op U)) :
    (Θ.map ((extendFromOpenMap S h).app M)).val.app (op U) (hΘ.unitEquiv hU M x) =
      hΘ.unitEquiv hU' M x := by
  change (Θ.map _).val.app (op U) ((Θ.map _).val.app (op U) x) = (Θ.map _).val.app (op U) x
  rw [← extendFromOpenUnit_comp_map V V' h M, Θ.map_comp]
  rfl

end IsLocalAlong

/-- An action of `P` on a sheaf of `S`-modules by linear endomorphisms, compatible with
restriction. -/
structure CommutingAction (P : Sheaf (Opens.grothendieckTopology Y) RingCat.{u})
    (N : SheafOfModules.{u} S) where
  /-- The action of the sections of `P`. -/
  act (V : Opens Y) : P.obj.obj (op V) →+* Module.End (S.obj.obj (op V)) (N.val.obj (op V))
  /-- The action commutes with restriction. -/
  map_act {V W : Opens Y} (h : W ≤ V) (p : P.obj.obj (op V)) (x : N.val.obj (op V)) :
    resHom N h (act V p x) = act W (P.obj.map (homOfLE h).op p) (resHom N h x)

namespace CommutingAction

variable {M N L : SheafOfModules.{u} S} (a : CommutingAction P N) (b : CommutingAction P M)

theorem map_map_apply {V W W' : Opens Y} (h : W ≤ V) (h' : W' ≤ W) (p : P.obj.obj (op V)) :
    P.obj.map (homOfLE h').op (P.obj.map (homOfLE h).op p) =
      P.obj.map (homOfLE (h'.trans h)).op p :=
  (ConcreteCategory.congr_hom (P.obj.map_comp (homOfLE h).op (homOfLE h').op) p).symm

/-- A map commuting with two actions. -/
def IsHom (g : N ⟶ M) : Prop :=
  ∀ (V : Opens Y) (p : P.obj.obj (op V)) (x : N.val.obj (op V)),
    g.val.app (op V) (a.act V p x) = b.act V p (g.val.app (op V) x)

variable {a b} in
theorem IsHom.comp {c : CommutingAction P L} {g : N ⟶ M} {g' : M ⟶ L} (hg : a.IsHom b g)
    (hg' : b.IsHom c g') : a.IsHom c (g ≫ g') :=
  fun V p x => (congrArg _ (hg V p x)).trans (hg' V p _)

theorem isHom_id : a.IsHom a (𝟙 N) :=
  fun _ _ _ => rfl

/-- A section of `P` over `V` as an endomorphism of the extension from `V`. -/
def extendEnd {V : Opens Y} (p : P.obj.obj (op V)) :
    (extendFromOpen V S).obj N ⟶ (extendFromOpen V S).obj N :=
  homOfApp (M := (extendFromOpen V S).obj N) (N := (extendFromOpen V S).obj N)
    (fun W => (a.act (V ⊓ W) (P.obj.map (homOfLE inf_le_left).op p)).toAddMonoidHom)
    (fun {W W'} h (x : N.val.obj (op (V ⊓ W))) => by
      refine Eq.trans ?_ (a.map_act (inf_le_inf_left V h)
        (P.obj.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op p) x).symm
      exact congrArg (fun q => a.act (V ⊓ W') q (resHom N (inf_le_inf_left V h) x))
        (map_map_apply (inf_le_left : V ⊓ W ≤ V) (inf_le_inf_left V h) p).symm)
    fun W r (x : N.val.obj (op (V ⊓ W))) =>
      (a.act (V ⊓ W) (P.obj.map (homOfLE inf_le_left).op p)).map_smul
        (S.obj.map (homOfLE (inf_le_right : V ⊓ W ≤ W)).op r) x

/-- The endomorphisms of the extensions from two opens commute with the map between them. -/
theorem extendEnd_comp_map {V V' : Opens Y} (h : V' ≤ V) (p : P.obj.obj (op V)) :
    a.extendEnd p ≫ (extendFromOpenMap S h).app N =
      (extendFromOpenMap S h).app N ≫ a.extendEnd (P.obj.map (homOfLE h).op p) :=
  extendFromOpen_hom_ext fun W (x : N.val.obj (op (V ⊓ W))) => by
    refine (a.map_act (inf_le_inf_right W h) _ x).trans ?_
    exact congrArg (fun q => a.act (V' ⊓ W) q (resHom N (inf_le_inf_right W h) x))
      ((map_map_apply inf_le_left (inf_le_inf_right W h) p).trans
        (map_map_apply h inf_le_left p).symm)

theorem extendEnd_one (V : Opens Y) : a.extendEnd (1 : P.obj.obj (op V)) = 𝟙 _ :=
  extendFromOpen_hom_ext fun W (x : N.val.obj (op (V ⊓ W))) => by
    change a.act (V ⊓ W) (P.obj.map _ 1) x = x
    rw [map_one, map_one]
    rfl

theorem extendEnd_mul {V : Opens Y} (p q : P.obj.obj (op V)) :
    a.extendEnd (p * q) = a.extendEnd q ≫ a.extendEnd p :=
  extendFromOpen_hom_ext fun W (x : N.val.obj (op (V ⊓ W))) => by
    change a.act (V ⊓ W) (P.obj.map _ (p * q)) x = _
    rw [map_mul, map_mul]
    rfl

theorem extendEnd_add {V : Opens Y} (p q : P.obj.obj (op V)) :
    a.extendEnd (p + q) = a.extendEnd p + a.extendEnd q :=
  extendFromOpen_hom_ext fun W (x : N.val.obj (op (V ⊓ W))) => by
    change a.act (V ⊓ W) (P.obj.map _ (p + q)) x = _
    rw [map_add, map_add]
    rfl

section Along

variable {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} (hΘ : IsLocalAlong f Θ)
  {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)

/-- The endomorphism of the sections of `Θ N` inside `f⁻¹V` given by a section of `P` over `V`. -/
def mapEnd (p : P.obj.obj (op V)) : Module.End (S'.obj.obj (op U)) ((Θ.obj N).val.obj (op U)) :=
  (hΘ.unitEquiv h N).symm.toLinearMap ∘ₗ ((Θ.map (a.extendEnd p)).val.app (op U)).hom ∘ₗ
    (hΘ.unitEquiv h N).toLinearMap

/-- The defining property of `mapEnd`. -/
theorem unitEquiv_mapEnd (p : P.obj.obj (op V)) (x : (Θ.obj N).val.obj (op U)) :
    hΘ.unitEquiv h N (a.mapEnd hΘ h p x) =
      (Θ.map (a.extendEnd p)).val.app (op U) (hΘ.unitEquiv h N x) :=
  (hΘ.unitEquiv h N).apply_symm_apply _

/-- A section and its restriction give the same endomorphism. -/
theorem mapEnd_map {V' : Opens Y} (hV : V' ≤ V) (h' : U ≤ (Opens.map f).obj V')
    (p : P.obj.obj (op V)) (x : (Θ.obj N).val.obj (op U)) :
    a.mapEnd hΘ h' (P.obj.map (homOfLE hV).op p) x = a.mapEnd hΘ h p x := by
  refine (hΘ.unitEquiv h' N).injective ?_
  refine (a.unitEquiv_mapEnd hΘ h' _ x).trans ?_
  refine Eq.trans ?_ (hΘ.map_extendFromOpenMap_unitEquiv hV h h' N _)
  refine Eq.trans ?_ (congrArg _ (a.unitEquiv_mapEnd hΘ h p x).symm)
  have e := congrArg (fun φ => (Θ.map φ).val.app (op U) (hΘ.unitEquiv h N x))
    (a.extendEnd_comp_map hV p)
  simp only [Θ.map_comp] at e
  refine Eq.trans ?_ e.symm
  exact congrArg ((Θ.map (a.extendEnd (P.obj.map (homOfLE hV).op p))).val.app (op U))
    (hΘ.map_extendFromOpenMap_unitEquiv hV h h' N x).symm

/-- `mapEnd` commutes with restriction. -/
theorem resHom_mapEnd {U' : Opens X} (i : U' ≤ U) (p : P.obj.obj (op V))
    (x : (Θ.obj N).val.obj (op U)) :
    resHom (Θ.obj N) i (a.mapEnd hΘ h p x) =
      a.mapEnd hΘ (i.trans h) p (resHom (Θ.obj N) i x) := by
  refine (hΘ.unitEquiv (i.trans h) N).injective ?_
  refine Eq.trans ?_ (a.unitEquiv_mapEnd hΘ (i.trans h) p _).symm
  refine (PresheafOfModules.naturality_apply
    (Θ.map ((extendFromOpenUnit V S).app N)).val (homOfLE i).op _).trans ?_
  refine (congrArg _ (a.unitEquiv_mapEnd hΘ h p x)).trans ?_
  refine (PresheafOfModules.naturality_apply
    (Θ.map (a.extendEnd p)).val (homOfLE i).op _).symm.trans (congrArg _ ?_)
  exact (PresheafOfModules.naturality_apply
    (Θ.map ((extendFromOpenUnit V S).app N)).val (homOfLE i).op x).symm

variable [Θ.Additive]

/-- The sections of `P` over `V` act on those of `Θ N` inside `f⁻¹V`. -/
def mapAction : P.obj.obj (op V) →+* Module.End (S'.obj.obj (op U)) ((Θ.obj N).val.obj (op U)) where
  toFun := a.mapEnd hΘ h
  map_one' := LinearMap.ext fun x => (hΘ.unitEquiv h N).injective <| by
    refine (a.unitEquiv_mapEnd hΘ h 1 x).trans ?_
    rw [extendEnd_one, Θ.map_id]
    rfl
  map_mul' p q := LinearMap.ext fun x => (hΘ.unitEquiv h N).injective <| by
    refine (a.unitEquiv_mapEnd hΘ h (p * q) x).trans ?_
    refine Eq.trans ?_ (a.unitEquiv_mapEnd hΘ h p _).symm
    refine Eq.trans ?_ (congrArg ((Θ.map (a.extendEnd p)).val.app (op U))
      (a.unitEquiv_mapEnd hΘ h q x)).symm
    rw [extendEnd_mul, Θ.map_comp]
    rfl
  map_zero' := left_eq_add.1 <| (congrArg (a.mapEnd hΘ h) (add_zero (0 : P.obj.obj (op V)))).symm
    |>.trans <| LinearMap.ext fun x => (hΘ.unitEquiv h N).injective <| by
    rw [LinearMap.add_apply, map_add, unitEquiv_mapEnd, unitEquiv_mapEnd, extendEnd_add, Θ.map_add]
    rfl
  map_add' p q := LinearMap.ext fun x => (hΘ.unitEquiv h N).injective <| by
    rw [LinearMap.add_apply, map_add, unitEquiv_mapEnd, unitEquiv_mapEnd, unitEquiv_mapEnd,
      extendEnd_add, Θ.map_add]
    rfl

omit [Θ.Additive] in
variable {a b} in
/-- The image of a commuting map commutes. -/
theorem IsHom.map_mapEnd {g : N ⟶ M} (hg : a.IsHom b g) (p : P.obj.obj (op V))
    (x : (Θ.obj N).val.obj (op U)) :
    (Θ.map g).val.app (op U) (a.mapEnd hΘ h p x) =
      b.mapEnd hΘ h p ((Θ.map g).val.app (op U) x) := by
  refine (hΘ.unitEquiv h M).injective ?_
  refine Eq.trans ?_ (b.unitEquiv_mapEnd hΘ h p _).symm
  have hsq : ∀ z, hΘ.unitEquiv h M ((Θ.map g).val.app (op U) z) =
      (Θ.map ((extendFromOpen V S).map g)).val.app (op U) (hΘ.unitEquiv h N z) :=
    fun z => by
    have e := congrArg (fun φ => (Θ.map φ).val.app (op U) z)
      ((extendFromOpenUnit V S).naturality g)
    simp only [Functor.id_map, Θ.map_comp] at e
    exact e
  rw [hsq, hsq, a.unitEquiv_mapEnd]
  have e : a.extendEnd p ≫ (extendFromOpen V S).map g =
      (extendFromOpen V S).map g ≫ b.extendEnd p :=
    extendFromOpen_hom_ext fun W (y : N.val.obj (op (V ⊓ W))) => hg (V ⊓ W) _ y
  have e' := congrArg (fun φ => (Θ.map φ).val.app (op U) (hΘ.unitEquiv h N x)) e
  simp only [Θ.map_comp] at e'
  exact e'

omit [Θ.Additive] in
/-- Natural transformations of local functors commute with the actions. -/
theorem natTrans_mapEnd {Θ₁ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'}
    (hΘ₁ : IsLocalAlong f Θ₁) (τ : Θ ⟶ Θ₁) (p : P.obj.obj (op V))
    (x : (Θ.obj N).val.obj (op U)) :
    (τ.app N).val.app (op U) (a.mapEnd hΘ h p x) =
      a.mapEnd hΘ₁ h p ((τ.app N).val.app (op U) x) := by
  refine (hΘ₁.unitEquiv h N).injective ?_
  refine Eq.trans ?_ (a.unitEquiv_mapEnd hΘ₁ h p _).symm
  have hsq : ∀ {A B : SheafOfModules.{u} S} (φ : A ⟶ B) (z : (Θ.obj A).val.obj (op U)),
      (τ.app B).val.app (op U) ((Θ.map φ).val.app (op U) z) =
        (Θ₁.map φ).val.app (op U) ((τ.app A).val.app (op U) z) := fun φ z =>
    congrArg (fun ψ => ψ.val.app (op U) z) (τ.naturality φ)
  refine (hsq ((extendFromOpenUnit V S).app N) _).symm.trans ?_
  refine (congrArg _ (a.unitEquiv_mapEnd hΘ h p x)).trans ?_
  exact (hsq _ _).trans (congrArg _ (hsq ((extendFromOpenUnit V S).app N) x))

omit [Θ.Additive] in
/-- On the image under a composite the endomorphisms are the iterated ones. -/
theorem mapEnd_mapEnd {Θ' : SheafOfModules.{u} S' ⥤ SheafOfModules.{u} S''}
    (hΘ' : IsLocalAlong (𝟙 X) Θ') (c : CommutingAction P' (Θ.obj N)) (p : P.obj.obj (op V))
    (p' : P'.obj.obj (op U)) (hc : ∀ (W : Opens X) (i : W ≤ U) (y : (Θ.obj N).val.obj (op W)),
      c.act W (P'.obj.map (homOfLE i).op p') y = a.mapEnd hΘ (i.trans h) p y)
    (x : (Θ'.obj (Θ.obj N)).val.obj (op U)) :
    c.mapEnd hΘ' (U := U) (V := U) (le_refl U) p' x = a.mapEnd (hΘ.comp hΘ') h p x := by
  refine ((hΘ.comp hΘ').unitEquiv h N).injective ?_
  refine Eq.trans ?_ (a.unitEquiv_mapEnd (hΘ.comp hΘ') h p x).symm
  refine (hΘ'.unitEquiv (U := U) (V := U) (le_refl U)
    (Θ.obj ((extendFromOpen V S).obj N))).injective ?_
  have key : ∀ z : (Θ'.obj (Θ.obj N)).val.obj (op U),
      hΘ'.unitEquiv (U := U) (V := U) (le_refl U) (Θ.obj ((extendFromOpen V S).obj N))
          ((hΘ.comp hΘ').unitEquiv h N z) =
        (Θ'.map ((extendFromOpen U S').map (Θ.map ((extendFromOpenUnit V S).app N)))).val.app
          (op U) (hΘ'.unitEquiv (U := U) (V := U) (le_refl U) (Θ.obj N) z) := fun z => by
    have e := congrArg (fun φ => (Θ'.map φ).val.app (op U) z)
      ((extendFromOpenUnit U S').naturality (Θ.map ((extendFromOpenUnit V S).app N)))
    simp only [Functor.id_map, Θ'.map_comp] at e
    exact e
  refine (key _).trans ?_
  refine (congrArg _ (c.unitEquiv_mapEnd hΘ' (U := U) (V := U) (le_refl U) p' x)).trans ?_
  have hend : c.extendEnd p' ≫
        (extendFromOpen U S').map (Θ.map ((extendFromOpenUnit V S).app N)) =
      (extendFromOpen U S').map (Θ.map ((extendFromOpenUnit V S).app N)) ≫
        (extendFromOpen U S').map (Θ.map (a.extendEnd p)) :=
    extendFromOpen_hom_ext fun W (y : (Θ.obj N).val.obj (op (U ⊓ W))) =>
      (congrArg ((Θ.map ((extendFromOpenUnit V S).app N)).val.app (op (U ⊓ W)))
        (hc (U ⊓ W) inf_le_left y)).trans (a.unitEquiv_mapEnd hΘ (inf_le_left.trans h) p y)
  have e := congrArg (fun φ => (Θ'.map φ).val.app (op U)
    (hΘ'.unitEquiv (U := U) (V := U) (le_refl U) (Θ.obj N) x)) hend
  simp only [Θ'.map_comp] at e
  refine e.trans ?_
  refine (congrArg _ (key x).symm).trans ?_
  have e' := congrArg (fun φ => (Θ'.map φ).val.app (op U) ((hΘ.comp hΘ').unitEquiv h N x))
    ((extendFromOpenUnit U S').naturality (Θ.map (a.extendEnd p)))
  simp only [Functor.id_map, Θ'.map_comp] at e'
  exact e'.symm

end Along

section Pullback

variable {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S'} [Θ.Additive] (hΘ : IsLocalAlong f Θ)

/-- The sections of `P` acting on the image under a functor local along `f`. -/
def pullbackRelativeAction : RelativeAction f P.obj where
  carrier := (Θ.obj N).val.presheaf
  isSheaf := (Θ.obj N).isSheaf
  act h :=
    { toFun := fun p => (a.mapAction hΘ h p).toAddMonoidHom
      map_one' := DFunLike.ext _ _ fun x => LinearMap.congr_fun (map_one (a.mapAction hΘ h)) x
      map_mul' := fun p q =>
        DFunLike.ext _ _ fun x => LinearMap.congr_fun (map_mul (a.mapAction hΘ h) p q) x
      map_zero' := DFunLike.ext _ _ fun x => LinearMap.congr_fun (map_zero (a.mapAction hΘ h)) x
      map_add' := fun p q =>
        DFunLike.ext _ _ fun x => LinearMap.congr_fun (map_add (a.mapAction hΘ h) p q) x }
  act_res i h p x := a.resHom_mapEnd hΘ h i.le p x
  act_map j h p x := a.mapEnd_map hΘ (h.trans ((Opens.map f).map j).le) j.le h p x

/-- An action of a sheaf of rings by additive endomorphisms which are linear. -/
private def ofPresheaf {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (L : SheafOfModules.{u} S') (Q : PresheafOfModules.{u} R.obj)
    (e : ∀ U : Opens X, Q.obj (op U) → L.val.obj (op U))
    (e' : ∀ U : Opens X, L.val.obj (op U) → Q.obj (op U))
    (he : ∀ (U : Opens X) (x : L.val.obj (op U)), e U (e' U x) = x)
    (he' : ∀ (U : Opens X) (x : Q.obj (op U)), e' U (e U x) = x)
    (hadd : ∀ (U : Opens X) (x y : Q.obj (op U)), e U (x + y) = e U x + e U y)
    (hlin : ∀ (U : Opens X) (s : R.obj.obj (op U)) (r : S'.obj.obj (op U)) (x : L.val.obj (op U)),
      e U (s • e' U (r • x)) = r • e U (s • e' U x))
    (hres : ∀ {U W : Opens X} (i : W ≤ U) (x : Q.obj (op U)),
      resHom L i (e U x) = e W (Q.map (homOfLE i).op x)) :
    CommutingAction R L where
  act U :=
    { toFun := fun s =>
        { toFun := fun x => e U (s • e' U x)
          map_add' := fun x y => by
            have h : e' U (x + y) = e' U x + e' U y := by
              rw [← he' U (e' U x + e' U y), hadd, he, he]
            rw [h, smul_add, hadd]
          map_smul' := hlin U s }
      map_one' := LinearMap.ext fun x => (congrArg (e U) (one_smul _ _)).trans (he U x)
      map_mul' := fun s t => LinearMap.ext fun x => by
        refine (congrArg (e U) (mul_smul s t (e' U x))).trans ?_
        exact congrArg (fun y => e U (s • y)) (he' U _).symm
      map_zero' := LinearMap.ext fun x => by
        have h : e U 0 = 0 := left_eq_add.1 ((congrArg (e U) (add_zero 0).symm).trans (hadd U 0 0))
        exact (congrArg (e U) (zero_smul _ _)).trans h
      map_add' := fun s t => LinearMap.ext fun x =>
        (congrArg (e U) (add_smul s t (e' U x))).trans (hadd U _ _) }
  map_act {U W} i s x := by
    have h : Q.map (homOfLE i).op (e' U x) = e' W (resHom L i x) := by
      rw [← he' W (Q.map (homOfLE i).op (e' U x)), ← hres, he]
    refine (hres i _).trans (congrArg (e W) ?_)
    exact (Q.map_smul (homOfLE i).op s _).trans (congrArg (R.obj.map (homOfLE i).op s • ·) h)

/-- The action of `f⁻¹P` on the image under a functor local along `f`. -/
def pullback : CommutingAction (inverseImageRing f P.obj) (Θ.obj N) :=
  ofPresheaf (Θ.obj N) (a.pullbackRelativeAction hΘ).toPresheafOfModules (fun _ x => x)
    (fun _ x => x) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun U s r x => (a.pullbackRelativeAction hΘ).ext_nhds fun z hz => by
      obtain ⟨W, V, p, hzW, hp⟩ := s.2 z hz
      refine ⟨W, homOfLE hp.1, hzW, ?_⟩
      refine ((a.pullbackRelativeAction hΘ).res_smul s _ p (homOfLE hp.1) hp.2.1 hp).trans ?_
      refine (congrArg (a.mapEnd hΘ hp.2.1 p) (resHom_smul (Θ.obj N) hp.1 r x)).trans ?_
      refine Eq.trans ?_ (resHom_smul (Θ.obj N) hp.1 r _).symm
      refine ((a.mapEnd hΘ hp.2.1 p).map_smul _ _).trans ?_
      exact congrArg (S'.obj.map (homOfLE hp.1).op r • ·)
        ((a.pullbackRelativeAction hΘ).res_smul s x p (homOfLE hp.1) hp.2.1 hp).symm)
    fun _ _ => rfl

/-- The germs of a section of `P` act by its endomorphisms. -/
theorem pullback_act_toGerms {U : Opens X} {V : Opens Y} (h : U ≤ (Opens.map f).obj V)
    (p : P.obj.obj (op V)) (x : (Θ.obj N).val.obj (op U)) :
    (a.pullback hΘ).act U (toGerms h p) x = a.mapEnd hΘ h p x :=
  (a.pullbackRelativeAction hΘ).smul_toGerms h p x

omit [Θ.Additive] in
private theorem isHom_of_locally {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {L₁ L₂ : SheafOfModules.{u} S'} {c₁ : CommutingAction R L₁} {c₂ : CommutingAction R L₂}
    (g : L₁ ⟶ L₂) (hg : ∀ (U : Opens X) (s : R.obj.obj (op U)), ∀ z ∈ U,
      ∃ (W : Opens X) (h : W ≤ U) (t : R.obj.obj (op W)), z ∈ W ∧ R.obj.map (homOfLE h).op s = t ∧
        ∀ x : L₁.val.obj (op W), g.val.app (op W) (c₁.act W t x) =
          c₂.act W t (g.val.app (op W) x)) : c₁.IsHom c₂ g := by
  intro U s x
  choose W h t hz ht hx using fun z : U => hg U s z.1 z.2
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L₂.val.presheaf, L₂.isSheaf⟩ W U (fun z => homOfLE (h z))
    (fun z hzU => Opens.mem_iSup.2 ⟨⟨z, hzU⟩, hz _⟩) _ _ fun z => ?_
  refine (PresheafOfModules.naturality_apply g.val (homOfLE (h z)).op _).symm.trans ?_
  refine (congrArg (g.val.app (op (W z))) ((c₁.map_act (h z) s x).trans
    (congrArg (fun r => c₁.act (W z) r _) (ht z)))).trans ((hx z _).trans ?_)
  refine Eq.trans ?_ ((c₂.map_act (h z) s (g.val.app (op U) x)).trans
    (congrArg (fun r => c₂.act (W z) r _) (ht z))).symm
  exact congrArg (c₂.act (W z) (t z))
    (PresheafOfModules.naturality_apply g.val (homOfLE (h z)).op x)

omit [Θ.Additive] in
/-- A map commuting with the germs of the sections of `P` commutes with `f⁻¹P`. -/
theorem isHom_of_toGerms {L₁ L₂ : SheafOfModules.{u} S'}
    {c₁ : CommutingAction (inverseImageRing f P.obj) L₁}
    {c₂ : CommutingAction (inverseImageRing f P.obj) L₂} (g : L₁ ⟶ L₂)
    (hg : ∀ (U : Opens X) (V : Opens Y) (h : U ≤ (Opens.map f).obj V) (p : P.obj.obj (op V))
      (x : L₁.val.obj (op U)),
      g.val.app (op U) (c₁.act U (toGerms h p) x) = c₂.act U (toGerms h p) (g.val.app (op U) x)) :
    c₁.IsHom c₂ g :=
  isHom_of_locally g fun U s z hz => by
    obtain ⟨W, V, p, hzW, hp⟩ := s.2 z hz
    exact ⟨W, hp.1, toGerms hp.2.1 p, hzW, Subtype.ext (funext fun w => hp.2.2 w.1 w.2),
      hg W V hp.2.1 p⟩

end Pullback

section Self

variable {S₁ S₂ : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}}
  {Θ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S₁} [Θ.Additive] (hΘ : IsLocalAlong (𝟙 Y) Θ)

/-- The action on the image under a functor local along the identity. -/
def map : CommutingAction P (Θ.obj N) where
  act V := a.mapAction hΘ (U := V) (V := V) (le_refl V)
  map_act {V W} i p x := (a.resHom_mapEnd hΘ (U := V) (V := V) (le_refl V) i p x).trans
    (a.mapEnd_map hΘ (U := W) (V := V) i i (le_refl W) p _).symm

variable {a b} in
/-- The image of a commuting map commutes. -/
theorem IsHom.map {g : N ⟶ M} (hg : a.IsHom b g) : (a.map hΘ).IsHom (b.map hΘ) (Θ.map g) :=
  fun V p x => hg.map_mapEnd hΘ (le_refl V) p x

/-- Natural transformations of local functors commute with the actions. -/
theorem isHom_natTrans {Θ₁ : SheafOfModules.{u} S ⥤ SheafOfModules.{u} S₁} [Θ₁.Additive]
    (hΘ₁ : IsLocalAlong (𝟙 Y) Θ₁) (τ : Θ ⟶ Θ₁) :
    (a.map hΘ).IsHom (a.map hΘ₁) (τ.app N) :=
  fun V p x => a.natTrans_mapEnd hΘ (le_refl V) hΘ₁ τ p x

/-- The identity functor keeps the action. -/
theorem map_id_act (V : Opens Y) (p : P.obj.obj (op V)) (x : N.val.obj (op V)) :
    (a.map (IsLocalAlong.id S)).act V p x = a.act V p x := by
  refine ((IsLocalAlong.id S).unitEquiv (U := V) (V := V) (le_refl V) N).injective ?_
  refine (a.unitEquiv_mapEnd (IsLocalAlong.id S) (U := V) (V := V) (le_refl V) p x).trans ?_
  exact (a.map_act (inf_le_right : V ⊓ V ≤ V) p x).symm

variable {Θ' : SheafOfModules.{u} S₁ ⥤ SheafOfModules.{u} S₂} [Θ'.Additive]
  (hΘ' : IsLocalAlong (𝟙 Y) Θ')

/-- The action on the image under a composite is the iterated one. -/
theorem map_map_act (V : Opens Y) (p : P.obj.obj (op V))
    (x : (Θ'.obj (Θ.obj N)).val.obj (op V)) :
    ((a.map hΘ).map hΘ').act V p x = (a.map (hΘ.comp hΘ')).act V p x :=
  a.mapEnd_mapEnd hΘ (U := V) (V := V) (le_refl V) hΘ' (a.map hΘ) p p
    (fun W i y => a.mapEnd_map hΘ (U := W) (V := V) i i (le_refl W) p y) x

variable {G : SheafOfModules.{u} S₁ ⥤ SheafOfModules.{u} S} [G.Additive]
  (hG : IsLocalAlong (𝟙 Y) G) (adj : Θ ⊣ G)

/-- A map out of `Θ N` commutes exactly when its adjunct does. -/
theorem isHom_homEquiv_iff {N' : SheafOfModules.{u} S₁} (c : CommutingAction P N')
    (g : Θ.obj N ⟶ N') : a.IsHom (c.map hG) (adj.homEquiv N N' g) ↔ (a.map hΘ).IsHom c g := by
  have hunit : a.IsHom ((a.map hΘ).map hG) (adj.unit.app N) := fun V p x => by
    refine Eq.trans ?_ (a.map_map_act hΘ hG V p _).symm
    exact (congrArg _ (a.map_id_act V p x).symm).trans
      (a.isHom_natTrans (IsLocalAlong.id S) (hΘ.comp hG) adj.unit V p x)
  have hcounit : ((c.map hG).map hΘ).IsHom c (adj.counit.app N') := fun V p x => by
    refine (congrArg _ (c.map_map_act hG hΘ V p x)).trans ?_
    exact (c.isHom_natTrans (hG.comp hΘ) (IsLocalAlong.id S₁) adj.counit V p x).trans
      (c.map_id_act V p _)
  constructor
  · intro h
    have h' := (h.map hΘ).comp hcounit
    rwa [← adj.homEquiv_symm_apply N N', Equiv.symm_apply_apply] at h'
  · intro h
    rw [adj.homEquiv_unit]
    exact hunit.comp (h.map hG)

end Self

end CommutingAction

end SatakePackage.ClassicalLanglands

end
