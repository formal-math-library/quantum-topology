import Canon.HigherCat.LoopGamma
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.SSet.UliftUniverse

/-!
# Arrow spaces of small n-uple simplicial spaces in a larger universe

A small n-uple simplicial space `X` can be regarded as one in a larger universe, level by level.
Its arrows and composition witnesses are then arrows and composition witnesses of the lift: the
same cells of `X`, with the same paths. So lifting preserves identity arrows, composition witnesses
and equivalence of objects.

## Main definitions

* `StandardForms.AnySize.liftUple X`: the lift of an n-uple simplicial space.
* `StandardForms.AnySize.liftArrow X x y`: the map from the lifted space of arrows to the space of
  arrows of the lift.

## Main results

* `StandardForms.AnySize.liftArrow_idHom`: the lift of an identity arrow is an identity arrow.
* `StandardForms.AnySize.isEquivalentObj_up`: the lifts of equivalent objects are equivalent.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

noncomputable section

namespace StandardForms.AnySize

section Spaces

variable {X Y Z : SSet.{0}} {X' Y' Z' : SSet.{w}}

/-- The map on path spaces induced by a map `γ` out of the lift of a small simplicial set: the lift
of a path `p` goes to the path `t ↦ γ (p t)`. -/
def liftedPathMap (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z') :
    SSet.uliftFunctor.{w, 0}.obj (pathSpace Z) ⟶ pathSpace Z' :=
  MonoidalClosed.curry ((SSet.Ulift.simplexIso.{w} ⦋1⦌).inv ▷ _ ≫
    (SSet.Ulift.tensorIso.{w} _ _).inv ≫ SSet.uliftFunctor.{w, 0}.map ((ihom.ev Δ[1]).app Z) ≫ γ)

/-- The ends of the image of a path are the images of its ends. -/
theorem liftedPathMap_ev (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z') (i : Fin 2) :
    liftedPathMap γ ≫ pathSpace.ev Z' i =
      SSet.uliftFunctor.{w, 0}.map (pathSpace.ev Z i) ≫ γ := by
  rw [pathSpace.comp_ev, liftedPathMap, MonoidalClosed.uncurry_curry]
  rfl

/-- The image of a family of paths, as a map out of a cylinder. -/
theorem uncurry_map_liftedPathMap {K : SSet.{0}} (φ : K ⟶ pathSpace Z)
    (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z') :
    MonoidalClosed.uncurry (SSet.uliftFunctor.{w, 0}.map φ ≫ liftedPathMap γ) =
      (SSet.Ulift.simplexIso.{w} ⦋1⦌).inv ▷ _ ≫ (SSet.Ulift.tensorIso.{w} _ _).inv ≫
        SSet.uliftFunctor.{w, 0}.map (MonoidalClosed.uncurry φ) ≫ γ := by
  rw [MonoidalClosed.uncurry_natural_left, liftedPathMap, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_eq, Functor.map_comp]
  rfl

/-- The image of a constant path is constant. -/
theorem const_liftedPathMap (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z') :
    SSet.uliftFunctor.{w, 0}.map (pathSpace.const Z) ≫ liftedPathMap γ =
      γ ≫ pathSpace.const Z' := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_map_liftedPathMap, MonoidalClosed.uncurry_natural_left, pathSpace.const,
    pathSpace.const, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  rfl

/-- The induced maps on path spaces are natural. -/
theorem map_liftedPathMap {W : SSet.{0}} {W' : SSet.{w}} {δ : Z ⟶ W}
    {γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z'} {γ' : SSet.uliftFunctor.{w, 0}.obj W ⟶ W'}
    {δ' : Z' ⟶ W'} (h : SSet.uliftFunctor.{w, 0}.map δ ≫ γ' = γ ≫ δ') :
    SSet.uliftFunctor.{w, 0}.map ((ihom Δ[1]).map δ) ≫ liftedPathMap γ' =
      liftedPathMap γ ≫ (ihom Δ[1]).map δ' := by
  apply MonoidalClosed.uncurry_injective
  rw [uncurry_map_liftedPathMap, MonoidalClosed.uncurry_natural_right, liftedPathMap,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_eq, ihom.ev_naturality]
  simp only [Category.assoc, ← h, Functor.map_comp]

variable {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- The map from the lift of the homotopy fibre product of a small cospan induced by a map out of
the lifted cospan: it applies the three maps to the two points and to the path. -/
def liftedHoPullbackMap (α : SSet.uliftFunctor.{w, 0}.obj X ⟶ X')
    (β : SSet.uliftFunctor.{w, 0}.obj Y ⟶ Y') (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z')
    (hf : SSet.uliftFunctor.{w, 0}.map f ≫ γ = α ≫ f')
    (hg : SSet.uliftFunctor.{w, 0}.map g ≫ γ = β ≫ g') :
    SSet.uliftFunctor.{w, 0}.obj (hoPullback f g) ⟶ hoPullback f' g' :=
  hoPullback.mk (SSet.uliftFunctor.{w, 0}.map (hoPullback.fst f g) ≫ α)
    (SSet.uliftFunctor.{w, 0}.map (hoPullback.snd f g) ≫ β)
    (SSet.uliftFunctor.{w, 0}.map (hoPullback.path f g) ≫ liftedPathMap γ)
    (by rw [Category.assoc, Category.assoc, ← hf, liftedPathMap_ev, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hoPullback.condition₀])
    (by rw [Category.assoc, Category.assoc, ← hg, liftedPathMap_ev, ← Functor.map_comp_assoc,
      ← Functor.map_comp_assoc, hoPullback.condition₁])

variable {A B C : SSet.{0}} {A' B' C' : SSet.{w}} {p : A ⟶ C} {q : B ⟶ C} {p' : A' ⟶ C'}
  {q' : B' ⟶ C'}

/-- The maps out of lifted homotopy fibre products are natural in both cospans. -/
theorem map_liftedHoPullbackMap {α : SSet.uliftFunctor.{w, 0}.obj X ⟶ X'}
    {β : SSet.uliftFunctor.{w, 0}.obj Y ⟶ Y'} {γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z'}
    {hf : SSet.uliftFunctor.{w, 0}.map f ≫ γ = α ≫ f'}
    {hg : SSet.uliftFunctor.{w, 0}.map g ≫ γ = β ≫ g'}
    {α₁ : SSet.uliftFunctor.{w, 0}.obj A ⟶ A'} {β₁ : SSet.uliftFunctor.{w, 0}.obj B ⟶ B'}
    {γ₁ : SSet.uliftFunctor.{w, 0}.obj C ⟶ C'}
    {hp : SSet.uliftFunctor.{w, 0}.map p ≫ γ₁ = α₁ ≫ p'}
    {hq : SSet.uliftFunctor.{w, 0}.map q ≫ γ₁ = β₁ ≫ q'}
    {a : X ⟶ A} {b : Y ⟶ B} {c : Z ⟶ C} {ha : f ≫ c = a ≫ p} {hb : g ≫ c = b ≫ q}
    {a' : X' ⟶ A'} {b' : Y' ⟶ B'} {c' : Z' ⟶ C'} {ha' : f' ≫ c' = a' ≫ p'}
    {hb' : g' ≫ c' = b' ≫ q'} (e₁ : SSet.uliftFunctor.{w, 0}.map a ≫ α₁ = α ≫ a')
    (e₂ : SSet.uliftFunctor.{w, 0}.map b ≫ β₁ = β ≫ b')
    (e₃ : SSet.uliftFunctor.{w, 0}.map c ≫ γ₁ = γ ≫ c') :
    SSet.uliftFunctor.{w, 0}.map (hoPullback.map a b c ha hb) ≫ liftedHoPullbackMap α₁ β₁ γ₁ hp hq =
      liftedHoPullbackMap α β γ hf hg ≫ hoPullback.map a' b' c' ha' hb' := by
  refine hoPullback.hom_ext ?_ ?_ ?_
  · rw [liftedHoPullbackMap, liftedHoPullbackMap, Category.assoc, Category.assoc,
      hoPullback.map_fst, hoPullback.mk_fst, hoPullback.mk_fst_assoc, ← Functor.map_comp_assoc,
      hoPullback.map_fst, Functor.map_comp_assoc, Category.assoc, e₁]
  · rw [liftedHoPullbackMap, liftedHoPullbackMap, Category.assoc, Category.assoc,
      hoPullback.map_snd, hoPullback.mk_snd, hoPullback.mk_snd_assoc, ← Functor.map_comp_assoc,
      hoPullback.map_snd, Functor.map_comp_assoc, Category.assoc, e₂]
  · rw [liftedHoPullbackMap, liftedHoPullbackMap, Category.assoc, Category.assoc,
      hoPullback.map_path, hoPullback.mk_path, hoPullback.mk_path_assoc, ← Functor.map_comp_assoc,
      hoPullback.map_path, Functor.map_comp_assoc, Category.assoc, map_liftedPathMap e₃]

/-- The image of the lift of a point with a constant path has a constant path. -/
theorem liftedHoPullbackMap_up_lift {a : Δ[0] ⟶ X} {b : Δ[0] ⟶ Y} (s : a ≫ f = b ≫ g)
    (α : SSet.uliftFunctor.{w, 0}.obj X ⟶ X') (β : SSet.uliftFunctor.{w, 0}.obj Y ⟶ Y')
    (γ : SSet.uliftFunctor.{w, 0}.obj Z ⟶ Z')
    (hf : SSet.uliftFunctor.{w, 0}.map f ≫ γ = α ≫ f')
    (hg : SSet.uliftFunctor.{w, 0}.map g ≫ γ = β ≫ g') :
    (liftedHoPullbackMap α β γ hf hg).app (op ⦋0⦌)
        (ULift.up (SSet.yonedaEquiv (hoPullback.lift s))) =
      SSet.yonedaEquiv (hoPullback.lift
        (a := (SSet.Ulift.simplexIso.{w} ⦋0⦌).inv ≫ SSet.uliftFunctor.{w, 0}.map a ≫ α)
        (b := (SSet.Ulift.simplexIso.{w} ⦋0⦌).inv ≫ SSet.uliftFunctor.{w, 0}.map b ≫ β)
        (by
          simp only [Category.assoc]
          rw [← hf, ← hg, ← Functor.map_comp_assoc, s, Functor.map_comp_assoc])) := by
  refine Eq.trans (b := SSet.yonedaEquiv ((SSet.Ulift.simplexIso.{w} ⦋0⦌).inv ≫
    SSet.uliftFunctor.{w, 0}.map (hoPullback.lift s) ≫ liftedHoPullbackMap α β γ hf hg)) rfl
    (congrArg SSet.yonedaEquiv (hoPullback.hom_ext ?_ ?_ ?_))
  · rw [liftedHoPullbackMap, Category.assoc, Category.assoc, hoPullback.mk_fst,
      ← Functor.map_comp_assoc, hoPullback.lift_fst, hoPullback.lift_fst]
  · rw [liftedHoPullbackMap, Category.assoc, Category.assoc, hoPullback.mk_snd,
      ← Functor.map_comp_assoc, hoPullback.lift_snd, hoPullback.lift_snd]
  · rw [liftedHoPullbackMap, Category.assoc, Category.assoc, hoPullback.mk_path,
      ← Functor.map_comp_assoc, hoPullback.lift_path, hoPullback.lift_path, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, const_liftedPathMap, reassoc_of% hf]
    simp only [Category.assoc]

end Spaces

section Levelwise

variable {J : Type*} [Category J] {F G H : J ⥤ SSet.{0}} {F' G' H' : J ⥤ SSet.{w}}
  {f : F ⟶ H} {g : G ⟶ H} {f' : F' ⟶ H'} {g' : G' ⟶ H'}

/-- The map from the lift of a levelwise homotopy fibre product induced by a map out of the lifted
cospan of diagrams. -/
def liftedHoPullbackFunctorMap (a : F ⋙ SSet.uliftFunctor.{w, 0} ⟶ F')
    (b : G ⋙ SSet.uliftFunctor.{w, 0} ⟶ G') (c : H ⋙ SSet.uliftFunctor.{w, 0} ⟶ H')
    (h₁ : Functor.whiskerRight f _ ≫ c = a ≫ f') (h₂ : Functor.whiskerRight g _ ≫ c = b ≫ g') :
    hoPullbackFunctor f g ⋙ SSet.uliftFunctor.{w, 0} ⟶ hoPullbackFunctor f' g' where
  app j := liftedHoPullbackMap (a.app j) (b.app j) (c.app j) (NatTrans.congr_app h₁ j)
    (NatTrans.congr_app h₂ j)
  naturality _ _ φ :=
    map_liftedHoPullbackMap (ha := (f.naturality φ).symm) (hb := (g.naturality φ).symm)
      (ha' := (f'.naturality φ).symm) (hb' := (g'.naturality φ).symm) (a.naturality φ)
      (b.naturality φ) (c.naturality φ)

variable {A B C : J ⥤ SSet.{0}} {A' B' C' : J ⥤ SSet.{w}} {p : A ⟶ C} {q : B ⟶ C}
  {p' : A' ⟶ C'} {q' : B' ⟶ C'}

/-- The maps out of lifted levelwise homotopy fibre products are natural in both cospans. -/
theorem whiskerRight_map_liftedHoPullbackFunctorMap {α : F ⋙ SSet.uliftFunctor.{w, 0} ⟶ F'}
    {β : G ⋙ SSet.uliftFunctor.{w, 0} ⟶ G'} {γ : H ⋙ SSet.uliftFunctor.{w, 0} ⟶ H'}
    {hf : Functor.whiskerRight f _ ≫ γ = α ≫ f'} {hg : Functor.whiskerRight g _ ≫ γ = β ≫ g'}
    {α₁ : A ⋙ SSet.uliftFunctor.{w, 0} ⟶ A'} {β₁ : B ⋙ SSet.uliftFunctor.{w, 0} ⟶ B'}
    {γ₁ : C ⋙ SSet.uliftFunctor.{w, 0} ⟶ C'}
    {hp : Functor.whiskerRight p _ ≫ γ₁ = α₁ ≫ p'} {hq : Functor.whiskerRight q _ ≫ γ₁ = β₁ ≫ q'}
    {a : F ⟶ A} {b : G ⟶ B} {c : H ⟶ C} {ha : f ≫ c = a ≫ p} {hb : g ≫ c = b ≫ q}
    {a' : F' ⟶ A'} {b' : G' ⟶ B'} {c' : H' ⟶ C'} {ha' : f' ≫ c' = a' ≫ p'}
    {hb' : g' ≫ c' = b' ≫ q'} (e₁ : Functor.whiskerRight a _ ≫ α₁ = α ≫ a')
    (e₂ : Functor.whiskerRight b _ ≫ β₁ = β ≫ b') (e₃ : Functor.whiskerRight c _ ≫ γ₁ = γ ≫ c') :
    Functor.whiskerRight (hoPullbackFunctor.map a b c ha hb) _ ≫
        liftedHoPullbackFunctorMap α₁ β₁ γ₁ hp hq =
      liftedHoPullbackFunctorMap α β γ hf hg ≫ hoPullbackFunctor.map a' b' c' ha' hb' := by
  ext j : 2
  exact map_liftedHoPullbackMap (hf := NatTrans.congr_app hf j) (hg := NatTrans.congr_app hg j)
    (hp := NatTrans.congr_app hp j) (hq := NatTrans.congr_app hq j)
    (ha := NatTrans.congr_app ha j) (hb := NatTrans.congr_app hb j)
    (ha' := NatTrans.congr_app ha' j) (hb' := NatTrans.congr_app hb' j)
    (NatTrans.congr_app e₁ j) (NatTrans.congr_app e₂ j) (NatTrans.congr_app e₃ j)

end Levelwise

/-- A small n-uple simplicial space in the universe `w`: every space keeps its simplices. -/
abbrev liftUple {n : ℕ} (X : NUpleSimplicialSpace.{0} n) : NUpleSimplicialSpace.{w} n :=
  X ⋙ SSet.uliftFunctor.{w, 0}

section Arrows

/-- The map from the lifted constant diagram on the point to the constant diagram on the point. -/
def liftedPoint (J : Type*) [Category J] :
    (Functor.const J).obj (Δ[0] : SSet.{0}) ⋙ SSet.uliftFunctor.{w, 0} ⟶
      (Functor.const J).obj (Δ[0] : SSet.{w}) where
  app _ := (SSet.Ulift.simplexIso.{w} ⦋0⦌).hom
  naturality _ _ _ := rfl

variable {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 1))

/-- The map from the lift of the space of arrows from `x` to `y` to the space of arrows of the lift
from the lift of `x` to that of `y`: it lifts the cell and the two paths of an arrow. -/
def liftArrow (x y : X.Obj) :
    liftUple.{w} (X.homSpace x y) ⟶ (liftUple.{w} X).homSpace (ULift.up x) (ULift.up y) :=
  liftedHoPullbackFunctorMap (𝟙 (X.curry.obj (op ⦋1⦌) ⋙ SSet.uliftFunctor.{w, 0})) (liftedPoint _)
    (lift (Functor.whiskerRight (fst _ _) _) (Functor.whiskerRight (snd _ _) _))
    (by ext : 1 <;> rfl) (by ext : 1 <;> rfl)

/-- The lift of the identity arrow of an object is the identity arrow of its lift. -/
theorem liftArrow_idHom (x : X.Obj) :
    objMap (liftArrow.{w} X x x) (ULift.up (X.idHom x)) =
      (liftUple.{w} X).idHom (ULift.up x) := by
  unfold idHom
  refine (liftedHoPullbackMap_up_lift _ _ _ _ (by ext : 1; rfl) (by ext : 1; rfl)).trans
    (congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ rfl ?_))
  exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

variable {X} in
/-- The lifts of arrows are natural: the lift of the image of an arrow under a map `g` is the image
of its lift under the lift of `g`. -/
theorem liftArrow_naturality {X' : NUpleSimplicialSpace.{0} (n + 1)} (g : X ⟶ X') {x y : X.Obj}
    {x' y' : X'.Obj} (hx : objMap g x = x') (hy : objMap g y = y') :
    Functor.whiskerRight (homSpaceMapOfEq g hx hy) _ ≫ liftArrow.{w} X' x' y' =
      liftArrow X x y ≫ homSpaceMapOfEq (X := liftUple.{w} X) (Y := liftUple.{w} X')
        (Functor.whiskerRight g _) (congrArg ULift.up hx) (congrArg ULift.up hy) :=
  whiskerRight_map_liftedHoPullbackFunctorMap rfl rfl (by ext : 1 <;> rfl)

/-- The map from the lift of the space of composition witnesses over three objects to the space of
composition witnesses of the lift: it lifts the triangle and the three paths of a witness. -/
def liftWitness (x y z : X.Obj) :
    liftUple.{w} (X.compSpace x y z) ⟶
      (liftUple.{w} X).compSpace (ULift.up x) (ULift.up y) (ULift.up z) :=
  liftedHoPullbackFunctorMap (𝟙 (X.curry.obj (op ⦋2⦌) ⋙ SSet.uliftFunctor.{w, 0})) (liftedPoint _)
    (lift (Functor.whiskerRight (fst _ _) _) (lift (Functor.whiskerRight (snd _ _ ≫ fst _ _) _)
      (Functor.whiskerRight (snd _ _ ≫ snd _ _) _)))
    (by ext : 1; exacts [rfl, by ext : 1 <;> rfl]) (by ext : 1; exacts [rfl, by ext : 1 <;> rfl])

/-- The first arrow of the lift of a composition witness is the lift of its first arrow. -/
theorem liftWitness_compFirst (x y z : X.Obj) :
    Functor.whiskerRight (X.compFirst x y z) _ ≫ liftArrow.{w} X x y =
      liftWitness X x y z ≫ (liftUple.{w} X).compFirst _ _ _ :=
  whiskerRight_map_liftedHoPullbackFunctorMap rfl rfl (by ext : 1 <;> rfl)

/-- The second arrow of the lift of a composition witness is the lift of its second arrow. -/
theorem liftWitness_compSecond (x y z : X.Obj) :
    Functor.whiskerRight (X.compSecond x y z) _ ≫ liftArrow.{w} X y z =
      liftWitness X x y z ≫ (liftUple.{w} X).compSecond _ _ _ :=
  whiskerRight_map_liftedHoPullbackFunctorMap rfl rfl (by ext : 1 <;> rfl)

/-- The composite arrow of the lift of a composition witness is the lift of its composite arrow. -/
theorem liftWitness_compComposite (x y z : X.Obj) :
    Functor.whiskerRight (X.compComposite x y z) _ ≫ liftArrow.{w} X x z =
      liftWitness X x y z ≫ (liftUple.{w} X).compComposite _ _ _ :=
  whiskerRight_map_liftedHoPullbackFunctorMap rfl rfl (by ext : 1 <;> rfl)

end Arrows

/-- The lifts of equivalent objects are equivalent. -/
theorem isEquivalentObj_up : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{0} n} {x y : X.Obj},
    IsEquivalentObj X x y → IsEquivalentObj (liftUple.{w} X) (ULift.up x) (ULift.up y)
  | 0, _, _, _, h =>
    congrArg (SSet.π₀.lift (fun v => SSet.π₀.mk (X := SSet.uliftFunctor.{w, 0}.obj _) (ULift.up v))
      fun _ _ e => SSet.π₀.sound (.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq)
        (congrArg ULift.up e.tgt_eq))) h
  | n + 1, X, x, y, ⟨u, v, ⟨t, h1, h2, h3⟩, ⟨t', h1', h2', h3'⟩⟩ => by
    let F : ∀ a b : X.Obj, Quot (IsEquivalentObj (X.homSpace a b)) →
        Quot (IsEquivalentObj ((liftUple.{w} X).homSpace (ULift.up a) (ULift.up b))) :=
      fun a b => Quot.map (fun c => objMap (liftArrow X a b) (ULift.up c))
        fun _ _ h => isEquivalentObj_objMap (liftArrow X a b) (isEquivalentObj_up h)
    have c1 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap ((liftUple.{w} X).compFirst _ _ _) (objMap (liftWitness X a b c) (ULift.up s)) =
          objMap (liftArrow X a b) (ULift.up (objMap (X.compFirst a b c) s)) := fun a b c s =>
      (congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compFirst X a b c)).symm
    have c2 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap ((liftUple.{w} X).compSecond _ _ _) (objMap (liftWitness X a b c) (ULift.up s)) =
          objMap (liftArrow X b c) (ULift.up (objMap (X.compSecond a b c) s)) := fun a b c s =>
      (congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compSecond X a b c)).symm
    have c3 : ∀ (a b c : X.Obj) (s : (X.compSpace a b c).Obj),
        objMap ((liftUple.{w} X).compComposite _ _ _) (objMap (liftWitness X a b c) (ULift.up s)) =
          objMap (liftArrow X a c) (ULift.up (objMap (X.compComposite a b c) s)) := fun a b c s =>
      (congrArg (fun φ => objMap φ (ULift.up s)) (liftWitness_compComposite X a b c)).symm
    refine ⟨F x y u, F y x v, ⟨objMap (liftWitness X x y x) (ULift.up t), ?_, ?_, ?_⟩,
      ⟨objMap (liftWitness X y x y) (ULift.up t'), ?_, ?_, ?_⟩⟩
    · exact (congrArg (Quot.mk _) (c1 x y x t)).trans (congrArg (F x y) h1)
    · exact (congrArg (Quot.mk _) (c2 x y x t)).trans (congrArg (F y x) h2)
    · exact (congrArg (Quot.mk _) (c3 x y x t)).trans ((congrArg (F x x) h3).trans
        (congrArg (Quot.mk _) (liftArrow_idHom X x)))
    · exact (congrArg (Quot.mk _) (c1 y x y t')).trans (congrArg (F y x) h1')
    · exact (congrArg (Quot.mk _) (c2 y x y t')).trans (congrArg (F x y) h2')
    · exact (congrArg (Quot.mk _) (c3 y x y t')).trans ((congrArg (F y y) h3').trans
        (congrArg (Quot.mk _) (liftArrow_idHom X y)))

end StandardForms.AnySize
