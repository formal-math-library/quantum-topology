import Canon.CategoryTheory.Monoidal.Fusion.Dualizable

universe w u₁ v₁ u₂ v₂ u₃ v₃ u₄ v₄

namespace ComponentwiseLinear

open CategoryTheory MonoidalCategory MonoidalLeftAction Functor.LaxLeftLinear

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  {N : Type u₃} [Category.{v₃} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C M] [MonoidalLeftAction C N]
  [∀ c : C, (actionLeft N c).Additive] [∀ c : C, (actionLeft N c).Linear k]

/-- The left `C`-module transformations `F ⟶ G`, as a `k`-submodule of the natural
transformations of the underlying functors.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def submodule (F G : LeftModuleFunctor k C M N) : Submodule k (F.functor ⟶ G.functor) where
  carrier := {η | NatTrans.IsLeftLinear C η}
  add_mem' {α β} hα hβ c m := by
    have e : c ⊴ₗ (α.app m + β.app m) = c ⊴ₗ α.app m + c ⊴ₗ β.app m :=
      (actionLeft N c).map_add
    rw [NatTrans.app_add, NatTrans.app_add, e, Preadditive.add_comp, Preadditive.comp_add]
    exact congrArg₂ (· + ·) (hα c m) (hβ c m)
  zero_mem' c m := by
    have e : c ⊴ₗ (0 : F.functor.obj m ⟶ G.functor.obj m) = 0 := (actionLeft N c).map_zero _ _
    rw [NatTrans.app_zero, NatTrans.app_zero, e, Limits.zero_comp, Limits.comp_zero]
  smul_mem' r η hη c m := by
    have e : c ⊴ₗ (r • η.app m) = r • c ⊴ₗ η.app m := (actionLeft N c).map_smul _ _
    rw [NatTrans.app_smul, NatTrans.app_smul, e, Linear.smul_comp, Linear.comp_smul]
    exact congrArg (r • ·) (hη c m)

/-- The preadditive structure on `Fun_C(M, N)`: sums of left `C`-module transformations are
those of natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[instance_reducible]
def preadditive : Preadditive (LeftModuleFunctor k C M N) where
  homGroup F G := inferInstanceAs (AddCommGroup (submodule F G))
  add_comp _ _ _ α β γ := Subtype.ext (Preadditive.add_comp _ _ _ α.1 β.1 γ.1)
  comp_add _ _ _ α β γ := Subtype.ext (Preadditive.comp_add _ _ _ α.1 β.1 γ.1)

/-- The `k`-linear structure on `Fun_C(M, N)`: scalar multiples of left `C`-module
transformations are those of natural transformations.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
@[instance_reducible]
def linear : letI := preadditive (k := k) (C := C) (M := M) (N := N)
    Linear k (LeftModuleFunctor k C M N) :=
  letI := preadditive (k := k) (C := C) (M := M) (N := N)
  { homModule F G := inferInstanceAs (Module k (submodule F G))
    smul_comp _ _ _ r α β := Subtype.ext (Linear.smul_comp _ _ _ r α.1 β.1)
    comp_smul _ _ _ α r β := Subtype.ext (Linear.comp_smul _ _ _ α.1 r β.1) }

end ComponentwiseLinear

namespace IdentityBalancing

open CategoryTheory MonoidalCategory Limits

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleAction C D M]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Additive]
  [∀ d : D, (MonoidalRightAction.actionRight M d).Linear k]
  [∀ d : D, PreservesFiniteColimits (MonoidalRightAction.actionRight M d)]
  [Preadditive (LeftModuleFunctor k C M C)] [Linear k (LeftModuleFunctor k C M C)]

/-- The evaluation `(m, F) ↦ F m` with the identity balancing, as a `D`-balanced functor, for a
linear structure on `Fun_C(M, C)` whose sums (`hadd`) and scalar multiples (`hsmul`) are computed
on components.
See more: Douglas–Schommer-Pries–Snyder, Dualizable tensor categories, §3.2.1, unnumbered (p. 62).
Catalogue: none; auxiliary to qt-con-functor-dual-bimodule-categories-and-their-unit-counit-maps. -/
def balancedFunctor
    (hadd : ∀ {F G : LeftModuleFunctor k C M C} (α β : F ⟶ G), (α + β).1 = α.1 + β.1)
    (hsmul : ∀ {F G : LeftModuleFunctor k C M C} (r : k) (α : F ⟶ G), (r • α).1 = r • α.1) :
    BalancedFunctor k D M (LeftModuleFunctor k C M C) C where
  functor := LeftModuleFunctor.evaluation (k := k)
  additive := ⟨fun {m m' f g} => by
    ext F
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    rw [NatTrans.app_add]
    exact F.functor.map_add⟩
  linear := ⟨fun {m m'} f r => by
    ext F
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    rw [NatTrans.app_smul]
    exact F.functor.map_smul r f⟩
  additive_obj m := ⟨fun {F G α β} => by
    change (α + β).1.app m = α.1.app m + β.1.app m
    rw [hadd, NatTrans.app_add]⟩
  linear_obj m := ⟨fun {F G} α r => by
    change (r • α).1.app m = r • α.1.app m
    rw [hsmul, NatTrans.app_smul]⟩
  balancing m d F := Iso.refl _
  naturality_left f d F := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_mid m d d' g F := (Category.comp_id _).trans (Category.id_comp _).symm
  naturality_right m d F G α := (Category.comp_id _).trans (Category.id_comp _).symm
  balancing_assoc m d d' F := by
    simp only [Iso.refl_hom]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  balancing_unit m F := by
    simp only [Iso.refl_hom]
    erw [Category.id_comp]
    rfl

end IdentityBalancing
