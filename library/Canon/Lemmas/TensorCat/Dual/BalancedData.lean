/-
Balanced functors out of categories of generators: module functors over a monoidal functor
and the restriction of a balanced functor along them.
-/
import Canon.Lemmas.TensorCat.Dual.AveragingRestrict
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BimoduleBalanced

/-!
# Balanced functors on generators

A relative Deligne tensor product of module categories that are themselves Deligne tensor
products is studied on generators: the module categories `M` and `N` over `W` receive
functors `V : Y ⥤ M` and `V' : Y' ⥤ N` from categories without linear structure, the
monoidal category `W` receives a monoidal functor `U : X ⥤ W`, and `X` acts on `Y` and on
`Y'` in such a way that `V` and `V'` commute with the actions through `U`.

* `TensorCat.BalancedData X M N L`: a functor of two variables with a balancing, for
  categories without linear structure. Nothing is asked about exactness.
* `TensorCat.RightLinearOver U V`, `TensorCat.LeftLinearOver U V`: the functor `V` commutes
  with the actions through the monoidal functor `U`, by isomorphisms
  `V (y ⊙ᵣ x) ≅ V y ⊙ᵣ U x`, respectively `V (x ⊙ₗ y) ≅ U x ⊙ₗ V y`, that are compatible
  with the associators and the unitors of the actions and with the tensorator and the unit
  comparison of `U`.
* `TensorCat.BalancedFunctor.restrictData`: the restriction of a balanced functor on
  `M × N` to the generators, a `TensorCat.BalancedData X Y Y' L`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄

/-- A functor of two variables `M × N → L` with a balancing over a monoidal category `X`
that acts on `M` from the right and on `N` from the left: isomorphisms
`F (m ⊙ᵣ x, n) ≅ F (m, x ⊙ₗ n)`, natural in the three variables, that satisfy the pentagon
and the triangle of a balanced functor. The categories carry no linear structure and
nothing is asked about exactness. -/
structure BalancedData (X : Type u₁) [Category.{v₁} X] [MonoidalCategory X] (M : Type u₂)
    [Category.{v₂} M] [MonoidalRightAction X M] (N : Type u₃) [Category.{v₃} N]
    [MonoidalLeftAction X N] (L : Type u₄) [Category.{v₄} L] where
  /-- The underlying functor of two variables, `m ↦ n ↦ F (m, n)`. -/
  functor : M ⥤ N ⥤ L
  /-- The balancing isomorphism `F (m ⊙ᵣ x, n) ≅ F (m, x ⊙ₗ n)`. -/
  balancing (m : M) (x : X) (n : N) :
    (functor.obj (m ⊙ᵣ x)).obj n ≅ (functor.obj m).obj (x ⊙ₗ n)
  /-- The balancing is natural in the three variables. -/
  balancing_naturality {m m' : M} {x x' : X} {n n' : N} (f : m ⟶ m') (g : x ⟶ x')
      (h : n ⟶ n') :
    (functor.map (f ⊙ᵣₘ g)).app n ≫ (functor.obj (m' ⊙ᵣ x')).map h ≫
        (balancing m' x' n').hom =
      (balancing m x n).hom ≫ (functor.map f).app (x ⊙ₗ n) ≫
        (functor.obj m').map (g ⊙ₗₘ h)
  /-- The pentagon: compatibility of the balancing with the associators of the actions. -/
  pentagon (m : M) (x x' : X) (n : N) :
    (functor.map (αᵣ m x x').hom).app n ≫ (balancing (m ⊙ᵣ x) x' n).hom ≫
        (balancing m x (x' ⊙ₗ n)).hom =
      (balancing m (x ⊗ x') n).hom ≫ (functor.obj m).map (αₗ x x' n).hom
  /-- The triangle: compatibility of the balancing with the unitors of the actions. -/
  triangle (m : M) (n : N) :
    (balancing m (𝟙_ X) n).hom ≫ (functor.obj m).map (λₗ n).hom =
      (functor.map (ρᵣ m).hom).app n

namespace BalancedData

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {M : Type u₂} [Category.{v₂} M]
  [MonoidalRightAction X M] {N : Type u₃} [Category.{v₃} N] [MonoidalLeftAction X N]
  {L : Type u₄} [Category.{v₄} L]

/-- An isomorphism between two functors of two variables with balancings: isomorphisms
`Φ (m, n) ≅ Ψ (m, n)`, natural in both variables, that take the balancing of `Φ` to that of
`Ψ`. -/
structure Iso (Φ Ψ : BalancedData X M N L) where
  /-- The isomorphism `Φ (m, n) ≅ Ψ (m, n)`. -/
  iso (m : M) (n : N) : (Φ.functor.obj m).obj n ≅ (Ψ.functor.obj m).obj n
  naturality_left {m m' : M} (f : m ⟶ m') (n : N) :
    (Φ.functor.map f).app n ≫ (iso m' n).hom = (iso m n).hom ≫ (Ψ.functor.map f).app n
  naturality_right (m : M) {n n' : N} (g : n ⟶ n') :
    (Φ.functor.obj m).map g ≫ (iso m n').hom = (iso m n).hom ≫ (Ψ.functor.obj m).map g
  comm (m : M) (x : X) (n : N) :
    (Φ.balancing m x n).hom ≫ (iso m (x ⊙ₗ n)).hom =
      (iso (m ⊙ᵣ x) n).hom ≫ (Ψ.balancing m x n).hom

/-- A functor of two variables with a balancing, followed by a functor `H : L ⥤ L'`. -/
def postcomp {L' : Type u} [Category.{v} L'] (Φ : BalancedData X M N L) (H : L ⥤ L') :
    BalancedData X M N L' where
  functor := Φ.functor ⋙ (Functor.whiskeringRight N L L').obj H
  balancing m x n := H.mapIso (Φ.balancing m x n)
  balancing_naturality f g h := by
    have := congrArg H.map (Φ.balancing_naturality f g h)
    simp only [Functor.map_comp] at this
    simpa using this
  pentagon m x x' n := by
    have := congrArg H.map (Φ.pentagon m x x' n)
    simp only [Functor.map_comp] at this
    simpa using this
  triangle m n := by
    have := congrArg H.map (Φ.triangle m n)
    simp only [Functor.map_comp] at this
    simpa using this

end BalancedData

section LinearOver

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  {W : Type u₂} [Category.{v₂} W] [MonoidalCategory W]
  {Y : Type u₃} [Category.{v₃} Y] {M : Type u₄} [Category.{v₄} M]

/-- The functor `V : Y ⥤ M` commutes with right actions through the monoidal functor
`U : X ⥤ W`, where `X` acts on `Y` and `W` acts on `M`: isomorphisms
`V (y ⊙ᵣ x) ≅ V y ⊙ᵣ U x`, natural in both variables and compatible with the associators
and the unitors of the two actions through the tensorator and the unit comparison of
`U`. -/
structure RightLinearOver [MonoidalRightAction X Y] [MonoidalRightAction W M] (U : X ⥤ W)
    [U.Monoidal] (V : Y ⥤ M) where
  /-- The isomorphism `V (y ⊙ᵣ x) ≅ V y ⊙ᵣ U x`. -/
  iso (y : Y) (x : X) : V.obj (y ⊙ᵣ x) ≅ V.obj y ⊙ᵣ U.obj x
  naturality_left {y y' : Y} (g : y ⟶ y') (x : X) :
    V.map (g ⊵ᵣ x) ≫ (iso y' x).hom = (iso y x).hom ≫ V.map g ⊵ᵣ U.obj x
  naturality_right (y : Y) {x x' : X} (f : x ⟶ x') :
    V.map (y ⊴ᵣ f) ≫ (iso y x').hom = (iso y x).hom ≫ V.obj y ⊴ᵣ U.map f
  associativity (y : Y) (x x' : X) :
    (iso y (x ⊗ x')).hom ≫ V.obj y ⊴ᵣ δ U x x' ≫
        (αᵣ (V.obj y) (U.obj x) (U.obj x')).hom =
      V.map (αᵣ y x x').hom ≫ (iso (y ⊙ᵣ x) x').hom ≫ (iso y x).hom ⊵ᵣ U.obj x'
  unitality (y : Y) :
    (iso y (𝟙_ X)).hom ≫ V.obj y ⊴ᵣ η U ≫ (ρᵣ (V.obj y)).hom = V.map (ρᵣ y).hom

/-- The functor `V : Y ⥤ M` commutes with left actions through the monoidal functor
`U : X ⥤ W`, where `X` acts on `Y` and `W` acts on `M`: isomorphisms
`V (x ⊙ₗ y) ≅ U x ⊙ₗ V y`, natural in both variables and compatible with the associators
and the unitors of the two actions through the tensorator and the unit comparison of
`U`. -/
structure LeftLinearOver [MonoidalLeftAction X Y] [MonoidalLeftAction W M] (U : X ⥤ W)
    [U.Monoidal] (V : Y ⥤ M) where
  /-- The isomorphism `V (x ⊙ₗ y) ≅ U x ⊙ₗ V y`. -/
  iso (x : X) (y : Y) : V.obj (x ⊙ₗ y) ≅ U.obj x ⊙ₗ V.obj y
  naturality_left {x x' : X} (f : x ⟶ x') (y : Y) :
    V.map (f ⊵ₗ y) ≫ (iso x' y).hom = (iso x y).hom ≫ U.map f ⊵ₗ V.obj y
  naturality_right (x : X) {y y' : Y} (g : y ⟶ y') :
    V.map (x ⊴ₗ g) ≫ (iso x y').hom = (iso x y).hom ≫ U.obj x ⊴ₗ V.map g
  associativity (x x' : X) (y : Y) :
    (iso (x ⊗ x') y).hom ≫ δ U x x' ⊵ₗ V.obj y ≫
        (αₗ (U.obj x) (U.obj x') (V.obj y)).hom =
      V.map (αₗ x x' y).hom ≫ (iso x (x' ⊙ₗ y)).hom ≫ U.obj x ⊴ₗ (iso x' y).hom
  unitality (y : Y) :
    (iso (𝟙_ X) y).hom ≫ η U ⊵ₗ V.obj y ≫ (λₗ (V.obj y)).hom = V.map (λₗ y).hom

/-- A left linear structure over `U₁` and a right linear structure over `U₂` on the same
functor `V : Y ⥤ M` between bimodule categories are compatible when they commute with each
other up to the middle associators of `Y` and of `M`. -/
def IsBilinearOver {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {A' : Type u₁}
    [Category.{v₁} A'] [MonoidalCategory A'] {X' : Type u₁} [Category.{v₁} X']
    [MonoidalCategory X'] {W' : Type u₁} [Category.{v₁} W'] [MonoidalCategory W']
    {Z : Type u₁} [Category.{v₁} Z] {P : Type u₁} [Category.{v₁} P] [MonoidalLeftAction A Z]
    [MonoidalRightAction X' Z] [BimoduleCategory A X' Z] [MonoidalLeftAction A' P]
    [MonoidalRightAction W' P] [BimoduleCategory A' W' P] {U₁ : A ⥤ A'} [U₁.Monoidal]
    {U₂ : X' ⥤ W'} [U₂.Monoidal] {F : Z ⥤ P} (l : LeftLinearOver U₁ F)
    (r : RightLinearOver U₂ F) : Prop :=
  ∀ (a : A) (z : Z) (x : X'),
    F.map (BimoduleCategory.middleAssocIso a z x).hom ≫ (l.iso a (z ⊙ᵣ x)).hom ≫
        U₁.obj a ⊴ₗ (r.iso z x).hom =
      (r.iso (a ⊙ₗ z) x).hom ≫ (l.iso a z).hom ⊵ᵣ U₂.obj x ≫
        (BimoduleCategory.middleAssocIso (U₁.obj a) (F.obj z) (U₂.obj x)).hom

end LinearOver

section Restrict

variable {k : Type w} [Field k]
  {X : Type u} [Category.{v} X] [MonoidalCategory X]
  {W : Type u} [Category.{v} W] [MonoidalCategory W]
  {Y : Type u} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type u} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

attribute [local instance] RestrictAlong.rightAction RestrictAlong.action

/-- A functor to `M`, as a functor to the category `M` with an action restricted along
`U`. -/
def RestrictAlong.toRestrict {Z : Type u₁} [Category.{v₁} Z] {P : Type u₂} [Category.{v₂} P]
    (U : X ⥤ W) (F : Z ⥤ P) : Z ⥤ RestrictAlong U P :=
  F

/-- A functor that commutes with right actions through `U` is a right linear functor, in
the sense of Mathlib, to the category with the action restricted along `U`. -/
@[reducible]
def RightLinearOver.rightLinear (r : RightLinearOver U V) :
    Functor.RightLinear (RestrictAlong.toRestrict U V) X :=
  rightLinearOfLineator (RestrictAlong.toRestrict U V) r.iso
    (fun y _ _ f => r.naturality_right y f) (fun g x => r.naturality_left g x)
    (fun y x x' => r.associativity y x x') (fun y => r.unitality y)

/-- A functor that commutes with left actions through `U` is a left linear functor, in the
sense of Mathlib, to the category with the action restricted along `U`. -/
@[reducible]
def LeftLinearOver.leftLinear (l : LeftLinearOver U V') :
    Functor.LeftLinear (RestrictAlong.toRestrict U V') X :=
  leftLinearOfLineator (RestrictAlong.toRestrict U V') l.iso
    (fun f y => l.naturality_left f y) (fun x _ _ g => l.naturality_right x g)
    (fun x x' y => l.associativity x x' y) (fun y => l.unitality y)

/-- The restriction of a `W`-balanced functor on `M × N` to generators: for functors
`V : Y ⥤ M` and `V' : Y' ⥤ N` that commute with the actions through a monoidal functor
`U : X ⥤ W`, the functor `(y, y') ↦ B (V y, V' y')` with the balancing
`B (V (y ⊙ᵣ x), V' y') ≅ B (V y ⊙ᵣ U x, V' y') ≅ B (V y, U x ⊙ₗ V' y') ≅ B (V y, V' (x ⊙ₗ y'))`. -/
noncomputable def BalancedFunctor.restrictData (B : BalancedFunctor k W M N L)
    (r : RightLinearOver U V) (l : LeftLinearOver U V') : BalancedData X Y Y' L :=
  letI := r.rightLinear
  letI := l.leftLinear
  { functor := V ⋙ B.functor ⋙ (Functor.whiskeringLeft Y' N L).obj V'
    balancing := fun y x y' =>
      (B.functor.mapIso (r.iso y x)).app (V'.obj y') ≪≫
        B.balancing (V.obj y) (U.obj x) (V'.obj y') ≪≫
          (B.functor.obj (V.obj y)).mapIso (l.iso x y').symm
    balancing_naturality := fun f g h =>
      (B.restrict U).restrictBalancing_naturality (RestrictAlong.toRestrict U V)
        (RestrictAlong.toRestrict U V') f g h
    pentagon := fun y x x' y' =>
      (B.restrict U).restrictBalancing_pentagon (RestrictAlong.toRestrict U V)
        (RestrictAlong.toRestrict U V') y x x' y'
    triangle := fun y y' =>
      (B.restrict U).restrictBalancing_triangle (RestrictAlong.toRestrict U V)
        (RestrictAlong.toRestrict U V') y y' }

/-- The functor of the restriction of a balanced functor `B` along `V` and `V'`, on objects: `(y,
y') ↦ B (V y, V' y')`. -/
@[simp]
theorem BalancedFunctor.restrictData_functor_obj_obj (B : BalancedFunctor k W M N L)
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (y : Y) (y' : Y') :
    ((B.restrictData r l).functor.obj y).obj y' = (B.functor.obj (V.obj y)).obj (V'.obj y') :=
  rfl

/-- The balancing of the restriction of a balanced functor `B` along `V` and `V'`: the lineator of
`V`, the balancing of `B`, and the inverse of the lineator of `V'`. -/
theorem BalancedFunctor.restrictData_balancing_hom (B : BalancedFunctor k W M N L)
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (y : Y) (x : X) (y' : Y') :
    ((B.restrictData r l).balancing y x y').hom =
      (B.functor.map (r.iso y x).hom).app (V'.obj y') ≫
        (B.balancing (V.obj y) (U.obj x) (V'.obj y')).hom ≫
          (B.functor.obj (V.obj y)).map (l.iso x y').inv :=
  rfl

end Restrict

end TensorCat
