import Canon.Other.Proofs.HigherCategory.TensorMorita.Bimodule

/-!
# The relative tensor product of module categories

For a right `C`-module category `M` and a left `C`-module category `N`, balanced functors out of
`M` and `N`, their transformations, and the universal property that characterises the relative
tensor product.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v u₁ u₂ u₃ u₄ u₅ u

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
  (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]

/-- A `C`-balanced functor out of a right module category `M` and a left module category `N`: a
bifunctor, right exact linear in each variable, with a natural isomorphism
`F (m ⊙ᵣ c) n ≅ F m (c ⊙ₗ n)` satisfying the pentagon and triangle identities.


-/
structure BalancedFunctor (L : Type u₄) [Category.{v₄} L] [Preadditive L] [Linear k L] where
  /-- The underlying bifunctor. -/
  toFunctor : M ⥤ N ⥤ L
  /-- Right exact linear in the second variable. -/
  rightExactLinear_left (m : M) : IsRightExactLinear k (toFunctor.obj m)
  /-- Right exact linear in the first variable. -/
  rightExactLinear_right (n : N) : IsRightExactLinear k (toFunctor.flip.obj n)
  /-- The balancing. -/
  balance (m : M) (c : C) (n : N) :
    (toFunctor.obj (m ⊙ᵣ c)).obj n ≅ (toFunctor.obj m).obj (c ⊙ₗ n)
  /-- The balancing is natural in the object of `M`. -/
  balance_naturality_left {m m' : M} (f : m ⟶ m') (c : C) (n : N) :
    (toFunctor.map (f ⊵ᵣ c)).app n ≫ (balance m' c n).hom =
      (balance m c n).hom ≫ (toFunctor.map f).app (c ⊙ₗ n)
  /-- The balancing is natural in the object of `C`. -/
  balance_naturality_middle (m : M) {c c' : C} (g : c ⟶ c') (n : N) :
    (toFunctor.map (m ⊴ᵣ g)).app n ≫ (balance m c' n).hom =
      (balance m c n).hom ≫ (toFunctor.obj m).map (g ⊵ₗ n)
  /-- The balancing is natural in the object of `N`. -/
  balance_naturality_right (m : M) (c : C) {n n' : N} (h : n ⟶ n') :
    (toFunctor.obj (m ⊙ᵣ c)).map h ≫ (balance m c n').hom =
      (balance m c n).hom ≫ (toFunctor.obj m).map (c ⊴ₗ h)
  /-- The pentagon identity. -/
  pentagon (m : M) (c c' : C) (n : N) :
    (balance m (c ⊗ c') n).hom ≫
        (toFunctor.obj m).map (MonoidalLeftAction.actionAssocIso c c' n).hom =
      (toFunctor.map (MonoidalRightAction.actionAssocIso m c c').hom).app n ≫
        (balance (m ⊙ᵣ c) c' n).hom ≫ (balance m c (c' ⊙ₗ n)).hom
  /-- The triangle identity. -/
  triangle (m : M) (n : N) :
    (balance m (𝟙_ C) n).hom ≫
        (toFunctor.obj m).map (MonoidalLeftAction.actionUnitIso n).hom =
      (toFunctor.map (MonoidalRightAction.actionUnitIso m).hom).app n

variable {k C M N}
  {L : Type u₄} [Category.{v₄} L] [Preadditive L] [Linear k L]

/-- A balanced transformation: a natural transformation commuting with the balancings.

-/
@[ext]
structure BalancedTransformation (F G : BalancedFunctor k C M N L) where
  /-- The underlying natural transformation. -/
  toNatTrans : F.toFunctor ⟶ G.toFunctor
  /-- Compatibility with the balancings. -/
  comm (m : M) (c : C) (n : N) :
    (F.balance m c n).hom ≫ (toNatTrans.app m).app (c ⊙ₗ n) =
      (toNatTrans.app (m ⊙ᵣ c)).app n ≫ (G.balance m c n).hom

namespace BalancedFunctor

instance : Category (BalancedFunctor k C M N L) where
  Hom := BalancedTransformation
  id F := { toNatTrans := 𝟙 _, comm := by simp }
  comp η θ :=
    { toNatTrans := η.toNatTrans ≫ θ.toNatTrans
      comm := fun m c n ↦ by simp [reassoc_of% η.comm, θ.comm] }

@[ext]
lemma hom_ext {F G : BalancedFunctor k C M N L} {η θ : F ⟶ G}
    (h : η.toNatTrans = θ.toNatTrans) : η = θ :=
  BalancedTransformation.ext h

variable {L' : Type u₅} [Category.{v₅} L'] [Preadditive L'] [Linear k L']

/-- The balanced functor obtained by following a balanced functor with a right exact linear
functor. -/
def postcompObj (B : BalancedFunctor k C M N L) (G : RightExactLinearFunctor k L L') :
    BalancedFunctor k C M N L' where
  toFunctor := B.toFunctor ⋙ (Functor.whiskeringRight N L L').obj G.obj
  rightExactLinear_left m := by
    obtain ⟨h₁, h₂, h₃⟩ := B.rightExactLinear_left m
    obtain ⟨g₁, g₂, g₃⟩ := G.property
    exact ⟨inferInstanceAs (B.toFunctor.obj m ⋙ G.obj).Additive,
      inferInstanceAs ((B.toFunctor.obj m ⋙ G.obj).Linear k),
      comp_preservesFiniteColimits (B.toFunctor.obj m) G.obj⟩
  rightExactLinear_right n := by
    obtain ⟨h₁, h₂, h₃⟩ := B.rightExactLinear_right n
    obtain ⟨g₁, g₂, g₃⟩ := G.property
    exact ⟨inferInstanceAs (B.toFunctor.flip.obj n ⋙ G.obj).Additive,
      inferInstanceAs ((B.toFunctor.flip.obj n ⋙ G.obj).Linear k),
      comp_preservesFiniteColimits (B.toFunctor.flip.obj n) G.obj⟩
  balance m c n := G.obj.mapIso (B.balance m c n)
  balance_naturality_left f c n := by
    simp [← Functor.map_comp, B.balance_naturality_left]
  balance_naturality_middle m _ _ g n := by
    simp [← Functor.map_comp, B.balance_naturality_middle]
  balance_naturality_right m c _ _ h := by
    simp [← Functor.map_comp, B.balance_naturality_right]
  pentagon m c c' n := by
    simp [← Functor.map_comp, B.pentagon]
  triangle m n := by
    simp [← Functor.map_comp, B.triangle]

/-- Composition with a balanced functor, from right exact linear functors out of its target to
balanced functors. -/
@[simps]
def postcomp (B : BalancedFunctor k C M N L) (L' : Type u₅) [Category.{v₅} L'] [Preadditive L']
    [Linear k L'] : RightExactLinearFunctor k L L' ⥤ BalancedFunctor k C M N L' where
  obj G := B.postcompObj G
  map η :=
    { toNatTrans :=
        Functor.whiskerLeft B.toFunctor ((Functor.whiskeringRight N L _).map η.hom)
      comm := fun m c n ↦ η.hom.naturality _ }
  map_id _ := by ext; simp [postcompObj]; rfl
  map_comp _ _ := by ext; simp [postcompObj]; rfl

end BalancedFunctor

/-- A linear abelian category `P` with a balanced functor `B` is a relative tensor product of `M`
and `N` over `C` when composition with `B` is an equivalence, for every linear abelian category
`L`, from right exact linear functors `P ⥤ L` to balanced functors into `L`.


-/
def BalancedFunctor.IsRelativeTensor {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    (B : BalancedFunctor k C M N P) : Prop :=
  ∀ (L : Type max u u₂ u₃ v v₂ v₃) [Category.{max v v₂ v₃} L] [Abelian L] [Linear k L],
    (B.postcomp L).IsEquivalence

end Canon
