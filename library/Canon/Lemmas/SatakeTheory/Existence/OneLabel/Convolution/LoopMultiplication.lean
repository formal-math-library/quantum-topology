import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.BundlePairs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.PulledProducts

/-!
# Products of values on chains of loops

Let a functor take values on single loops.  For the loops between three bundles one may multiply a
value on the first loop with one on the second; the product is a value on the composite of the two.
Such products may depend on three levels, and may be natural and associative only up to constants
and for levels with large gaps.

## Main definitions

* `SatakeTheory.OneLabel.LoopMultiplication`: such products.
-/

universe u v₁ u₁ v₂ u₂

open CategoryTheory DerivedGeometry LanglandsStatement MonoidalCategory
open DerivedGeometry.ClassicalPrestack (deRhamMap)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {𝒞 : Prestack k → Type u₂}
  [∀ X, Category.{v₂} (𝒞 X)] [∀ X, MonoidalCategory (𝒞 X)] [∀ X, Preadditive (𝒞 X)]
  {pull : ∀ {X Y : Prestack k}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : Prestack k} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull) {C : Type u₁}
  [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (U : C ⥤ 𝒞 (loopPrestack k H (Fin 2)).deRham)

/-- **Products of values on chains of loops.** -/
structure LoopMultiplication where
  /-- The product at three levels. -/
  mul (a b c : ℕ) (V W : C) : (pull (deRhamMap (bundlePair k H (0 : Fin 3) 1))).obj (U.obj V) ⊗
    (pull (deRhamMap (bundlePair k H (1 : Fin 3) 2))).obj (U.obj W) ⟶
      (pull (deRhamMap (bundlePair k H (0 : Fin 3) 2))).obj (U.obj (V ⊗ W))
  naturality (a b c : ℕ) {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    ((pull _).map (U.map f) ⊗ₘ (pull _).map (U.map g)) ≫ mul a b c V' W' =
      mul a b c V W ≫ (pull _).map (U.map (f ⊗ₘ g))
  /-- The constants of associativity. -/
  unit : ℕ → ℕ → ℕ → ℕ → kˣ
  assoc (V W Z : C) : ∃ n, ∀ a b c e, a + n ≤ b ∧ b + n ≤ c ∧ c + n ≤ e →
    κ.pullMul (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 2] 0 2 rfl rfl) (mul b c e V W) ▷ _ ≫
      κ.pullMul (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 2, 3] 0 2 rfl rfl) (mul a b e (V ⊗ W) Z) ≫
          (pull _).map (U.map ((unit a b c e : k) • (α_ V W Z).hom)) =
    (α_ _ _ _).hom ≫
      _ ◁ κ.pullMul (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(1 : Fin 4), 2, 3] 0 2 rfl rfl) (mul a b c W Z) ≫
      κ.pullMul (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 0 1 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 1 2 rfl rfl)
        (deRhamMap_restrict_bundlePair ![(0 : Fin 4), 1, 3] 0 2 rfl rfl) (mul a c e V (W ⊗ Z))
  /-- Products keep the maps of values apart. -/
  eq_zero (V W : C) : ∃ n, ∀ a b c, a + n ≤ b ∧ b + n ≤ c → ∀ {Z : C} (e : V ⊗ W ⟶ Z),
    mul a b c V W ≫ (pull _).map (U.map e) = 0 → e = 0

end SatakeTheory.OneLabel
