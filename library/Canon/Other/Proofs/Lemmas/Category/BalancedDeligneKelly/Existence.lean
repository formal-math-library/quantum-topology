import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Universal
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.Existence

/-!
# Existence of balanced Deligne–Kelly products

For a locally presentable monoidal category whose tensor product is cocontinuous in each variable,
any two locally presentable linear module categories with cocontinuous actions have a balanced
Deligne–Kelly product.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Proposition 2.9 and Definition-Proposition 3.2.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe v u₁ u₂ u₃

/-- Locally presentable linear module categories with cocontinuous actions have a balanced
Deligne–Kelly product, and composition with it is an equivalence for every cocomplete linear
category in its universe. -/
theorem exists_isBalancedDeligneKellyProduct (k : Type v) [CommRing k]
    (A : Type u₁) [Category.{v} A] [MonoidalCategory A] [IsLocallyPresentable.{v} A]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorLeft a)]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (tensorRight a)]
    (M : Type u₂) [Category.{v} M] [Preadditive M] [Linear k M] [IsLocallyPresentable.{v} M]
    [MonoidalRightAction A M]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionRight M a)]
    [∀ m : M, PreservesColimitsOfSize.{v, v} (MonoidalRightAction.actionLeft A m)]
    (N : Type u₃) [Category.{v} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{v} N]
    [MonoidalLeftAction A N]
    [∀ a : A, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionLeft N a)]
    [∀ n : N, PreservesColimitsOfSize.{v, v} (MonoidalLeftAction.actionRight A n)] :
    ∃ (P : Type (v + 1)) (_ : Category.{v} P) (_ : Preadditive P) (_ : Linear k P)
      (_ : IsLocallyPresentable.{v} P) (T : BalancedFunctor k A M N P)
      (hT : T.IsBalancedDeligneKellyProduct),
      ∀ (L : Type (v + 1)) [Category.{v} L] [Preadditive L] [Linear k L]
        [HasColimitsOfSize.{v, v} L],
        (BalancedFunctor.cocontinuousPostcomp hT.isCocontinuousBilinear L).IsEquivalence := by
  obtain ⟨P₀, _, _, _, _, B, hB, hE⟩ := exists_isDeligneKellyProduct k M N
  obtain ⟨_, _, _, ℳ, _, i, _, _, _, -⟩ := exists_dense_generator M
  obtain ⟨_, _, _, 𝒜, _, j, _, _, _, -⟩ := exists_dense_generator A
  obtain ⟨_, _, _, 𝒩, _, l, _, _, _, -⟩ := exists_dense_generator N
  obtain ⟨_, _, _, ℬ, _, b, _, _, _, -⟩ := exists_dense_generator P₀
  let D : BalancingFamilies.{v} A M N P₀ :=
    { ℳ := ℳ, 𝒜 := 𝒜, 𝒩 := 𝒩, ℬ := ℬ, X := i.obj, Y := j.obj, Z := l.obj, J := b.obj }
  have : (inducedFunctor D.X).IsDense :=
    isDense_of_contains i (inducedFunctor D.X) fun x ↦ ⟨(x : ℳ), ⟨Iso.refl _⟩⟩
  have : (inducedFunctor D.Y).IsDense :=
    isDense_of_contains j (inducedFunctor D.Y) fun x ↦ ⟨(x : 𝒜), ⟨Iso.refl _⟩⟩
  have : (inducedFunctor D.Z).IsDense :=
    isDense_of_contains l (inducedFunctor D.Z) fun x ↦ ⟨(x : 𝒩), ⟨Iso.refl _⟩⟩
  have : (inducedFunctor (D.obj B)).IsDense :=
    isDense_of_contains b (inducedFunctor (D.obj B)) fun x ↦
      ⟨(Sum.inl x : D.ℬ ⊕ D.Triple ⊕ D.Triple ⊕ D.MIndex × D.NIndex), ⟨Iso.refl _⟩⟩
  obtain ⟨P, _, _, _, hP, T, hT, hL⟩ := D.exists_balancedProduct hB.isCocontinuousBilinear hE
  refine ⟨P, _, _, _, hP, T, ⟨hP, hT, fun L _ _ _ _ ↦ ?_⟩, hL⟩
  have := hasColimitsOfSize_of_isLocallyPresentable L
  exact hL L

end Canon
