/-
A relative Deligne tensor product recognised on generators by a section.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedDataConj
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsExtension
import Canon.Lemmas.TensorCat.Dual.BalancedGeneratorsIso
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.Dual.SectionCriterion

/-!
# Relative Deligne tensor products from generators

Let `W` be a finite rigid linear monoidal category acting on finite linear abelian categories
`M` from the right and `N` from the left, and let `U : X ⥤ W`, `V : Y ⥤ M`, `V' : Y' ⥤ N` be
dense functors from categories without linear structure, with `U` monoidal and `V`, `V'`
commuting with actions of `X` through `U`. Let `Ξ` be a functor of two variables on
`Y × Y'` with a balancing over `X` and values in a linear abelian category `L`.

* `TensorCat.BalancedData.exists_isRelativeDeligneProduct`: suppose that the functor of `Ξ`
  extends to a right exact bilinear functor on `M × N`, that `Ξ (y₀, S -)` is isomorphic to
  the identity of `L` for an object `y₀` of `Y` and a functor `S : L ⥤ Y'` with `V' ∘ S`
  right exact linear, and that every functor of two variables `Γ` on `Y × Y'` with a
  balancing over `X` is isomorphic to `Ξ` followed by `Γ (y₀, S -)`. Then `M` and `N` have a
  relative Deligne tensor product over `W` with values in `L` whose restriction to the
  generators is `Ξ`.

The proof extends `Ξ` to a balanced functor `B` on `M × N`, takes a relative Deligne tensor
product `τ` of `M` and `N`, compares the restrictions of `τ` and of `B` followed by
`τ (V y₀, V' (S -))` on generators, and concludes by the section criterion.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v

variable {k : Type w} [Field k]
  {X : Type (v + 1)} [Category.{v} X] [MonoidalCategory X]
  {W : Type (v + 1)} [Category.{v} W] [MonoidalCategory W] [Preadditive W] [Linear k W]
  {Y : Type (v + 1)} [Category.{v} Y] [MonoidalRightAction X Y]
  {Y' : Type (v + 1)} [Category.{v} Y'] [MonoidalLeftAction X Y']
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
  {L : Type (v + 1)} [Category.{v} L] [Preadditive L] [Linear k L]
  {U : X ⥤ W} [U.Monoidal] {V : Y ⥤ M} {V' : Y' ⥤ N}

/-- A relative Deligne tensor product recognised on generators. Let `Ξ` be a functor of two
variables on the generators `Y × Y'` with a balancing over `X`, whose functor is the
restriction of a right exact bilinear functor `F` on `M × N`. Suppose that, for an object
`y₀` of `Y` and a functor `S : L ⥤ Y'` such that `V' ∘ S` is right exact linear, the functor
`Ξ (y₀, S -)` is isomorphic to the identity of `L`, and that every functor of two variables
`Γ` on `Y × Y'` with a balancing over `X` is isomorphic to `Ξ` followed by `Γ (y₀, S -)`.
Then there is a relative Deligne tensor product of `M` and `N` over `W`, with values in `L`,
whose restriction to the generators is isomorphic to `Ξ`. -/
theorem BalancedData.exists_isRelativeDeligneProduct [IsFiniteAbelian k W]
    [IsFiniteAbelian k M] [IsFiniteAbelian k N] (hW : Nonempty (RigidCategory W))
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›)
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction W M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction W N))
    (hU : IsRexDense k U) (hV : IsRexDense k V) (hV' : IsRexDense k V')
    (r : RightLinearOver U V) (l : LeftLinearOver U V') (Ξ : BalancedData X Y Y' L)
    (F : M ⥤ N ⥤ L) (hF : IsRightExactBilinear k F)
    (e₀ : V ⋙ F ⋙ (Functor.whiskeringLeft Y' N L).obj V' ≅ Ξ.functor) (y₀ : Y) (S : L ⥤ Y')
    (hS : IsRightExactLinear k (S ⋙ V')) (e₁ : S ⋙ Ξ.functor.obj y₀ ≅ 𝟭 L)
    (hΞ : ∀ (R : Type (v + 1)) [Category.{v} R] (Γ : BalancedData X Y Y' R),
      Nonempty (Γ.Iso (Ξ.postcomp (S ⋙ Γ.functor.obj y₀)))) :
    ∃ B : BalancedFunctor k W M N L,
      IsRelativeDeligneProduct k B ∧ Nonempty ((B.restrictData r l).Iso Ξ) := by
  -- the balanced functor with underlying functor `F` that restricts to `Ξ`
  obtain ⟨B, hB, ⟨eB⟩⟩ := BalancedData.exists_balancedFunctor_functor_eq hL hM hN hU hV hV' r l
    Ξ F hF (fun y y' => (e₀.app y).app y')
    (fun g y' => congrArg (fun t => t.app y') (e₀.hom.naturality g))
    (fun y _ _ g => (e₀.hom.app y).naturality g)
  subst hB
  -- a relative Deligne tensor product `τ`, and the functor `G = τ (V y₀, V' (S -))`
  obtain ⟨R, _, _, _, τ, -, hτ, -⟩ := TensorCat.exists_isRelativeDeligneProduct.{w, v, v + 1} hW hM hN
  have hG : IsRightExactLinear k ((S ⋙ V') ⋙ τ.functor.obj (V.obj y₀)) :=
    hS.comp (τ.isRightExactBilinear.1 _)
  -- `B` followed by `G` and `τ` agree on generators, hence are isomorphic
  obtain ⟨eτ⟩ := hΞ R (τ.restrictData r l)
  have eΓ : ((B.postcomp _ hG).restrictData r l).Iso (τ.restrictData r l) :=
    ((B.restrictDataPostcompIso r l _ hG).trans (eB.postcomp _)).trans eτ.symm
  obtain ⟨e₂, -⟩ := BalancedFunctor.exists_iso_of_restrictData hτ.abelian hM hU hV hV' r l _ _ eΓ
  -- the section criterion
  exact ⟨B, IsRelativeDeligneProduct.of_section hτ hL B (V.obj y₀) (S ⋙ V') hG
    (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft S (e₀.app y₀) ≪≫ e₁) e₂, ⟨eB⟩⟩

end TensorCat
