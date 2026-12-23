/-
A section criterion for the relative Deligne tensor product.
-/
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.BalancedCategory
import Canon.TensorCat.RelativeDeligne

/-!
# A section criterion for relative Deligne tensor products

Let `τ : M × N → R` be a relative Deligne tensor product over `W` and let `F : M × N → L` be
a `W`-balanced functor into an abelian category. If there are an object `m₀` of `M` and a
functor `S : L ⥤ N` such that `l ↦ F (m₀, S l)` is isomorphic to the identity of `L`, and
such that `F` followed by `l ↦ τ (m₀, S l)` is isomorphic to `τ` as a balanced functor, then
`F` is a relative Deligne tensor product as well
(`TensorCat.IsRelativeDeligneProduct.of_section`): the functor `R ⥤ L` through which `F`
factors and `l ↦ τ (m₀, S l)` are mutually inverse equivalences.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {W : Type u} [Category.{v} W] [MonoidalCategory W]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction W M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction W N]
variable {R : Type u} [Category.{v} R] [Preadditive R] [Linear k R]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- The section criterion for relative Deligne tensor products. Let `τ : M × N → R` be a
relative Deligne tensor product over `W`, and let `F : M × N → L` be a `W`-balanced functor
into an abelian category. Suppose that, for an object `m₀` of `M` and a functor
`S : L ⥤ N`, the functor `l ↦ F (m₀, S l)` is isomorphic to the identity of `L`, and that
`F` followed by the functor `l ↦ τ (m₀, S l)`, which is right exact and linear, is
isomorphic to `τ` as a balanced functor. Then `F` is a relative Deligne tensor product. -/
theorem IsRelativeDeligneProduct.of_section {τ : BalancedFunctor k W M N R}
    (hτ : IsRelativeDeligneProduct k τ)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) (F : BalancedFunctor k W M N L)
    (m₀ : M) (S : L ⥤ N) (hS : IsRightExactLinear k (S ⋙ τ.functor.obj m₀))
    (e₁ : S ⋙ F.functor.obj m₀ ≅ 𝟭 L)
    (e₂ : F.postcomp (S ⋙ τ.functor.obj m₀) hS ≅ τ) : IsRelativeDeligneProduct k F := by
  obtain ⟨a, ha⟩ := hL
  subst ha
  obtain ⟨aR, haR⟩ := hτ.abelian
  subst haR
  have := hτ.isEquivalence L
  have := hτ.isEquivalence R
  -- the factorization of `F` through `τ`
  let Fbar := (τ.postcompFunctor L).objPreimage F
  let φ : τ.postcomp Fbar.obj Fbar.property ≅ F := (τ.postcompFunctor L).objObjPreimageIso F
  let G : L ⥤ R := S ⋙ τ.functor.obj m₀
  -- `G ∘ Fbar ≅ 𝟭` by the uniqueness of factorizations through `τ`
  let X : (rightExactLinear k R R).FullSubcategory := ⟨Fbar.obj ⋙ G, Fbar.property.comp hS⟩
  let Y : (rightExactLinear k R R).FullSubcategory := ⟨𝟭 R, isRightExactLinear_id⟩
  let ψ : (τ.postcompFunctor R).obj X ≅ (τ.postcompFunctor R).obj Y :=
    BalancedFunctor.isoMk (Iso.refl _) (fun m c n => by
      change G.map (Fbar.obj.map (τ.balancing m c n).hom) ≫ 𝟙 _ =
        𝟙 _ ≫ G.map (Fbar.obj.map (τ.balancing m c n).hom)
      rw [Category.comp_id, Category.id_comp]) ≪≫
    BalancedFunctor.postcompIso φ G hS ≪≫ e₂ ≪≫
    BalancedFunctor.isoMk (Iso.refl _) (fun m c n => by
      change (τ.balancing m c n).hom ≫ 𝟙 _ = 𝟙 _ ≫ (τ.balancing m c n).hom
      rw [Category.comp_id, Category.id_comp])
  let η : Fbar.obj ⋙ G ≅ 𝟭 R :=
    (rightExactLinear k R R).ι.mapIso ((τ.postcompFunctor R).preimageIso ψ)
  -- `Fbar ∘ G ≅ 𝟭` by the section
  let ε : G ⋙ Fbar.obj ≅ 𝟭 L :=
    Functor.associator S (τ.functor.obj m₀) Fbar.obj ≪≫
      Functor.isoWhiskerLeft S ((BalancedFunctor.functorIso φ).app m₀) ≪≫ e₁
  have hFbar : Fbar.obj.IsEquivalence :=
    (CategoryTheory.Equivalence.mk Fbar.obj G η.symm ε).isEquivalence_functor
  exact (hτ.postcomp_of_isEquivalence Fbar.obj Fbar.property).of_iso φ

end TensorCat
