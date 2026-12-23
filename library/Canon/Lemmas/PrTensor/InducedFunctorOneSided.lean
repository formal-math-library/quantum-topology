/-
The functor induced on a composite of bimodule categories, with the outer actions forgotten:
it is the factorization of `(m, n) ↦ b' (F m, G n)` through the universal balanced functor.
-/
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.IsoSquare

/-!
# The induced functor as a factorization, without the outer actions

Let `b : M × N → P` and `b' : M' × N' → P'` be balanced functors over the middle category `B`
and let `F : M → M'` and `G : N → N'` be bimodule functors. The functor
`(m, n) ↦ b' (F m, G n)` is balanced (`PrTensorLemmas.restrictBalanced`). The isomorphisms
that exhibit a bimodule functor `H : P → P'` as induced by `F` and `G` compare the composite
of `b` and `H` with this balanced functor; the clauses on the lineators for the outer
actions of `A` and `C` play no part in that. When `b` is a relative Deligne–Kelly tensor
product, a cocontinuous linear functor with such a comparison is unique up to isomorphism.
So, with the outer actions forgotten, the induced functor is the functor through which
`(m, n) ↦ b' (F m, G n)` factors by the universal property of `b`, as for a right and a left
module category.

## Main results

* `PrTensorLemmas.isBalancedComparison_of_isInducedFunctorIso`: the isomorphisms of an
  induced functor are a comparison with `(m, n) ↦ b' (F m, G n)`.
* `PrTensorLemmas.nonempty_iso_of_isBalancedComparison`: two cocontinuous linear functors
  out of a relative Deligne–Kelly tensor product with comparisons to the same balanced
  functor are isomorphic.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

section factorization

variable {k : Type u} [Field k] {B : Type (u + 1)} [Category.{u} B] [MonoidalCategory B]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  {b : TensorCat.BalancedFunctor k B M N P}

/-- The factorization of a balanced functor through a relative Deligne–Kelly tensor product
is unique: for a right module category `M` and a left module category `N` over `B`, two
cocontinuous linear functors `H₀` and `H₁` out of `P`, each with a comparison of its
composite with the universal balanced functor `b` to the same balanced functor `R`, are
isomorphic. -/
theorem nonempty_iso_of_isBalancedComparison (hb : IsRelativeDeligneKellyProduct k b)
    [IsLocallyPresentable.{u} P'] {R : TensorCat.BalancedFunctor k B M N P'}
    {H₀ H₁ : P ⥤ P'} (h₀ : IsCocontinuousLinear k H₀) (h₁ : IsCocontinuousLinear k H₁)
    {e₀ : ∀ (m : M) (n : N), H₀.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n}
    {e₁ : ∀ (m : M) (n : N), H₁.obj ((b.functor.obj m).obj n) ≅ (R.functor.obj m).obj n}
    (he₀ : IsBalancedComparison b R H₀ e₀) (he₁ : IsBalancedComparison b R H₁ e₁) :
    Nonempty (H₀ ≅ H₁) :=
  hb.factorization_unique h₀ h₁
    (TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => e₀ m n ≪≫ (e₁ m n).symm)
          (fun g => comp_trans_symm_hom_eq _ _ _ _ _ _ _ (he₀.2.1 m g) (he₁.2.1 m g)))
        (fun f => NatTrans.ext (funext fun n =>
          comp_trans_symm_hom_eq _ _ _ _ _ _ _ (he₀.1 f n) (he₁.1 f n))))
      (fun m β n => comp_trans_symm_hom_eq _ _ _ _ _ _ _ (he₀.2.2 m β n) (he₁.2.2 m β n)))

end factorization

section restriction

variable {k : Type u} [Field k]
variable {A B C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [TensorCat.BimoduleCategory A B M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [TensorCat.BimoduleCategory B C N']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : TensorCat.BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]
  {F : TensorCat.BimoduleFunctor k A B M M'} {G : TensorCat.BimoduleFunctor k B C N N'}

/-- The isomorphisms `e m n : H (b (m, n)) ≅ b' (F m, G n)` that exhibit a bimodule functor
`H` as induced by `F` and `G` compare the composite of `b` and the underlying functor of `H`
with the restriction `(m, n) ↦ b' (F m, G n)` of `b'` along `F` and `G`: they are natural in
each variable and take the balancing of `b` to that of the restriction. The clauses on the
lineators for the outer actions are not used. -/
theorem isBalancedComparison_of_isInducedFunctorIso
    {H : TensorCat.BimoduleFunctor k A C P P'}
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (h : TensorCat.IsInducedFunctorIso b b' F G H e) :
    IsBalancedComparison b (restrictBalanced b' F G) H.toFunctor e := by
  obtain ⟨hnat, hbal, -, -⟩ := h
  refine ⟨fun {m m'} f n => ?_, fun m {n n'} g => ?_, fun m β n => ?_⟩
  · have w := hnat f (𝟙 n)
    have hid : (b.functor.map f).app n ≫ (b.functor.obj m').map (𝟙 n) =
        (b.functor.map f).app n := by simp
    change H.toFunctor.map ((b.functor.map f).app n) ≫ (e m' n).hom =
      (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n)
    rw [hid] at w
    rw [w, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  · have w := hnat (𝟙 m) g
    have hid : (b.functor.map (𝟙 m)).app n ≫ (b.functor.obj m).map g =
        (b.functor.obj m).map g := by simp
    change H.toFunctor.map ((b.functor.obj m).map g) ≫ (e m n').hom =
      (e m n).hom ≫ (b'.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g)
    rw [hid] at w
    rw [w, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.id_comp]
  · have w := congrArg
      (fun t => t ≫ (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n))
      (hbal m β n)
    have h' : (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.LeftLinear.δₗ_comp_μₗ, CategoryTheory.Functor.map_id]
    change H.toFunctor.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom =
      (e (m ⊙ᵣ β) n).hom ≫ (b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
        (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n)
    simp only [Category.assoc] at w
    rw [h', Category.comp_id] at w
    exact w

end restriction

end PrTensorLemmas
