/-
Existence of the bimodule transformation induced on relative Deligne–Kelly tensor products of
bimodule categories by two bimodule transformations.
-/
import Canon.Lemmas.PrTensor.InducedFunctorUnique
import Canon.Lemmas.TensorCat.CurriedMonoidal

/-!
# Existence of induced transformations on relative Deligne–Kelly tensor products

Let `b : M × N → P` be a relative Deligne–Kelly tensor product and `b' : M' × N' → P'` a
balanced functor of bimodule categories, in the presentable setting, and let `H, H' : P → P'`
be cocontinuous bimodule functors that isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` and
`e' m n : H' (m ⊠ n) ≅ F' m ⊠ G' n` exhibit as induced by pairs of bimodule functors. Every
pair of bimodule transformations `α : F ⟶ F'` and `β : G ⟶ G'` then induces a bimodule
transformation `H ⟶ H'`, with the components `α m ⊠ β n` at the objects `m ⊠ n`.

* `PrTensor.IsRelativeDeligneKellyProduct.exists_natTrans`: natural transformations between
  cocontinuous linear functors out of a relative Deligne–Kelly tensor product can be
  prescribed at the objects `m ⊠ n`, naturally and compatibly with the balancing.
* `PrTensorLemmas.exists_natTrans_of_isInducedFunctorIso_of_hom`: the natural
  transformation with components `α m ⊠ β n`.
* `PrTensorLemmas.exists_hom_of_isInducedFunctorIso`: the induced bimodule transformation
  exists.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

/-- Between two cocontinuous linear functors `G`, `G'` out of a relative Deligne–Kelly tensor
product there is a natural transformation with prescribed components at the objects
`m ⊠ n`, as soon as these components are natural in `m` and `n` and compatible with the
balancing. -/
theorem IsRelativeDeligneKellyProduct.exists_natTrans {k : Type u} [Field k]
    {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
    {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    {B : TensorCat.BalancedFunctor k C M N Q} (h : IsRelativeDeligneKellyProduct k B)
    {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] {G G' : Q ⥤ L} (hG : IsCocontinuousLinear k G)
    (hG' : IsCocontinuousLinear k G')
    (θ : ∀ (m : M) (n : N), G.obj ((B.functor.obj m).obj n) ⟶ G'.obj ((B.functor.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      G.map ((B.functor.map f).app n ≫ (B.functor.obj m').map g) ≫ θ m' n' =
        θ m n ≫ G'.map ((B.functor.map f).app n ≫ (B.functor.obj m').map g))
    (hbal : ∀ (m : M) (c : C) (n : N),
      G.map (B.balancing m c n).hom ≫ θ m (c ⊙ₗ n) =
        θ (m ⊙ᵣ c) n ≫ G'.map (B.balancing m c n).hom) :
    ∃ φ : G ⟶ G', ∀ (m : M) (n : N), φ.app ((B.functor.obj m).obj n) = θ m n := by
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      G.map ((B.functor.obj m).map g) ≫ θ m n' = θ m n ≫ G'.map ((B.functor.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      G.map ((B.functor.map f).app n) ≫ θ m' n = θ m n ≫ G'.map ((B.functor.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let t : B.postcomp G hG.isRightExactLinear ⟶ B.postcomp G' hG'.isRightExactLinear :=
    { natTrans :=
        { app := fun m => { app := fun n => θ m n, naturality := fun {n n'} g => hθ₁ m g }
          naturality := fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n) }
      comm := fun m c n => hbal m c n }
  obtain ⟨φ, hφ, -⟩ := h.existsUnique_natTrans hG hG' t
  exact ⟨φ, hφ⟩

end PrTensor

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe u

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
  {F F' : TensorCat.BimoduleFunctor k A B M M'} {G G' : TensorCat.BimoduleFunctor k B C N N'}
  {H H' : TensorCat.BimoduleFunctor k A C P P'}
  {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
    (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M) (n : N), H'.toFunctor.obj ((b.functor.obj m).obj n) ≅
    (b'.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}

/-- Between bimodule functors `H` and `H'` that isomorphisms `e` and `e'` exhibit as induced
by `(F, G)` and by `(F', G')`, out of a relative Deligne–Kelly tensor product `b`, there is
a natural transformation of the underlying functors whose components at the objects
`b (m, n)` are the morphisms `α m ⊠ β n` of two bimodule transformations `α : F ⟶ F'` and
`β : G ⟶ G'`, carried across `e` and `e'`: these components are natural in `m` and `n`, and
they are compatible with the balancing because `α` commutes with the right lineators, `β`
with the left lineators, and `e`, `e'` with the balancings. -/
theorem exists_natTrans_of_isInducedFunctorIso_of_hom
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (he : TensorCat.IsInducedFunctorIso b b' F G H e)
    (he' : TensorCat.IsInducedFunctorIso b b' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ₀ : H.toFunctor ⟶ H'.toFunctor, ∀ (m : M) (n : N),
      γ₀.app ((b.functor.obj m).obj n) = (e m n).hom ≫
        ((b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv := by
  obtain ⟨hn, hbl, -, -⟩ := he
  obtain ⟨hn', hbl', -, -⟩ := he'
  refine hb.exists_natTrans hH hH'
    (fun m n => (e m n).hom ≫
      ((b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv) ?_ ?_
  · intro m m' n n' f g
    have h₁ := hn f g
    have h₂ : (e' m n).inv ≫ H'.toFunctor.map
          ((b.functor.map f).app n ≫ (b.functor.obj m').map g) =
        ((b'.functor.map (F'.toFunctor.map f)).app (G'.toFunctor.obj n) ≫
          (b'.functor.obj (F'.toFunctor.obj m')).map (G'.toFunctor.map g)) ≫
            (e' m' n').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hn' f g
    have h₃ := TensorCat.curry_map_square b'.functor (α.1.naturality f) (β.1.naturality g)
    simp only [Category.assoc]
    rw [h₂, reassoc_of% h₁]
    congr 1
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    simp only [Category.assoc] at h₃
    exact h₃
  · intro m β' n
    have h₁ := hbl m β' n
    have h₂ := hbl' m β' n
    have hα := α.2.2 m β'
    have hβ := β.2.1 β' n
    have hbal := b'.balancing_naturality (α.1.app m) (𝟙 β') (β.1.app n)
    rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at hbal
    have s1 : (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app (β' ⊙ₗ n)) ≫
        (b'.functor.obj (F'.toFunctor.obj m)).map (δₗ G'.toFunctor β' n) =
        (b'.functor.obj (F'.toFunctor.obj m)).map (δₗ G.toFunctor β' n) ≫
          (b'.functor.obj (F'.toFunctor.obj m)).map (β' ⊴ₗ β.1.app n) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hβ]
    have s2 := (b'.functor.map (α.1.app m)).naturality (δₗ G.toFunctor β' n)
    have s5 : (b'.functor.map (δᵣ F.toFunctor m β')).app (G.toFunctor.obj n) ≫
        (b'.functor.map (α.1.app m ⊵ᵣ β')).app (G.toFunctor.obj n) =
        (b'.functor.map (α.1.app (m ⊙ᵣ β'))).app (G.toFunctor.obj n) ≫
          (b'.functor.map (δᵣ F'.toFunctor m β')).app (G.toFunctor.obj n) := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, hα]
    have s6 := (b'.functor.map (δᵣ F'.toFunctor m β')).naturality (β.1.app n)
    rw [← cancel_mono (e' m (β' ⊙ₗ n)).hom,
      ← cancel_mono ((b'.functor.obj (F'.toFunctor.obj m)).map (δₗ G'.toFunctor β' n))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h₂, Iso.inv_hom_id_assoc, s1, ← reassoc_of% s2, reassoc_of% h₁, ← hbal,
      reassoc_of% s5, ← reassoc_of% s6]

/-- Composition of 3-morphisms along an object exists: between cocontinuous bimodule functors
`H` and `H'` that isomorphisms `e` and `e'` exhibit as induced by `(F, G)` and by
`(F', G')`, out of a relative Deligne–Kelly tensor product `b`, there is a bimodule
transformation `γ : H ⟶ H'` whose components at the objects `b (m, n)` are carried by `e`
and `e'` to the morphisms `α m ⊠ β n`, for every two bimodule transformations `α : F ⟶ F'`
and `β : G ⟶ G'`. The natural transformation with these components commutes with the
lineators of the two outer actions because it does so at the objects `b (m, n)`, where `α`,
`β`, `e` and `e'` commute with them. -/
theorem exists_hom_of_isInducedFunctorIso
    (hb : IsRelativeDeligneKellyProduct k b) [IsLocallyPresentable.{u} P']
    (hH : IsCocontinuousLinear k H.toFunctor) (hH' : IsCocontinuousLinear k H'.toFunctor)
    (hPl : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
    (hPr : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P).obj c))
    (hP'l : ∀ a : A, IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
    (hP'r : ∀ c : C, IsCocontinuousLinear k ((MonoidalRightAction.curriedAction C P').obj c))
    (hb' : b'.IsBimoduleBalanced A C)
    (he : TensorCat.IsInducedFunctorIso b b' F G H e)
    (he' : TensorCat.IsInducedFunctorIso b b' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', ∀ (m : M) (n : N),
      γ.1.app ((b.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫ (b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) := by
  obtain ⟨γ₀, hγ₀⟩ := exists_natTrans_of_isInducedFunctorIso_of_hom hb hH hH' he he' α β
  obtain ⟨-, -, hl, hr⟩ := he
  obtain ⟨-, -, hl', hr'⟩ := he'
  obtain ⟨hc₁, hc₂, -, -, -⟩ := hb'
  have hleft : ∀ (a : A) (p : P),
      δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p) = γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
    intro a
    let ν₁ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ γ₀.app p') =
            (δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, δₗ_naturality_right, Category.assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            γ₀.naturality] }
    let ν₂ : (MonoidalLeftAction.curriedAction A P).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A P').obj a :=
      { app := fun p => γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ γ₀.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have hν : ν₁ = ν₂ := by
      refine hb.natTrans_ext ((hPl a).comp k hH) (hH'.comp k (hP'l a)) ν₁ ν₂ (fun m n => ?_)
      change δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
          (a ⊴ₗ γ₀.app ((b.functor.obj m).obj n)) =
        γ₀.app (a ⊙ₗ (b.functor.obj m).obj n) ≫ δₗ H'.toFunctor a ((b.functor.obj m).obj n)
      have h₁ := hl a m n
      have h₂ := hl' a m n
      have hnat : H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          γ₀.app (a ⊙ₗ (b.functor.obj m).obj n) =
          γ₀.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫
            H'.toFunctor.map (δₗ (b.functor.flip.obj n) a m) :=
        γ₀.naturality (δₗ (b.functor.flip.obj n) a m)
      have hα := α.2.1 a m
      have i1 : (b'.functor.map (a ⊴ₗ α.1.app m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F'.toFunctor.obj m) =
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
            (a ⊴ₗ (b'.functor.map (α.1.app m)).app (G.toFunctor.obj n)) :=
        δₗ_naturality_right (b'.functor.flip.obj (G.toFunctor.obj n)) a (α.1.app m)
      have i2 := hc₁ a (F'.toFunctor.obj m) (β.1.app n)
      have i3 : (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          (b'.functor.map (a ⊴ₗ α.1.app m)).app (G.toFunctor.obj n) =
          (b'.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (b'.functor.map (δₗ F'.toFunctor a m)).app (G.toFunctor.obj n) := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
          hα]
      have i4 := (b'.functor.map (δₗ F'.toFunctor a m)).naturality (β.1.app n)
      have L : H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          (δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫
            (a ⊴ₗ γ₀.app ((b.functor.obj m).obj n))) ≫ (a ⊴ₗ (e' m n).hom) =
          (e (a ⊙ₗ m) n).hom ≫
            (b'.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (b'.functor.obj (F'.toFunctor.obj (a ⊙ₗ m))).map (β.1.app n) ≫
            (b'.functor.map (δₗ F'.toFunctor a m)).app (G'.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G'.toFunctor.obj n)) a (F'.toFunctor.obj m) := by
        rw [hγ₀ m n]
        simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
        rw [← MonoidalLeftAction.actionHomRight_comp a (e' m n).inv (e' m n).hom,
          Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id,
          reassoc_of% h₁, ← reassoc_of% i1, ← i2, reassoc_of% i3, ← reassoc_of% i4]
      have R : H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          (γ₀.app (a ⊙ₗ (b.functor.obj m).obj n) ≫
            δₗ H'.toFunctor a ((b.functor.obj m).obj n)) ≫ (a ⊴ₗ (e' m n).hom) =
          (e (a ⊙ₗ m) n).hom ≫
            (b'.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (b'.functor.obj (F'.toFunctor.obj (a ⊙ₗ m))).map (β.1.app n) ≫
            (b'.functor.map (δₗ F'.toFunctor a m)).app (G'.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G'.toFunctor.obj n)) a (F'.toFunctor.obj m) := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat, h₂, hγ₀ (a ⊙ₗ m) n]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← cancel_mono (a ⊴ₗ (e' m n).hom),
        ← cancel_epi (H.toFunctor.map (δₗ (b.functor.flip.obj n) a m)), L, R]
    intro p
    exact congrArg (fun ν => ν.app p) hν
  have hright : ∀ (p : P) (x : C),
      δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x) = γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x := by
    intro p x
    revert p
    let ν₁ : (MonoidalRightAction.curriedAction C P).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj x :=
      { app := fun p => δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ δᵣ H.toFunctor p' x ≫ (γ₀.app p' ⊵ᵣ x) =
            (δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, δᵣ_naturality_left, Category.assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            γ₀.naturality] }
    let ν₂ : (MonoidalRightAction.curriedAction C P).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C P').obj x :=
      { app := fun p => γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ γ₀.app (p' ⊙ᵣ x) ≫ δᵣ H'.toFunctor p' x =
            (γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have hν : ν₁ = ν₂ := by
      refine hb.natTrans_ext ((hPr x).comp k hH) (hH'.comp k (hP'r x)) ν₁ ν₂ (fun m n => ?_)
      change δᵣ H.toFunctor ((b.functor.obj m).obj n) x ≫
          (γ₀.app ((b.functor.obj m).obj n) ⊵ᵣ x) =
        γ₀.app ((b.functor.obj m).obj n ⊙ᵣ x) ≫ δᵣ H'.toFunctor ((b.functor.obj m).obj n) x
      have h₁ := hr m n x
      have h₂ := hr' m n x
      have hnat : H.toFunctor.map (δᵣ (b.functor.obj m) n x) ≫
          γ₀.app ((b.functor.obj m).obj n ⊙ᵣ x) =
          γ₀.app ((b.functor.obj m).obj (n ⊙ᵣ x)) ≫
            H'.toFunctor.map (δᵣ (b.functor.obj m) n x) :=
        γ₀.naturality (δᵣ (b.functor.obj m) n x)
      have hβ := β.2.2 n x
      have i1 := hc₂ (α.1.app m) (G.toFunctor.obj n) x
      have i2 : (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n ⊵ᵣ x) ≫
          δᵣ (b'.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x =
          δᵣ (b'.functor.obj (F'.toFunctor.obj m)) (G.toFunctor.obj n) x ≫
            ((b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) ⊵ᵣ x) :=
        δᵣ_naturality_left (b'.functor.obj (F'.toFunctor.obj m)) (β.1.app n) x
      have i3 := (b'.functor.map (α.1.app m)).naturality (δᵣ G.toFunctor n x)
      have i4 : (b'.functor.obj (F'.toFunctor.obj m)).map (δᵣ G.toFunctor n x) ≫
          (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app n ⊵ᵣ x) =
          (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (b'.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hβ]
      have L : H.toFunctor.map (δᵣ (b.functor.obj m) n x) ≫
          (δᵣ H.toFunctor ((b.functor.obj m).obj n) x ≫
            (γ₀.app ((b.functor.obj m).obj n) ⊵ᵣ x)) ≫ ((e' m n).hom ⊵ᵣ x) =
          (e m (n ⊙ᵣ x)).hom ≫
            (b'.functor.map (α.1.app m)).app (G.toFunctor.obj (n ⊙ᵣ x)) ≫
            (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (b'.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) ≫
            δᵣ (b'.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x := by
        rw [hγ₀ m n]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft (e' m n).inv (e' m n).hom x,
          Iso.inv_hom_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id,
          reassoc_of% h₁, ← reassoc_of% i1, ← i2, reassoc_of% i3, reassoc_of% i4]
      have R : H.toFunctor.map (δᵣ (b.functor.obj m) n x) ≫
          (γ₀.app ((b.functor.obj m).obj n ⊙ᵣ x) ≫
            δᵣ H'.toFunctor ((b.functor.obj m).obj n) x) ≫ ((e' m n).hom ⊵ᵣ x) =
          (e m (n ⊙ᵣ x)).hom ≫
            (b'.functor.map (α.1.app m)).app (G.toFunctor.obj (n ⊙ᵣ x)) ≫
            (b'.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (b'.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) ≫
            δᵣ (b'.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat, h₂, hγ₀ m (n ⊙ᵣ x)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ x),
        ← cancel_epi (H.toFunctor.map (δᵣ (b.functor.obj m) n x)), L, R]
    intro p
    exact congrArg (fun ν => ν.app p) hν
  refine ⟨⟨γ₀, ⟨hleft, hright⟩⟩, fun m n => ?_⟩
  change γ₀.app ((b.functor.obj m).obj n) ≫ (e' m n).hom = _
  rw [hγ₀ m n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end PrTensorLemmas
