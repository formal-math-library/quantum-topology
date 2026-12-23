/-
Existence of the bimodule transformation induced on relative Deligne tensor products of
bimodule categories by two bimodule transformations.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.TensorCat.TC.Composite

/-!
# Existence of induced transformations on relative Deligne tensor products

Let `c` and `c'` present `P` and `P'` as composites of finite bimodule categories, the
relative Deligne tensor products of `M`, `N` and of `M'`, `N'`, and let `H, H' : P ⟶ P'` be
bimodule functors that isomorphisms `e m n : H (m ⊠ n) ≅ F m ⊠ G n` and
`e' m n : H' (m ⊠ n) ≅ F' m ⊠ G' n` exhibit as induced by pairs of bimodule functors.
Every pair of bimodule transformations `α : F ⟶ F'` and `β : G ⟶ G'` then induces a bimodule
transformation `H ⟶ H'`, with the components `α m ⊠ β n` at the objects `m ⊠ n`.

## Main results

* `TensorCat.IsRelativeDeligneProduct.exists_natTrans`: natural transformations between
  right exact linear functors out of a relative Deligne tensor product can be prescribed at
  the objects `m ⊠ n`, naturally and compatibly with the balancing.
* `TensorCat.FinBimodCat.Composite.IsInducedIso.exists_hom`: the induced bimodule
  transformation exists.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Generic

variable {k : Type w} [Field k]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

/-- Between two right exact linear functors `H`, `H'` out of a relative Deligne tensor
product there is a natural transformation with prescribed components at the objects
`m ⊠ n`, as soon as these components are natural in `m` and `n` and compatible with the
balancing. -/
theorem IsRelativeDeligneProduct.exists_natTrans {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
    {b : BalancedFunctor k C M N P} (hb : IsRelativeDeligneProduct k b)
    (hL : ∃ a : Abelian L, a.toPreadditive = ‹Preadditive L›) {H H' : P ⥤ L}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((b.functor.obj m).obj n) ⟶ H'.obj ((b.functor.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ θ m' n' =
        θ m n ≫ H'.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g))
    (hbal : ∀ (m : M) (c : C) (n : N),
      H.map (b.balancing m c n).hom ≫ θ m (c ⊙ₗ n) =
        θ (m ⊙ᵣ c) n ≫ H'.map (b.balancing m c n).hom) :
    ∃ φ : H ⟶ H', ∀ (m : M) (n : N), φ.app ((b.functor.obj m).obj n) = θ m n := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hb.isEquivalence L
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((b.functor.obj m).map g) ≫ θ m n' = θ m n ≫ H'.map ((b.functor.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((b.functor.map f).app n) ≫ θ m' n = θ m n ≫ H'.map ((b.functor.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let t : (b.postcompFunctor L).obj X ⟶ (b.postcompFunctor L).obj X' :=
    { natTrans :=
        { app := fun m => { app := fun n => θ m n, naturality := fun {n n'} g => hθ₁ m g }
          naturality := fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n) }
      comm := fun m c n => hbal m c n }
  refine ⟨((b.postcompFunctor L).preimage t).hom, fun m n => ?_⟩
  have h1 : (b.postcompFunctor L).map ((b.postcompFunctor L).preimage t) = t :=
    (b.postcompFunctor L).map_preimage t
  exact congrArg (fun s : (b.postcompFunctor L).obj X ⟶ (b.postcompFunctor L).obj X' =>
    (s.natTrans.app m).app n) h1

end Generic

namespace FinBimodCat

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}
  {c : Composite M N P} {c' : Composite M' N' P'}
  {F F' : M ⟶ M'} {G G' : N ⟶ N'} {H H' : P ⟶ P'}
  {e : ∀ (m : M.carrier) (n : N.carrier),
    H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e' : ∀ (m : M.carrier) (n : N.carrier),
    H'.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
      (c'.functor.functor.obj (F'.toFunctor.obj m)).obj (G'.toFunctor.obj n)}

/-- Between bimodule functors `H` and `H'` that isomorphisms `e` and `e'` exhibit as induced
on composites by `(F, G)` and by `(F', G')`, there is a natural transformation of the
underlying functors whose components at the objects `m ⊠ n` are the morphisms
`α m ⊠ β n : F m ⊠ G n ⟶ F' m ⊠ G' n` of two bimodule transformations `α : F ⟶ F'` and
`β : G ⟶ G'`, carried across `e` and `e'`: these components are natural in `m` and `n`, and
they are compatible with the balancing because `α` commutes with the right lineators, `β`
with the left lineators, and `e`, `e'` with the balancings. -/
theorem Composite.IsInducedIso.exists_natTrans (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ₀ : H.toFunctor ⟶ H'.toFunctor, ∀ (m : M.carrier) (n : N.carrier),
      γ₀.app ((c.functor.functor.obj m).obj n) = (e m n).hom ≫
        ((c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv := by
  obtain ⟨hn, hb, -, -⟩ := he
  obtain ⟨hn', hb', -, -⟩ := he'
  refine c.isRelativeDeligneProduct.exists_natTrans P'.isFiniteAbelian.abelian
    H.isRightExactLinear H'.isRightExactLinear
    (fun m n => (e m n).hom ≫
      ((c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n)) ≫ (e' m n).inv) ?_ ?_
  · intro m m' n n' f g
    have h₁ := hn f g
    have h₂ : (e' m n).inv ≫ H'.toFunctor.map
          ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) =
        ((c'.functor.functor.map (F'.toFunctor.map f)).app (G'.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m')).map (G'.toFunctor.map g)) ≫
            (e' m' n').inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact hn' f g
    have h₃ := curry_map_square c'.functor.functor (α.1.naturality f) (β.1.naturality g)
    simp only [Category.assoc]
    rw [h₂, reassoc_of% h₁]
    congr 1
    simp only [← Category.assoc]
    congr 1
    simp only [Category.assoc]
    simp only [Category.assoc] at h₃
    exact h₃
  · intro m b n
    have h₁ := hb m b n
    have h₂ := hb' m b n
    have hα := α.2.2 m b
    have hβ := β.2.1 b n
    have hbal := c'.functor.balancing_naturality (α.1.app m) (𝟙 b) (β.1.app n)
    rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at hbal
    have s1 : (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app (b ⊙ₗ n)) ≫
        (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δₗ G'.toFunctor b n) =
        (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δₗ G.toFunctor b n) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (b ⊴ₗ β.1.app n) := by
      rw [← Functor.map_comp, ← Functor.map_comp, hβ]
    have s2 := (c'.functor.functor.map (α.1.app m)).naturality (δₗ G.toFunctor b n)
    have s5 : (c'.functor.functor.map (δᵣ F.toFunctor m b)).app (G.toFunctor.obj n) ≫
        (c'.functor.functor.map (α.1.app m ⊵ᵣ b)).app (G.toFunctor.obj n) =
        (c'.functor.functor.map (α.1.app (m ⊙ᵣ b))).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.map (δᵣ F'.toFunctor m b)).app (G.toFunctor.obj n) := by
      rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp, hα]
    have s6 := (c'.functor.functor.map (δᵣ F'.toFunctor m b)).naturality (β.1.app n)
    rw [← cancel_mono (e' m (b ⊙ₗ n)).hom,
      ← cancel_mono ((c'.functor.functor.obj (F'.toFunctor.obj m)).map (δₗ G'.toFunctor b n))]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [h₂, Iso.inv_hom_id_assoc, s1, ← reassoc_of% s2, reassoc_of% h₁, ← hbal,
      reassoc_of% s5, ← reassoc_of% s6]

/-- Composition of 3-morphisms along an object exists: between bimodule functors `H` and
`H'` that isomorphisms `e` and `e'` exhibit as induced on composites by `(F, G)` and by
`(F', G')`, there is a bimodule transformation `γ : H ⟶ H'` whose components at the objects
`m ⊠ n` are carried by `e` and `e'` to the morphisms `α m ⊠ β n`, for every two bimodule
transformations `α : F ⟶ F'` and `β : G ⟶ G'`. The natural transformation with these
components (`Composite.IsInducedIso.exists_natTrans`) commutes with the lineators of the
two outer actions because it does so at the objects `m ⊠ n`, where `α`, `β`, `e` and `e'`
commute with them. -/
theorem Composite.IsInducedIso.exists_hom (he : c.IsInducedIso c' F G H e)
    (he' : c.IsInducedIso c' F' G' H' e') (α : F ⟶ F') (β : G ⟶ G') :
    ∃ γ : H ⟶ H', ∀ (m : M.carrier) (n : N.carrier),
      γ.1.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom =
        (e m n).hom ≫ (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) := by
  obtain ⟨γ₀, hγ₀⟩ := he.exists_natTrans he' α β
  obtain ⟨-, -, hl, hr⟩ := he
  obtain ⟨-, -, hl', hr'⟩ := he'
  obtain ⟨hc₁, hc₂, -, -, -⟩ := c'.isBimoduleBalanced
  have hleft : ∀ (a : A.carrier) (p : P.carrier),
      δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p) = γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p := by
    intro a
    let ν₁ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ δₗ H.toFunctor a p' ≫ (a ⊴ₗ γ₀.app p') =
            (δₗ H.toFunctor a p ≫ (a ⊴ₗ γ₀.app p)) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, δₗ_naturality_right, Category.assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            γ₀.naturality] }
    let ν₂ : (MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalLeftAction.curriedAction A.carrier P'.carrier).obj a :=
      { app := fun p => γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p
        naturality := fun p p' f => by
          change H.toFunctor.map (a ⊴ₗ f) ≫ γ₀.app (a ⊙ₗ p') ≫ δₗ H'.toFunctor a p' =
            (γ₀.app (a ⊙ₗ p) ≫ δₗ H'.toFunctor a p) ≫ (a ⊴ₗ H'.toFunctor.map f)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have hν : ν₁ = ν₂ := by
      refine c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
        ((P.leftAction_bilinear.1 a).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.leftAction_bilinear.1 a)) (fun m n => ?_)
      change δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
          (a ⊴ₗ γ₀.app ((c.functor.functor.obj m).obj n)) =
        γ₀.app (a ⊙ₗ (c.functor.functor.obj m).obj n) ≫
          δₗ H'.toFunctor a ((c.functor.functor.obj m).obj n)
      have h₁ := hl a m n
      have h₂ := hl' a m n
      have hnat : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          γ₀.app (a ⊙ₗ (c.functor.functor.obj m).obj n) =
          γ₀.app ((c.functor.functor.obj (a ⊙ₗ m)).obj n) ≫
            H'.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) :=
        γ₀.naturality (δₗ (c.functor.functor.flip.obj n) a m)
      have hα := α.2.1 a m
      have i1 : (c'.functor.functor.map (a ⊴ₗ α.1.app m)).app (G.toFunctor.obj n) ≫
          δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F'.toFunctor.obj m) =
          δₗ (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫
            (a ⊴ₗ (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj n)) :=
        δₗ_naturality_right (c'.functor.functor.flip.obj (G.toFunctor.obj n)) a (α.1.app m)
      have i2 := hc₁ a (F'.toFunctor.obj m) (β.1.app n)
      have i3 : (c'.functor.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.map (a ⊴ₗ α.1.app m)).app (G.toFunctor.obj n) =
          (c'.functor.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (c'.functor.functor.map (δₗ F'.toFunctor a m)).app (G.toFunctor.obj n) := by
        rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
          hα]
      have i4 := (c'.functor.functor.map (δₗ F'.toFunctor a m)).naturality (β.1.app n)
      have L : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          (δₗ H.toFunctor a ((c.functor.functor.obj m).obj n) ≫
            (a ⊴ₗ γ₀.app ((c.functor.functor.obj m).obj n))) ≫ (a ⊴ₗ (e' m n).hom) =
          (e (a ⊙ₗ m) n).hom ≫
            (c'.functor.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj (a ⊙ₗ m))).map (β.1.app n) ≫
            (c'.functor.functor.map (δₗ F'.toFunctor a m)).app (G'.toFunctor.obj n) ≫
            δₗ (c'.functor.functor.flip.obj (G'.toFunctor.obj n)) a (F'.toFunctor.obj m) := by
        rw [hγ₀ m n]
        simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
        rw [← MonoidalLeftAction.actionHomRight_comp a (e' m n).inv (e' m n).hom,
          Iso.inv_hom_id, MonoidalLeftAction.actionHomRight_id, Category.comp_id,
          reassoc_of% h₁, ← reassoc_of% i1, ← i2, reassoc_of% i3, ← reassoc_of% i4]
      have R : H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m) ≫
          (γ₀.app (a ⊙ₗ (c.functor.functor.obj m).obj n) ≫
            δₗ H'.toFunctor a ((c.functor.functor.obj m).obj n)) ≫ (a ⊴ₗ (e' m n).hom) =
          (e (a ⊙ₗ m) n).hom ≫
            (c'.functor.functor.map (α.1.app (a ⊙ₗ m))).app (G.toFunctor.obj n) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj (a ⊙ₗ m))).map (β.1.app n) ≫
            (c'.functor.functor.map (δₗ F'.toFunctor a m)).app (G'.toFunctor.obj n) ≫
            δₗ (c'.functor.functor.flip.obj (G'.toFunctor.obj n)) a (F'.toFunctor.obj m) := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat, h₂, hγ₀ (a ⊙ₗ m) n]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← cancel_mono (a ⊴ₗ (e' m n).hom),
        ← cancel_epi (H.toFunctor.map (δₗ (c.functor.functor.flip.obj n) a m)), L, R]
    intro p
    exact congrArg (fun ν => ν.app p) hν
  have hright : ∀ (p : P.carrier) (x : C.carrier),
      δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x) = γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x := by
    intro p x
    revert p
    let ν₁ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ δᵣ H.toFunctor p' x ≫ (γ₀.app p' ⊵ᵣ x) =
            (δᵣ H.toFunctor p x ≫ (γ₀.app p ⊵ᵣ x)) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, δᵣ_naturality_left, Category.assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            γ₀.naturality] }
    let ν₂ : (MonoidalRightAction.curriedAction C.carrier P.carrier).obj x ⋙ H.toFunctor ⟶
        H'.toFunctor ⋙ (MonoidalRightAction.curriedAction C.carrier P'.carrier).obj x :=
      { app := fun p => γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x
        naturality := fun p p' f => by
          change H.toFunctor.map (f ⊵ᵣ x) ≫ γ₀.app (p' ⊙ᵣ x) ≫ δᵣ H'.toFunctor p' x =
            (γ₀.app (p ⊙ᵣ x) ≫ δᵣ H'.toFunctor p x) ≫ (H'.toFunctor.map f ⊵ᵣ x)
          rw [← Category.assoc, γ₀.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have hν : ν₁ = ν₂ := by
      refine c.isRelativeDeligneProduct.natTrans_ext P'.isFiniteAbelian.abelian
        ((P.rightAction_bilinear.1 x).comp H.isRightExactLinear)
        (H'.isRightExactLinear.comp (P'.rightAction_bilinear.1 x)) (fun m n => ?_)
      change δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫
          (γ₀.app ((c.functor.functor.obj m).obj n) ⊵ᵣ x) =
        γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) ≫
          δᵣ H'.toFunctor ((c.functor.functor.obj m).obj n) x
      have h₁ := hr m n x
      have h₂ := hr' m n x
      have hnat : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) =
          γ₀.app ((c.functor.functor.obj m).obj (n ⊙ᵣ x)) ≫
            H'.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) :=
        γ₀.naturality (δᵣ (c.functor.functor.obj m) n x)
      have hβ := β.2.2 n x
      have i1 := hc₂ (α.1.app m) (G.toFunctor.obj n) x
      have i2 : (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n ⊵ᵣ x) ≫
          δᵣ (c'.functor.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x =
          δᵣ (c'.functor.functor.obj (F'.toFunctor.obj m)) (G.toFunctor.obj n) x ≫
            ((c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n) ⊵ᵣ x) :=
        δᵣ_naturality_left (c'.functor.functor.obj (F'.toFunctor.obj m)) (β.1.app n) x
      have i3 := (c'.functor.functor.map (α.1.app m)).naturality (δᵣ G.toFunctor n x)
      have i4 : (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δᵣ G.toFunctor n x) ≫
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app n ⊵ᵣ x) =
          (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) := by
        rw [← Functor.map_comp, ← Functor.map_comp, hβ]
      have L : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          (δᵣ H.toFunctor ((c.functor.functor.obj m).obj n) x ≫
            (γ₀.app ((c.functor.functor.obj m).obj n) ⊵ᵣ x)) ≫ ((e' m n).hom ⊵ᵣ x) =
          (e m (n ⊙ᵣ x)).hom ≫
            (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj (n ⊙ᵣ x)) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) ≫
            δᵣ (c'.functor.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x := by
        rw [hγ₀ m n]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft (e' m n).inv (e' m n).hom x,
          Iso.inv_hom_id, MonoidalRightAction.id_actionHomLeft, Category.comp_id,
          reassoc_of% h₁, ← reassoc_of% i1, ← i2, reassoc_of% i3, reassoc_of% i4]
      have R : H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x) ≫
          (γ₀.app ((c.functor.functor.obj m).obj n ⊙ᵣ x) ≫
            δᵣ H'.toFunctor ((c.functor.functor.obj m).obj n) x) ≫ ((e' m n).hom ⊵ᵣ x) =
          (e m (n ⊙ᵣ x)).hom ≫
            (c'.functor.functor.map (α.1.app m)).app (G.toFunctor.obj (n ⊙ᵣ x)) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj m)).map (β.1.app (n ⊙ᵣ x)) ≫
            (c'.functor.functor.obj (F'.toFunctor.obj m)).map (δᵣ G'.toFunctor n x) ≫
            δᵣ (c'.functor.functor.obj (F'.toFunctor.obj m)) (G'.toFunctor.obj n) x := by
        simp only [Category.assoc]
        rw [reassoc_of% hnat, h₂, hγ₀ m (n ⊙ᵣ x)]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← cancel_mono ((e' m n).hom ⊵ᵣ x),
        ← cancel_epi (H.toFunctor.map (δᵣ (c.functor.functor.obj m) n x)), L, R]
    intro p
    exact congrArg (fun ν => ν.app p) hν
  refine ⟨⟨γ₀, ⟨hleft, hright⟩⟩, fun m n => ?_⟩
  change γ₀.app ((c.functor.functor.obj m).obj n) ≫ (e' m n).hom = _
  rw [hγ₀ m n]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end FinBimodCat

end TensorCat
