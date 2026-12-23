/-
The functor induced on a composite of bimodule categories by two bimodule functors exists,
and so does the functor induced on a composite of centered bimodule categories by two
centered bimodule functors.
-/
import Canon.Lemmas.PrTensor.BalancedUniversal
import Canon.Lemmas.PrTensor.InducedFunctorCentered
import Canon.Lemmas.TensorCat.InducedFunctorComp

/-!
# Existence of induced functors on composites of bimodule categories

Let `c` and `c'` present `Q` and `Q'` as composites of bimodule categories `M`, `N` and
`M'`, `N'`, with universal balanced functors `T` and `T'`, and let `F : M ⟶ M'` and
`G : N ⟶ N'` be bimodule functors. The functor `(m, n) ↦ T' (F m, G n)` is a cocontinuous
balanced functor of bimodule categories, so that it factors through `T` by a cocontinuous
bimodule functor `H : Q ⟶ Q'`
(`PrTensorLemmas.exists_bimoduleFunctor_isBalancedComparison`); the factorization is the
functor induced by `F` and `G`. For centered bimodule categories and centered bimodule
functors it is centered (`PrTensorLemmas.centering_comm_of_isInducedFunctor`).

## Main definitions and results

* `PrTensorLemmas.restrictBalanced`: the balanced functor `(m, n) ↦ b' (F m, G n)`, for a
  balanced functor `b'` and bimodule functors `F` and `G`.
* `PrTensorLemmas.restrictBalanced_isBimoduleBalanced`: it is a balanced functor of bimodule
  categories when `b'` is.
* `PrTensorLemmas.exists_bimodCatHom_isInducedFunctor`: every pair of bimodule functors
  induces a bimodule functor on composites.
* `PrTensorLemmas.exists_isInducedFunctor`: every pair of centered bimodule functors induces
  a centered bimodule functor on composites.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory PrTensor

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

section restriction

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [TensorCat.BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [TensorCat.BimoduleCategory B C N]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [TensorCat.BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [TensorCat.BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [TensorCat.BimoduleCategory A C P']
variable (b' : TensorCat.BalancedFunctor k B M' N' P')
  (F : TensorCat.BimoduleFunctor k A B M M') (G : TensorCat.BimoduleFunctor k B C N N')

/-- The restriction of a balanced functor `b'` on `M' × N'` along bimodule functors
`F : M ⥤ M'` and `G : N ⥤ N'`: the functor `(m, n) ↦ b' (F m, G n)` on `M × N`, balanced by
`b' (F (m ⊙ᵣ β), G n) ≅ b' (F m ⊙ᵣ β, G n) ≅ b' (F m, β ⊙ₗ G n) ≅ b' (F m, G (β ⊙ₗ n))`, the
right lineator of `F`, the balancing of `b'` and the left lineator of `G`. -/
noncomputable def restrictBalanced : TensorCat.BalancedFunctor k B M N P' where
  functor := F.toFunctor ⋙ b'.functor ⋙ (Functor.whiskeringLeft N N' P').obj G.toFunctor
  isRightExactBilinear :=
    ⟨fun m => G.isRightExactLinear.comp (b'.isRightExactBilinear.1 (F.toFunctor.obj m)),
      fun n => F.isRightExactLinear.comp (b'.isRightExactBilinear.2 (G.toFunctor.obj n))⟩
  balancing m β n := b'.restrictBalancing F.toFunctor G.toFunctor m β n
  balancing_naturality f g h :=
    b'.restrictBalancing_naturality F.toFunctor G.toFunctor f g h
  pentagon m β β' n := b'.restrictBalancing_pentagon F.toFunctor G.toFunctor m β β' n
  triangle m n := b'.restrictBalancing_triangle F.toFunctor G.toFunctor m n

variable [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]

/-- In the restriction of a balanced functor of bimodule categories along bimodule functors,
the functors `m ↦ b' (F m, G n)` commute with the left actions: the lineators are those of
`F` followed by those of `b'`. -/
instance restrictBalanced_leftLinear (n : N) :
    Functor.LeftLinear ((restrictBalanced b' F G).functor.flip.obj n) A :=
  TensorCat.leftLinearComp F.toFunctor (b'.functor.flip.obj (G.toFunctor.obj n))

/-- In the restriction of a balanced functor of bimodule categories along bimodule functors,
the functors `n ↦ b' (F m, G n)` commute with the right actions: the lineators are those of
`G` followed by those of `b'`. -/
instance restrictBalanced_rightLinear (m : M) :
    Functor.RightLinear ((restrictBalanced b' F G).functor.obj m) C :=
  TensorCat.rightLinearComp G.toFunctor (b'.functor.obj (F.toFunctor.obj m))

/-- The compatibility of the lineators of a bimodule functor with the middle associators,
for the inverse left lineators. -/
theorem BimoduleFunctor.μₗ_middleAssocIso_inv_δᵣ (β : B) (n : N) (c : C) :
    μₗ G.toFunctor β (n ⊙ᵣ c) ≫
        G.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso β n c).inv ≫
          δᵣ G.toFunctor (β ⊙ₗ n) c =
      (β ⊴ₗ δᵣ G.toFunctor n c) ≫
        (TensorCat.BimoduleCategory.middleAssocIso β (G.toFunctor.obj n) c).inv ≫
          (μₗ G.toFunctor β n ⊵ᵣ c) := by
  have h := G.middle β n c
  have h1 : (δₗ G.toFunctor β n ⊵ᵣ c) ≫ (μₗ G.toFunctor β n ⊵ᵣ c) = 𝟙 _ := by
    rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.δₗ_comp_μₗ,
      MonoidalRightAction.id_actionHomLeft]
  rw [← cancel_epi (δₗ G.toFunctor β (n ⊙ᵣ c)),
    ← cancel_epi (G.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso β n c).hom),
    reassoc_of% h, Iso.hom_inv_id_assoc, h1, Functor.LeftLinear.δₗ_comp_μₗ_assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- The restriction of a balanced functor of bimodule categories along bimodule functors is
a balanced functor of bimodule categories. -/
theorem restrictBalanced_isBimoduleBalanced (hb' : b'.IsBimoduleBalanced A C) :
    (restrictBalanced b' F G).IsBimoduleBalanced A C := by
  refine ⟨fun a m n n' g => ?_, fun {m m'} f n c => ?_, fun a m n c => ?_,
    fun a m β n => ?_, fun m β n c => ?_⟩
  · have h1 := (b'.functor.map (δₗ F.toFunctor a m)).naturality (G.toFunctor.map g)
    have h2 := hb'.1 a (F.toFunctor.obj m) (G.toFunctor.map g)
    change (b'.functor.obj (F.toFunctor.obj (a ⊙ₗ m))).map (G.toFunctor.map g) ≫
        (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n') ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n')) a (F.toFunctor.obj m) =
      ((b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)) ≫
        a ⊴ₗ (b'.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g)
    rw [reassoc_of% h1, h2, Category.assoc]
  · have h1 := (b'.functor.map (F.toFunctor.map f)).naturality (δᵣ G.toFunctor n c)
    have h2 := hb'.2.1 (F.toFunctor.map f) (G.toFunctor.obj n) c
    change (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj (n ⊙ᵣ c)) ≫
        (b'.functor.obj (F.toFunctor.obj m')).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m')) (G.toFunctor.obj n) c =
      ((b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c) ≫
        (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ⊵ᵣ c
    rw [← reassoc_of% h1, h2, Category.assoc]
  · have h1 := hb'.1 a (F.toFunctor.obj m) (δᵣ G.toFunctor n c)
    have h2 := hb'.2.2.1 a (F.toFunctor.obj m) (G.toFunctor.obj n) c
    have h3 := hb'.2.1 (δₗ F.toFunctor a m) (G.toFunctor.obj n) c
    have h4 := (b'.functor.map (δₗ F.toFunctor a m)).naturality (δᵣ G.toFunctor n c)
    change ((b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj (n ⊙ᵣ c)) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj (n ⊙ᵣ c))) a (F.toFunctor.obj m)) ≫
        a ⊴ₗ ((b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c) =
      ((b'.functor.obj (F.toFunctor.obj (a ⊙ₗ m))).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj (a ⊙ₗ m))) (G.toFunctor.obj n) c) ≫
        ((b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m)) ⊵ᵣ c ≫
          (TensorCat.BimoduleCategory.middleAssocIso a
            ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)) c).hom
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp,
      MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% h1, h2, ← reassoc_of% h4, reassoc_of% h3]
  · have g1 := (b'.functor.map (δₗ F.toFunctor a m)).naturality (μₗ G.toFunctor β n)
    have g2 := hb'.1 a (F.toFunctor.obj m) (μₗ G.toFunctor β n)
    have g3 := balancing_hom_naturality_left b' (δₗ F.toFunctor a m) β (G.toFunctor.obj n)
    have g4 := hb'.2.2.2.1 a (F.toFunctor.obj m) β (G.toFunctor.obj n)
    have g5 : (b'.functor.map (δᵣ F.toFunctor (a ⊙ₗ m) β)).app (G.toFunctor.obj n) ≫
        (b'.functor.map (δₗ F.toFunctor a m ⊵ᵣ β)).app (G.toFunctor.obj n) ≫
          (b'.functor.map (TensorCat.BimoduleCategory.middleAssocIso a (F.toFunctor.obj m)
            β).hom).app (G.toFunctor.obj n) =
        (b'.functor.map (F.toFunctor.map
            (TensorCat.BimoduleCategory.middleAssocIso a m β).hom)).app (G.toFunctor.obj n) ≫
          (b'.functor.map (δₗ F.toFunctor a (m ⊙ᵣ β))).app (G.toFunctor.obj n) ≫
            (b'.functor.map (a ⊴ₗ δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) := by
      simp only [← NatTrans.comp_app, ← Functor.map_comp]
      rw [F.middle a m β]
    have g6 := δₗ_naturality_right (b'.functor.flip.obj (G.toFunctor.obj n)) a
      (δᵣ F.toFunctor m β)
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at g6
    change ((b'.functor.map (δᵣ F.toFunctor (a ⊙ₗ m) β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj (a ⊙ₗ m)) β (G.toFunctor.obj n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj (a ⊙ₗ m))).map (μₗ G.toFunctor β n)) ≫
        (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj (β ⊙ₗ n)) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj (β ⊙ₗ n))) a (F.toFunctor.obj m) =
      (b'.functor.map (F.toFunctor.map
          (TensorCat.BimoduleCategory.middleAssocIso a m β).hom)).app (G.toFunctor.obj n) ≫
        ((b'.functor.map (δₗ F.toFunctor a (m ⊙ᵣ β))).app (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj (m ⊙ᵣ β))) ≫
          a ⊴ₗ ((b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
            (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
              (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n))
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% g1, g2, ← reassoc_of% g3, reassoc_of% g4, reassoc_of% g5,
      reassoc_of% g6]
  · have j1 : (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β (n ⊙ᵣ c)) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map
            (G.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso β n c).inv) ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor (β ⊙ₗ n) c) =
        (b'.functor.obj (F.toFunctor.obj m)).map (β ⊴ₗ δᵣ G.toFunctor n c) ≫
          (b'.functor.obj (F.toFunctor.obj m)).map
              (TensorCat.BimoduleCategory.middleAssocIso β (G.toFunctor.obj n) c).inv ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n ⊵ᵣ c) := by
      simp only [← Functor.map_comp]
      rw [BimoduleFunctor.μₗ_middleAssocIso_inv_δᵣ G β n c]
    have j2 := balancing_hom_naturality_right b' (F.toFunctor.obj m) β (δᵣ G.toFunctor n c)
    have j3 := δᵣ_naturality_left (b'.functor.obj (F.toFunctor.obj m)) (μₗ G.toFunctor β n) c
    have j4 := hb'.2.2.2.2 (F.toFunctor.obj m) β (G.toFunctor.obj n) c
    have j5 := (b'.functor.map (δᵣ F.toFunctor m β)).naturality (δᵣ G.toFunctor n c)
    have j6 := hb'.2.1 (δᵣ F.toFunctor m β) (G.toFunctor.obj n) c
    change ((b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj (n ⊙ᵣ c)) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj (n ⊙ᵣ c))).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β (n ⊙ᵣ c))) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map
            (G.toFunctor.map (TensorCat.BimoduleCategory.middleAssocIso β n c).inv) ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor (β ⊙ₗ n) c) ≫
            δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj (β ⊙ₗ n)) c =
      ((b'.functor.obj (F.toFunctor.obj (m ⊙ᵣ β))).map (δᵣ G.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj (m ⊙ᵣ β))) (G.toFunctor.obj n) c) ≫
        ((b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n)) ⊵ᵣ c
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% j1, ← reassoc_of% j2, j3, reassoc_of% j4, ← reassoc_of% j5,
      reassoc_of% j6]

variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [TensorCat.BimoduleCategory A C P]
  {b : TensorCat.BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]

variable {b' F G} in
/-- A bimodule functor `H` with a comparison `e m n : H (b (m, n)) ≅ b' (F m, G n)` with the
restriction of `b'` along `F` and `G` that takes the lineators of `b` and of `H` to those
of the restriction is induced by `F` and `G`. -/
theorem isInducedFunctorIso_of_isBalancedComparison
    {H : TensorCat.BimoduleFunctor k A C P P'}
    {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
    (he : IsBalancedComparison b (restrictBalanced b' F G) H.toFunctor e)
    (hl : ∀ (a : A) (m : M) (n : N),
      H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ (a ⊴ₗ (e m n).hom) =
        (e (a ⊙ₗ m) n).hom ≫ δₗ ((restrictBalanced b' F G).functor.flip.obj n) a m)
    (hr : ∀ (m : M) (n : N) (c : C),
      H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
          δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ((e m n).hom ⊵ᵣ c) =
        (e m (n ⊙ᵣ c)).hom ≫ δᵣ ((restrictBalanced b' F G).functor.obj m) n c) :
    TensorCat.IsInducedFunctorIso b b' F G H e := by
  refine ⟨fun {m m' n n'} f g => ?_, fun m β n => ?_, fun a m n => hl a m n,
    fun m n c => hr m n c⟩
  · have h1 : H.toFunctor.map ((b.functor.map f).app n) ≫ (e m' n).hom =
        (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) :=
      he.1 f n
    have h2 : H.toFunctor.map ((b.functor.obj m').map g) ≫ (e m' n').hom =
        (e m' n).hom ≫ (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g) :=
      he.2.1 m' g
    rw [Functor.map_comp, Category.assoc, h2, reassoc_of% h1]
  · have h : H.toFunctor.map (b.balancing m β n).hom ≫ (e m (β ⊙ₗ n)).hom =
        (e (m ⊙ᵣ β) n).hom ≫ (b'.functor.map (δᵣ F.toFunctor m β)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n) :=
      he.2.2 m β n
    have h' : (b'.functor.obj (F.toFunctor.obj m)).map (μₗ G.toFunctor β n) ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor β n) = 𝟙 _ := by
      rw [← Functor.map_comp, Functor.LeftLinear.μₗ_comp_δₗ, CategoryTheory.Functor.map_id]
    rw [reassoc_of% h, h', Category.comp_id]

end restriction

section bimodule

variable {k : Type u} [Field k] {A B C : TensCat k} {M M' : BimodCatB A B}
  {N N' : BimodCatB B C} {Q Q' : BimodCatB A C}

/-- Existence of the functor induced on composites of bimodule categories: for composites
`c` of `M`, `N` and `c'` of `M'`, `N'`, every pair of bimodule functors `F : M ⟶ M'` and
`G : N ⟶ N'` induces a bimodule functor `H : Q ⟶ Q'`, the factorization of
`(m, n) ↦ F m ⊠ G n` through the universal balanced functor of `c`. -/
theorem exists_bimodCatHom_isInducedFunctor (c : BimodCatB.Composite M N Q)
    (c' : BimodCatB.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q',
      TensorCat.IsInducedFunctor c.functor c'.functor F.toBimoduleFunctor G.toBimoduleFunctor
        H.toBimoduleFunctor := by
  have := Q'.isLocallyPresentable
  have hF : IsCocontinuousLinear k F.toBimoduleFunctor.toFunctor :=
    ⟨F.toBimoduleFunctor.isRightExactLinear.1, F.toBimoduleFunctor.isRightExactLinear.2.1,
      F.preservesColimits⟩
  have hG : IsCocontinuousLinear k G.toBimoduleFunctor.toFunctor :=
    ⟨G.toBimoduleFunctor.isRightExactLinear.1, G.toBimoduleFunctor.isRightExactLinear.2.1,
      G.preservesColimits⟩
  have hc' := c'.isRelativeDeligneKellyProduct.isCocontinuousBilinear
  obtain ⟨H, e, hH, he, hl, hr⟩ := exists_bimoduleFunctor_isBalancedComparison
    (R := restrictBalanced c'.functor F.toBimoduleFunctor G.toBimoduleFunctor)
    c.isRelativeDeligneKellyProduct c.bimoduleStructure.2
    (restrictBalanced_isBimoduleBalanced c'.functor F.toBimoduleFunctor G.toBimoduleFunctor
      c'.bimoduleStructure.2)
    ⟨fun m => hG.comp k (hc'.1 (F.toBimoduleFunctor.toFunctor.obj m)),
      fun n => hF.comp k (hc'.2 (G.toBimoduleFunctor.toFunctor.obj n))⟩
    Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 Q'.leftAction_bilinear.1
    Q'.rightAction_bilinear.1
  exact ⟨⟨H, hH.2.2⟩, e, isInducedFunctorIso_of_isBalancedComparison he hl hr⟩

end bimodule

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D E : CentralAlg A B}
  {M M' : CenteredBimod C D} {N N' : CenteredBimod D E} {Q Q' : CenteredBimod C E}

/-- Existence of the functor induced on composites of centered bimodule categories: every
pair of centered bimodule functors `F : M ⟶ M'` and `G : N ⟶ N'` induces a centered bimodule
functor `H : Q ⟶ Q'`. The bimodule functor induced by the underlying bimodule functors
commutes with the centered structures. -/
theorem exists_isInducedFunctor (c : CenteredBimod.Composite M N Q)
    (c' : CenteredBimod.Composite M' N' Q') (F : M ⟶ M') (G : N ⟶ N') :
    ∃ H : Q ⟶ Q',
      TensorCat.IsInducedFunctor c.toComposite.functor c'.toComposite.functor
        F.toHom.toBimoduleFunctor G.toHom.toBimoduleFunctor H.toHom.toBimoduleFunctor := by
  obtain ⟨H₀, h⟩ := exists_bimodCatHom_isInducedFunctor c.toComposite c'.toComposite F.toHom
    G.toHom
  exact ⟨⟨H₀, centering_comm_of_isInducedFunctor c c' F G H₀ h⟩, h⟩

end PrTensorLemmas
