/-
Bimodule transformations between bimodule functors out of a threefold iterated relative Deligne
tensor product, from their components at the objects `((m ⊠ n) ⊠ x) ⊠ l`.
-/
import Canon.Lemmas.TensorCat.Dual.TripleTransformation

/-!
# Bimodule transformations out of a composite of four bimodule categories

Let `bP : M × N → P`, `bX : P × K → X` and `bW : X × L → W` be relative Deligne tensor products of
bimodule categories, so that `W` is `((M ⊠ N) ⊠ K) ⊠ L`.

## Main results

* `TensorCat.IsRelativeDeligneProduct.natTrans_ext_triple`,
  `TensorCat.IsRelativeDeligneProduct.natTrans_ext_quad`: natural transformations between right
  exact linear functors out of `X`, respectively `W`, are determined at the pure objects.
* `TensorCat.IsRelativeDeligneProduct.exists_natTrans_of_triple`: they can be prescribed there.
* `TensorCat.IsRelativeDeligneProduct.exists_bimoduleHom_of_quad`: a family of morphisms
  `F (((m ⊠ n) ⊠ x) ⊠ l) ⟶ G (((m ⊠ n) ⊠ x) ⊠ l)` that is natural in the four variables and
  compatible with the three balancings and with the lineators of the outer actions is the family
  of components of a morphism of bimodule functors `F ⟶ G`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]

variable {A B C D E : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]
  [MonoidalLeftAction D L] [MonoidalRightAction E L]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X]
variable {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W]
  [MonoidalLeftAction A W] [MonoidalRightAction E W] [BimoduleCategory A E W]
variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear k Z]

variable {bP : BalancedFunctor k B M N P} {bX : BalancedFunctor k C P K X}
  {bW : BalancedFunctor k D X L W}

section Triple

variable (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
  (hZ : ∃ ab : Abelian Z, ab.toPreadditive = ‹Preadditive Z›)
  {F G : X ⥤ Z} (hF : IsRightExactLinear k F) (hG : IsRightExactLinear k G)

include hP hX hZ hF hG

omit [MonoidalRightAction C N] in
/-- Natural transformations out of `(M ⊠ N) ⊠ K` are determined at the objects
`(m ⊠ n) ⊠ x`. -/
theorem IsRelativeDeligneProduct.natTrans_ext_triple {γ γ' : F ⟶ G}
    (h : ∀ (m : M) (n : N) (x : K),
      γ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) =
        γ'.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) : γ = γ' := by
  refine hX.natTrans_ext hZ hF hG fun p x => ?_
  have key : Functor.whiskerLeft (bX.functor.flip.obj x) γ =
      Functor.whiskerLeft (bX.functor.flip.obj x) γ' :=
    hP.natTrans_ext hZ ((bX.isRightExactBilinear.2 x).comp hF)
      ((bX.isRightExactBilinear.2 x).comp hG) fun m n => h m n x
  exact congrArg (fun t => t.app p) key

variable [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]

/-- Natural transformations out of `(M ⊠ N) ⊠ K` can be prescribed at the objects
`(m ⊠ n) ⊠ x`, naturally and compatibly with the two balancings. -/
theorem IsRelativeDeligneProduct.exists_natTrans_of_triple
    (hact : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (t : ∀ (m : M) (n : N) (x : K),
      F.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ⟶
        G.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))
    (hnat : ∀ {m m' : M} {n n' : N} {x x' : K} (f : m ⟶ m') (g : n ⟶ n') (u : x ⟶ x'),
      F.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u) ≫ t m' n' x' =
        t m n x ≫ G.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map u))
    (hB : ∀ (m : M) (β : B) (n : N) (x : K),
      F.map ((bX.functor.map (bP.balancing m β n).hom).app x) ≫ t m (β ⊙ₗ n) x =
        t (m ⊙ᵣ β) n x ≫ G.map ((bX.functor.map (bP.balancing m β n).hom).app x))
    (hC : ∀ (m : M) (n : N) (γ : C) (x : K),
      F.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom) ≫ t m n (γ ⊙ₗ x) =
        t m (n ⊙ᵣ γ) x ≫ G.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)) :
    ∃ φ : F ⟶ G, ∀ (m : M) (n : N) (x : K),
      φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) = t m n x := by
  have step : ∀ x : K, ∃ φ : bX.functor.flip.obj x ⋙ F ⟶ bX.functor.flip.obj x ⋙ G,
      ∀ (m : M) (n : N), φ.app ((bP.functor.obj m).obj n) = t m n x := fun x => by
    refine hP.exists_natTrans hZ ((bX.isRightExactBilinear.2 x).comp hF)
      ((bX.isRightExactBilinear.2 x).comp hG) (fun m n => t m n x) (fun {m m' n n'} f g => ?_)
      (fun m β n => hB m β n x)
    simpa using hnat f g (𝟙 x)
  choose θ hθ using step
  have hθx : ∀ {x x' : K} (u : x ⟶ x') (p : P),
      F.map ((bX.functor.obj p).map u) ≫ (θ x').app p =
        (θ x).app p ≫ G.map ((bX.functor.obj p).map u) := by
    intro x x' u p
    have key : Functor.whiskerRight (bX.functor.flip.map u) F ≫ θ x' =
        θ x ≫ Functor.whiskerRight (bX.functor.flip.map u) G := by
      refine hP.natTrans_ext hZ ((bX.isRightExactBilinear.2 x).comp hF)
        ((bX.isRightExactBilinear.2 x').comp hG) (fun m n => ?_)
      have h1 := hnat (𝟙 m) (𝟙 n) u
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hθ]
      simpa using h1
    simpa using congrArg (fun t => t.app p) key
  have hθbal : ∀ (p : P) (γ : C) (x : K),
      F.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p =
        (θ x).app (p ⊙ᵣ γ) ≫ G.map (bX.balancing p γ x).hom := by
    intro p γ x
    have hbn : ∀ {p p' : P} (f : p ⟶ p'),
        (bX.functor.map (f ⊵ᵣ γ)).app x ≫ (bX.balancing p' γ x).hom =
          (bX.balancing p γ x).hom ≫ (bX.functor.map f).app (γ ⊙ₗ x) := fun f => by
      simpa using bX.balancing_naturality f (𝟙 γ) (𝟙 x)
    let τ₁ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙ F ⟶
        bX.functor.flip.obj (γ ⊙ₗ x) ⋙ G :=
      { app := fun p => F.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p
        naturality := fun p p' f => by
          change F.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              F.map (bX.balancing p' γ x).hom ≫ (θ (γ ⊙ₗ x)).app p' =
            (F.map (bX.balancing p γ x).hom ≫ (θ (γ ⊙ₗ x)).app p) ≫
              G.map ((bX.functor.map f).app (γ ⊙ₗ x))
          rw [← F.map_comp_assoc, hbn f, F.map_comp, Category.assoc, Category.assoc]
          exact congrArg _ ((θ (γ ⊙ₗ x)).naturality f) }
    let τ₂ : (MonoidalRightAction.curriedAction C P).obj γ ⋙ bX.functor.flip.obj x ⋙ F ⟶
        bX.functor.flip.obj (γ ⊙ₗ x) ⋙ G :=
      { app := fun p => (θ x).app (p ⊙ᵣ γ) ≫ G.map (bX.balancing p γ x).hom
        naturality := fun p p' f => by
          change F.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫
              (θ x).app (p' ⊙ᵣ γ) ≫ G.map (bX.balancing p' γ x).hom =
            ((θ x).app (p ⊙ᵣ γ) ≫ G.map (bX.balancing p γ x).hom) ≫
              G.map ((bX.functor.map f).app (γ ⊙ₗ x))
          have h1 := (θ x).naturality (f ⊵ᵣ γ)
          change F.map ((bX.functor.map (f ⊵ᵣ γ)).app x) ≫ (θ x).app (p' ⊙ᵣ γ) =
            (θ x).app (p ⊙ᵣ γ) ≫ G.map ((bX.functor.map (f ⊵ᵣ γ)).app x) at h1
          rw [reassoc_of% h1, Category.assoc, ← G.map_comp, ← G.map_comp, hbn f] }
    have key : τ₁ = τ₂ := by
      refine hP.natTrans_ext hZ ((hact γ).comp ((bX.isRightExactBilinear.2 x).comp hF))
        ((bX.isRightExactBilinear.2 (γ ⊙ₗ x)).comp hG) (fun m n => ?_)
      change F.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom ≫
          (θ (γ ⊙ₗ x)).app ((bP.functor.obj m).obj n) =
        (θ x).app ((bP.functor.obj m).obj n ⊙ᵣ γ) ≫
          G.map (bX.balancing ((bP.functor.obj m).obj n) γ x).hom
      have h1 := (θ x).naturality (δᵣ (bP.functor.obj m) n γ)
      change F.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) ≫
          (θ x).app ((bP.functor.obj m).obj n ⊙ᵣ γ) =
        (θ x).app ((bP.functor.obj m).obj (n ⊙ᵣ γ)) ≫
          G.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x) at h1
      have h2 := hC m n γ x
      rw [F.map_comp, G.map_comp, Category.assoc] at h2
      rw [← cancel_epi (F.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x)),
        hθ, h2, reassoc_of% h1, hθ]
    exact congrArg (fun t => t.app p) key
  obtain ⟨φ, hφ⟩ := hX.exists_natTrans hZ hF hG (fun p x => (θ x).app p)
    (fun {p p' x x'} f u => by
      have h1 := (θ x).naturality f
      change F.map ((bX.functor.map f).app x) ≫ (θ x).app p' =
        (θ x).app p ≫ G.map ((bX.functor.map f).app x) at h1
      rw [F.map_comp, G.map_comp, Category.assoc, hθx u p', reassoc_of% h1])
    (fun p γ x => hθbal p γ x)
  exact ⟨φ, fun m n x => (hφ _ x).trans (hθ x m n)⟩

end Triple

section Quad

variable (hP : IsRelativeDeligneProduct k bP) (hX : IsRelativeDeligneProduct k bX)
  (hW : IsRelativeDeligneProduct k bW)
  (hZ : ∃ ab : Abelian Z, ab.toPreadditive = ‹Preadditive Z›)

include hP hX hW hZ

omit [MonoidalRightAction C N] [MonoidalRightAction D K] in
/-- Natural transformations out of `((M ⊠ N) ⊠ K) ⊠ L` are determined at the objects
`((m ⊠ n) ⊠ x) ⊠ l`. -/
theorem IsRelativeDeligneProduct.natTrans_ext_quad {F G : W ⥤ Z} (hF : IsRightExactLinear k F)
    (hG : IsRightExactLinear k G) {γ γ' : F ⟶ G}
    (h : ∀ (m : M) (n : N) (x : K) (l : L),
      γ.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) =
        γ'.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l)) :
    γ = γ' := by
  refine hW.natTrans_ext hZ hF hG fun ξ l => ?_
  have key : Functor.whiskerLeft (bW.functor.flip.obj l) γ =
      Functor.whiskerLeft (bW.functor.flip.obj l) γ' :=
    hP.natTrans_ext_triple hX hZ ((bW.isRightExactBilinear.2 l).comp hF)
      ((bW.isRightExactBilinear.2 l).comp hG) fun m n x => h m n x l
  exact congrArg (fun t => t.app ξ) key

variable [MonoidalLeftAction A Z] [MonoidalRightAction E Z] [BimoduleCategory A E Z]
variable [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  [∀ l : L, Functor.LeftLinear (bW.functor.flip.obj l) A]
  [∀ ξ : X, Functor.RightLinear (bW.functor.obj ξ) E]

/-- Morphisms of bimodule functors out of `((M ⊠ N) ⊠ K) ⊠ L` can be prescribed at the objects
`((m ⊠ n) ⊠ x) ⊠ l`: a family that is natural in the four variables, compatible with the three
balancings and with the lineators of the two outer actions is the family of components of a
morphism. -/
theorem IsRelativeDeligneProduct.exists_bimoduleHom_of_quad
    {F G : BimoduleFunctor k A E W Z}
    (hPr : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (hXr : ∀ d : D, IsRightExactLinear k ((MonoidalRightAction.curriedAction D X).obj d))
    (hWl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A W).obj α))
    (hWr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E W).obj ε))
    (hZl : ∀ α : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A Z).obj α))
    (hZr : ∀ ε : E, IsRightExactLinear k ((MonoidalRightAction.curriedAction E Z).obj ε))
    (t : ∀ (m : M) (n : N) (x : K) (l : L),
      F.toFunctor.obj
          ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ⟶
        G.toFunctor.obj
          ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l))
    (hnat : ∀ {m m' : M} {n n' : N} {x x' : K} {l l' : L} (f : m ⟶ m') (g : n ⟶ n')
        (u : x ⟶ x') (j : l ⟶ l'),
      F.toFunctor.map ((bW.functor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map u)).app l ≫
          (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m').obj n')).obj x')).map j) ≫
          t m' n' x' l' =
        t m n x l ≫
          G.toFunctor.map ((bW.functor.map ((bX.functor.map ((bP.functor.map f).app n ≫
              (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map u)).app l ≫
          (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m').obj n')).obj x')).map j))
    (hB : ∀ (m : M) (β : B) (n : N) (x : K) (l : L),
      F.toFunctor.map
            ((bW.functor.map ((bX.functor.map (bP.balancing m β n).hom).app x)).app l) ≫
          t m (β ⊙ₗ n) x l =
        t (m ⊙ᵣ β) n x l ≫ G.toFunctor.map
            ((bW.functor.map ((bX.functor.map (bP.balancing m β n).hom).app x)).app l))
    (hC : ∀ (m : M) (n : N) (γ : C) (x : K) (l : L),
      F.toFunctor.map ((bW.functor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)).app l) ≫ t m n (γ ⊙ₗ x) l =
        t m (n ⊙ᵣ γ) x l ≫
          G.toFunctor.map ((bW.functor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)).app l))
    (hD : ∀ (m : M) (n : N) (x : K) (d : D) (l : L),
      F.toFunctor.map
            ((bW.functor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)).app l ≫
              (bW.balancing ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d l).hom) ≫
          t m n x (d ⊙ₗ l) =
        t m n (x ⊙ᵣ d) l ≫ G.toFunctor.map
            ((bW.functor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)).app l ≫
              (bW.balancing ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d l).hom))
    (hl : ∀ (α : A) (m : M) (n : N) (x : K) (l : L),
      F.toFunctor.map ((bW.functor.map
              ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
                δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ F.toFunctor α
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ≫
            (α ⊴ₗ t m n x l) =
        t (α ⊙ₗ m) n x l ≫
          G.toFunctor.map ((bW.functor.map
              ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
                δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
            δₗ (bW.functor.flip.obj l) α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ G.toFunctor α
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l))
    (hr : ∀ (m : M) (n : N) (x : K) (l : L) (ε : E),
      F.toFunctor.map
            (δᵣ (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) l ε) ≫
          δᵣ F.toFunctor
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ε ≫
            (t m n x l ⊵ᵣ ε) =
        t m n x (l ⊙ᵣ ε) ≫
          G.toFunctor.map
            (δᵣ (bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) l ε) ≫
          δᵣ G.toFunctor
              ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) ε) :
    ∃ η : F ⟶ G, ∀ (m : M) (n : N) (x : K) (l : L),
      η.1.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) =
        t m n x l := by
  have step : ∀ l : L, ∃ φ : bW.functor.flip.obj l ⋙ F.toFunctor ⟶
      bW.functor.flip.obj l ⋙ G.toFunctor, ∀ (m : M) (n : N) (x : K),
        φ.app ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) = t m n x l := fun l => by
    refine hP.exists_natTrans_of_triple hX hZ
      ((bW.isRightExactBilinear.2 l).comp F.isRightExactLinear)
      ((bW.isRightExactBilinear.2 l).comp G.isRightExactLinear) hPr (fun m n x => t m n x l)
      (fun {m m' n n' x x'} f g u => ?_) (fun m β n x => hB m β n x l)
      (fun m n γ x => hC m n γ x l)
    simpa using hnat f g u (𝟙 l)
  choose θ hθ using step
  have hθl : ∀ {l l' : L} (j : l ⟶ l') (ξ : X),
      F.toFunctor.map ((bW.functor.obj ξ).map j) ≫ (θ l').app ξ =
        (θ l).app ξ ≫ G.toFunctor.map ((bW.functor.obj ξ).map j) := by
    intro l l' j ξ
    have key : Functor.whiskerRight (bW.functor.flip.map j) F.toFunctor ≫ θ l' =
        θ l ≫ Functor.whiskerRight (bW.functor.flip.map j) G.toFunctor := by
      refine hP.natTrans_ext_triple hX hZ ((bW.isRightExactBilinear.2 l).comp F.isRightExactLinear)
        ((bW.isRightExactBilinear.2 l').comp G.isRightExactLinear) (fun m n x => ?_)
      have h1 := hnat (𝟙 m) (𝟙 n) (𝟙 x) j
      simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.flip_map_app, hθ]
      simpa using h1
    simpa using congrArg (fun t => t.app ξ) key
  have hθbal : ∀ (ξ : X) (d : D) (l : L),
      F.toFunctor.map (bW.balancing ξ d l).hom ≫ (θ (d ⊙ₗ l)).app ξ =
        (θ l).app (ξ ⊙ᵣ d) ≫ G.toFunctor.map (bW.balancing ξ d l).hom := by
    intro ξ d l
    have hbn : ∀ {ξ ξ' : X} (f : ξ ⟶ ξ'),
        (bW.functor.map (f ⊵ᵣ d)).app l ≫ (bW.balancing ξ' d l).hom =
          (bW.balancing ξ d l).hom ≫ (bW.functor.map f).app (d ⊙ₗ l) := fun f => by
      simpa using bW.balancing_naturality f (𝟙 d) (𝟙 l)
    let τ₁ : (MonoidalRightAction.curriedAction D X).obj d ⋙ bW.functor.flip.obj l ⋙ F.toFunctor ⟶
        bW.functor.flip.obj (d ⊙ₗ l) ⋙ G.toFunctor :=
      { app := fun ξ => F.toFunctor.map (bW.balancing ξ d l).hom ≫ (θ (d ⊙ₗ l)).app ξ
        naturality := fun ξ ξ' f => by
          change F.toFunctor.map ((bW.functor.map (f ⊵ᵣ d)).app l) ≫
              F.toFunctor.map (bW.balancing ξ' d l).hom ≫ (θ (d ⊙ₗ l)).app ξ' =
            (F.toFunctor.map (bW.balancing ξ d l).hom ≫ (θ (d ⊙ₗ l)).app ξ) ≫
              G.toFunctor.map ((bW.functor.map f).app (d ⊙ₗ l))
          rw [← F.toFunctor.map_comp_assoc, hbn f, F.toFunctor.map_comp, Category.assoc,
            Category.assoc]
          exact congrArg _ ((θ (d ⊙ₗ l)).naturality f) }
    let τ₂ : (MonoidalRightAction.curriedAction D X).obj d ⋙ bW.functor.flip.obj l ⋙ F.toFunctor ⟶
        bW.functor.flip.obj (d ⊙ₗ l) ⋙ G.toFunctor :=
      { app := fun ξ => (θ l).app (ξ ⊙ᵣ d) ≫ G.toFunctor.map (bW.balancing ξ d l).hom
        naturality := fun ξ ξ' f => by
          change F.toFunctor.map ((bW.functor.map (f ⊵ᵣ d)).app l) ≫
              (θ l).app (ξ' ⊙ᵣ d) ≫ G.toFunctor.map (bW.balancing ξ' d l).hom =
            ((θ l).app (ξ ⊙ᵣ d) ≫ G.toFunctor.map (bW.balancing ξ d l).hom) ≫
              G.toFunctor.map ((bW.functor.map f).app (d ⊙ₗ l))
          have h1 := (θ l).naturality (f ⊵ᵣ d)
          change F.toFunctor.map ((bW.functor.map (f ⊵ᵣ d)).app l) ≫ (θ l).app (ξ' ⊙ᵣ d) =
            (θ l).app (ξ ⊙ᵣ d) ≫ G.toFunctor.map ((bW.functor.map (f ⊵ᵣ d)).app l) at h1
          rw [reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, hbn f] }
    have key : τ₁ = τ₂ := by
      refine hP.natTrans_ext_triple hX hZ
        ((hXr d).comp ((bW.isRightExactBilinear.2 l).comp F.isRightExactLinear))
        ((bW.isRightExactBilinear.2 (d ⊙ₗ l)).comp G.isRightExactLinear) (fun m n x => ?_)
      let p := (bP.functor.obj m).obj n
      change F.toFunctor.map (bW.balancing ((bX.functor.obj p).obj x) d l).hom ≫
          (θ (d ⊙ₗ l)).app ((bX.functor.obj p).obj x) =
        (θ l).app ((bX.functor.obj p).obj x ⊙ᵣ d) ≫
          G.toFunctor.map (bW.balancing ((bX.functor.obj p).obj x) d l).hom
      have h1 := (θ l).naturality (δᵣ (bX.functor.obj p) x d)
      change F.toFunctor.map ((bW.functor.map (δᵣ (bX.functor.obj p) x d)).app l) ≫
          (θ l).app ((bX.functor.obj p).obj x ⊙ᵣ d) =
        (θ l).app ((bX.functor.obj p).obj (x ⊙ᵣ d)) ≫
          G.toFunctor.map ((bW.functor.map (δᵣ (bX.functor.obj p) x d)).app l) at h1
      have h2 := hD m n x d l
      rw [Functor.map_comp, Functor.map_comp, Category.assoc] at h2
      rw [← cancel_epi (F.toFunctor.map ((bW.functor.map (δᵣ (bX.functor.obj p) x d)).app l)),
        hθ, h2, reassoc_of% h1, hθ]
    exact congrArg (fun t => t.app ξ) key
  obtain ⟨φ, hφ⟩ := hW.exists_natTrans hZ F.isRightExactLinear G.isRightExactLinear
    (fun ξ l => (θ l).app ξ)
    (fun {ξ ξ' l l'} f j => by
      have h1 := (θ l).naturality f
      change F.toFunctor.map ((bW.functor.map f).app l) ≫ (θ l).app ξ' =
        (θ l).app ξ ≫ G.toFunctor.map ((bW.functor.map f).app l) at h1
      rw [Functor.map_comp, Functor.map_comp, Category.assoc, hθl j ξ', reassoc_of% h1])
    (fun ξ d l => hθbal ξ d l)
  have hφe : ∀ (m : M) (n : N) (x : K) (l : L),
      φ.app ((bW.functor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).obj l) =
        t m n x l := fun m n x l => (hφ _ l).trans (hθ l m n x)
  have hleft : ∀ (α : A) (y : W),
      δₗ F.toFunctor α y ≫ (α ⊴ₗ φ.app y) = φ.app (α ⊙ₗ y) ≫ δₗ G.toFunctor α y := by
    intro α y
    let τ₁ : (MonoidalLeftAction.curriedAction A W).obj α ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Z).obj α :=
      { app := fun y => δₗ F.toFunctor α y ≫ (α ⊴ₗ φ.app y)
        naturality := fun y y' f => by
          change F.toFunctor.map (α ⊴ₗ f) ≫ δₗ F.toFunctor α y' ≫ (α ⊴ₗ φ.app y') =
            (δₗ F.toFunctor α y ≫ (α ⊴ₗ φ.app y)) ≫ (α ⊴ₗ G.toFunctor.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.naturality] }
    let τ₂ : (MonoidalLeftAction.curriedAction A W).obj α ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalLeftAction.curriedAction A Z).obj α :=
      { app := fun y => φ.app (α ⊙ₗ y) ≫ δₗ G.toFunctor α y
        naturality := fun y y' f => by
          change F.toFunctor.map (α ⊴ₗ f) ≫ φ.app (α ⊙ₗ y') ≫ δₗ G.toFunctor α y' =
            (φ.app (α ⊙ₗ y) ≫ δₗ G.toFunctor α y) ≫ (α ⊴ₗ G.toFunctor.map f)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have key : τ₁ = τ₂ := by
      refine hP.natTrans_ext_quad hX hW hZ ((hWl α).comp F.isRightExactLinear)
        (G.isRightExactLinear.comp (hZl α)) (fun m n x l => ?_)
      let q := (bX.functor.obj ((bP.functor.obj m).obj n)).obj x
      let u := (bW.functor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))).app l ≫
        δₗ (bW.functor.flip.obj l) α q
      change δₗ F.toFunctor α ((bW.functor.obj q).obj l) ≫
          (α ⊴ₗ φ.app ((bW.functor.obj q).obj l)) =
        φ.app (α ⊙ₗ (bW.functor.obj q).obj l) ≫ δₗ G.toFunctor α ((bW.functor.obj q).obj l)
      have h1 : F.toFunctor.map u ≫ φ.app (α ⊙ₗ (bW.functor.obj q).obj l) =
          φ.app ((bW.functor.obj ((bX.functor.obj
            ((bP.functor.obj (α ⊙ₗ m)).obj n)).obj x)).obj l) ≫ G.toFunctor.map u :=
        φ.naturality u
      rw [← cancel_epi (F.toFunctor.map u), reassoc_of% h1, hφe, hφe]
      exact hl α m n x l
    exact congrArg (fun t => t.app y) key
  have hright : ∀ (y : W) (ε : E),
      δᵣ F.toFunctor y ε ≫ (φ.app y ⊵ᵣ ε) = φ.app (y ⊙ᵣ ε) ≫ δᵣ G.toFunctor y ε := by
    intro y ε
    let τ₁ : (MonoidalRightAction.curriedAction E W).obj ε ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalRightAction.curriedAction E Z).obj ε :=
      { app := fun y => δᵣ F.toFunctor y ε ≫ (φ.app y ⊵ᵣ ε)
        naturality := fun y y' f => by
          change F.toFunctor.map (f ⊵ᵣ ε) ≫ δᵣ F.toFunctor y' ε ≫ (φ.app y' ⊵ᵣ ε) =
            (δᵣ F.toFunctor y ε ≫ (φ.app y ⊵ᵣ ε)) ≫ (G.toFunctor.map f ⊵ᵣ ε)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.naturality] }
    let τ₂ : (MonoidalRightAction.curriedAction E W).obj ε ⋙ F.toFunctor ⟶
        G.toFunctor ⋙ (MonoidalRightAction.curriedAction E Z).obj ε :=
      { app := fun y => φ.app (y ⊙ᵣ ε) ≫ δᵣ G.toFunctor y ε
        naturality := fun y y' f => by
          change F.toFunctor.map (f ⊵ᵣ ε) ≫ φ.app (y' ⊙ᵣ ε) ≫ δᵣ G.toFunctor y' ε =
            (φ.app (y ⊙ᵣ ε) ≫ δᵣ G.toFunctor y ε) ≫ (G.toFunctor.map f ⊵ᵣ ε)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have key : τ₁ = τ₂ := by
      refine hP.natTrans_ext_quad hX hW hZ ((hWr ε).comp F.isRightExactLinear)
        (G.isRightExactLinear.comp (hZr ε)) (fun m n x l => ?_)
      let q := (bX.functor.obj ((bP.functor.obj m).obj n)).obj x
      change δᵣ F.toFunctor ((bW.functor.obj q).obj l) ε ≫
          (φ.app ((bW.functor.obj q).obj l) ⊵ᵣ ε) =
        φ.app ((bW.functor.obj q).obj l ⊙ᵣ ε) ≫ δᵣ G.toFunctor ((bW.functor.obj q).obj l) ε
      have h1 := φ.naturality (δᵣ (bW.functor.obj q) l ε)
      rw [← cancel_epi (F.toFunctor.map (δᵣ (bW.functor.obj q) l ε)), reassoc_of% h1, hφe, hφe]
      exact hr m n x l ε
    exact congrArg (fun t => t.app y) key
  exact ⟨⟨φ, hleft, hright⟩, hφe⟩

end Quad

end TensorCat
