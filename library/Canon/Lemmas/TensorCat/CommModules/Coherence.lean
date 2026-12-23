/-
Over modules over commutative Noetherian rings, natural transformations and natural
isomorphisms are automatically compatible with lineators and balancings.
-/
import Canon.Lemmas.TensorCat.CommModules.Cells
import Canon.Lemmas.TensorCat.FiniteModules.VectCoherence
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.TC.Bicategory
import Canon.TensorCat.TC.Composite

/-!
# Coherence over modules over commutative rings

Let `S` be a commutative Noetherian ring and let the monoidal category `FGModuleCat S` act
on linear categories, by actions that are right exact in each variable. Every finitely
generated `S`-module is a cokernel of a morphism between finite direct sums of copies of the
unit object `S`, so a family of morphisms out of a right exact functor that is natural in an
`S`-module `X` is determined by its value at `X = S` (`eq_of_natural_of_unit`), where the
unit laws of lineators and balancings decide. Hence, for such rings `S`, `W` and `T`:

* `isBimoduleTransformation_of_natTrans`: every natural transformation between bimodule
  functors is a bimodule transformation;
* `isInducedFunctor_of_natIso`: a bimodule functor `H` is induced by `F` and `G` as soon as
  `H (b (m, n)) ≅ b' (F m, G n)` naturally;
* `isAssociator_of_natIso`: a bimodule functor `a` is an associator as soon as
  `a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` naturally.

For the finite tensor categories `commAlg k S` of modules over commutative semisimple
algebras this gives, between any finite bimodule categories over them:

* `isBimoduleTransformation_of_commAlg`, `isoOfNatIsoOfCommAlg`: a natural transformation
  between the underlying functors of two 2-morphisms is a 3-morphism, and a natural
  isomorphism is an isomorphism of 2-morphisms;
* `isInduced_of_commAlg`: a 2-morphism `H` between composites is induced by `F` and `G` as
  soon as `H (m ⊠ n) ≅ F m ⊠ G n` naturally in `m` and `n`;
* `isAssociator_of_commAlg`: a 2-morphism `a` is the associativity equivalence of four
  presentations of composites as soon as `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)` naturally.

For `S = k` these are the statements of `Canon.Lemmas.TensorCat.FiniteModules.VectCoherence`
and `Canon.Lemmas.TensorCat.FiniteModules.VectAssociator` over vector spaces.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w

namespace TensorCat.CommModules

open FiniteModules (balancing_naturality_middle leftLineator_naturality_left leftLineator_unit
  rightLineator_naturality_right rightLineator_unit)

section Unit

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]

/-- Two families of morphisms, both natural in a finitely generated module over a commutative
Noetherian ring `S`, from a right exact linear functor to another functor agree as soon as
they agree at the module `S`, the unit object. -/
theorem eq_of_natural_of_unit {Φ Ψ : FGModuleCat.{w} S ⥤ L} (hΦ : IsRightExactLinear k Φ)
    (α β : ∀ X : FGModuleCat.{w} S, Φ.obj X ⟶ Ψ.obj X)
    (hα : ∀ {X X' : FGModuleCat.{w} S} (f : X ⟶ X'), Φ.map f ≫ α X' = α X ≫ Ψ.map f)
    (hβ : ∀ {X X' : FGModuleCat.{w} S} (f : X ⟶ X'), Φ.map f ≫ β X' = β X ≫ Ψ.map f)
    (h : α (𝟙_ (FGModuleCat.{w} S)) = β (𝟙_ (FGModuleCat.{w} S))) (X : FGModuleCat.{w} S) :
    α X = β X := by
  obtain ⟨hadd, -, hcolim⟩ := hΦ
  have key : (⟨α, fun _ _ f => hα f⟩ : Φ ⟶ Ψ) = ⟨β, fun _ _ f => hβ f⟩ :=
    FiniteModules.natTrans_ext_of_app_ring h
  exact congrArg (fun t => t.app X) key

end Unit

section Transformation

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
  {T : Type w} [CommRing T] [Algebra k T] [IsNoetherianRing T]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} S) M] [MonoidalRightAction (FGModuleCat.{w} T) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} S) N] [MonoidalRightAction (FGModuleCat.{w} T) N]

/-- Over modules over commutative Noetherian rings `S` and `T`, every natural transformation
between functors that commute with the left action of the `S`-modules and the right action
of the `T`-modules is a bimodule transformation, provided the source functor is right exact
linear and the actions on the source category are right exact and linear in each
variable. -/
theorem isBimoduleTransformation_of_natTrans
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M))
    {F G : M ⥤ N} [F.LeftLinear (FGModuleCat.{w} S)] [F.RightLinear (FGModuleCat.{w} T)]
    [G.LeftLinear (FGModuleCat.{w} S)] [G.RightLinear (FGModuleCat.{w} T)]
    (hF : IsRightExactLinear k F) (η : F ⟶ G) :
    IsBimoduleTransformation (FGModuleCat.{w} S) (FGModuleCat.{w} T) η := by
  constructor
  · intro c m
    refine eq_of_natural_of_unit
      (Φ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙ F)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) N).flip.obj (G.obj m))
      ((hMl.2 m).comp hF)
      (fun X => δₗ F X m ≫ (X ⊴ₗ η.app m)) (fun X => η.app (X ⊙ₗ m) ≫ δₗ G X m) ?_ ?_ ?_ c
    · intro X X' f
      change F.map (f ⊵ₗ m) ≫ δₗ F X' m ≫ (X' ⊴ₗ η.app m) =
        (δₗ F X m ≫ (X ⊴ₗ η.app m)) ≫ (f ⊵ₗ G.obj m)
      rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange]
    · intro X X' f
      change F.map (f ⊵ₗ m) ≫ η.app (X' ⊙ₗ m) ≫ δₗ G X' m =
        (η.app (X ⊙ₗ m) ≫ δₗ G X m) ≫ (f ⊵ₗ G.obj m)
      rw [η.naturality_assoc, δₗ_naturality_left, Category.assoc]
    · change δₗ F (𝟙_ (FGModuleCat.{w} S)) m ≫ (𝟙_ (FGModuleCat.{w} S) ⊴ₗ η.app m) =
        η.app (𝟙_ (FGModuleCat.{w} S) ⊙ₗ m) ≫ δₗ G (𝟙_ (FGModuleCat.{w} S)) m
      rw [← cancel_mono (λₗ[FGModuleCat.{w} S] (G.obj m)).hom, Category.assoc, Category.assoc,
        δₗ_unitality_hom, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
        δₗ_unitality_hom_assoc, η.naturality]
  · intro m d
    refine eq_of_natural_of_unit
      (Φ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) M).flip.obj m ⋙ F)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj (G.obj m))
      ((hMr.2 m).comp hF)
      (fun Y => δᵣ F m Y ≫ (η.app m ⊵ᵣ Y)) (fun Y => η.app (m ⊙ᵣ Y) ≫ δᵣ G m Y) ?_ ?_ ?_ d
    · intro Y Y' f
      change F.map (m ⊴ᵣ f) ≫ δᵣ F m Y' ≫ (η.app m ⊵ᵣ Y') =
        (δᵣ F m Y ≫ (η.app m ⊵ᵣ Y)) ≫ (G.obj m ⊴ᵣ f)
      rw [δᵣ_naturality_right_assoc, Category.assoc, MonoidalRightAction.action_exchange]
    · intro Y Y' f
      change F.map (m ⊴ᵣ f) ≫ η.app (m ⊙ᵣ Y') ≫ δᵣ G m Y' =
        (η.app (m ⊙ᵣ Y) ≫ δᵣ G m Y) ≫ (G.obj m ⊴ᵣ f)
      rw [η.naturality_assoc, δᵣ_naturality_right, Category.assoc]
    · change δᵣ F m (𝟙_ (FGModuleCat.{w} T)) ≫ (η.app m ⊵ᵣ 𝟙_ (FGModuleCat.{w} T)) =
        η.app (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} T)) ≫ δᵣ G m (𝟙_ (FGModuleCat.{w} T))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} T] (G.obj m)).hom, Category.assoc, Category.assoc,
        δᵣ_unitality_hom, ← MonoidalRightAction.actionUnitIso_hom_naturality,
        δᵣ_unitality_hom_assoc, η.naturality]

end Transformation

section Induced

variable {k : Type w} [Field k] {S : Type w} [CommRing S] [Algebra k S] [IsNoetherianRing S]
  {W : Type w} [CommRing W] [Algebra k W] [IsNoetherianRing W]
  {T : Type w} [CommRing T] [Algebra k T] [IsNoetherianRing T]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} S) M] [MonoidalRightAction (FGModuleCat.{w} W) M]
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} W) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} W) N] [MonoidalRightAction (FGModuleCat.{w} T) N]
  [BimoduleCategory (FGModuleCat.{w} W) (FGModuleCat.{w} T) N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction (FGModuleCat.{w} S) P] [MonoidalRightAction (FGModuleCat.{w} T) P]
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) P]
variable {M' : Type (w + 1)} [Category.{w} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction (FGModuleCat.{w} S) M'] [MonoidalRightAction (FGModuleCat.{w} W) M']
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} W) M']
variable {N' : Type (w + 1)} [Category.{w} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction (FGModuleCat.{w} W) N'] [MonoidalRightAction (FGModuleCat.{w} T) N']
  [BimoduleCategory (FGModuleCat.{w} W) (FGModuleCat.{w} T) N']
variable {P' : Type (w + 1)} [Category.{w} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction (FGModuleCat.{w} S) P'] [MonoidalRightAction (FGModuleCat.{w} T) P']
  [BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) P']

/-- Over modules over commutative Noetherian rings `S`, `W` and `T`, a bimodule functor `H`
is induced by the bimodule functors `F` and `G`, with respect to `W`-balanced functors `b`
and `b'` whose functors of one variable are linear for the outer actions, as soon as there
are isomorphisms `H (b (m, n)) ≅ b' (F m, G n)` natural in `m` and `n`: their compatibility
with the balancings and with the lineators is automatic. The actions on the source
categories are assumed right exact and linear in each variable. -/
theorem isInducedFunctor_of_natIso
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} W) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N))
    (b : BalancedFunctor k (FGModuleCat.{w} W) M N P)
    [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) (FGModuleCat.{w} S)]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) (FGModuleCat.{w} T)]
    (b' : BalancedFunctor k (FGModuleCat.{w} W) M' N' P')
    [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) (FGModuleCat.{w} S)]
    [∀ m : M', Functor.RightLinear (b'.functor.obj m) (FGModuleCat.{w} T)]
    (F : BimoduleFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} W) M M')
    (G : BimoduleFunctor k (FGModuleCat.{w} W) (FGModuleCat.{w} T) N N')
    (H : BimoduleFunctor k (FGModuleCat.{w} S) (FGModuleCat.{w} T) P P')
    (e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
      (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (he : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫ (e m' n').hom =
        (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) :
    IsInducedFunctor b b' F G H := by
  have he₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.toFunctor.map ((b.functor.map f).app n) ≫ (e m' n).hom =
        (e m n).hom ≫ (b'.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) := by
    intro m m' f n
    have h := he f (𝟙 n)
    simpa using h
  have he₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.toFunctor.map ((b.functor.obj m).map g) ≫ (e m n').hom =
        (e m n).hom ≫ (b'.functor.obj (F.toFunctor.obj m)).map (G.toFunctor.map g) := by
    intro m n n' g
    have h := he (𝟙 m) g
    simpa using h
  refine ⟨e, he, ?_, ?_, ?_⟩
  · intro m β n
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} W) M).flip.obj m ⋙
        b.functor.flip.obj n) ⋙ H.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} W) N').flip.obj
        (G.toFunctor.obj n) ⋙ b'.functor.obj (F.toFunctor.obj m))
      (((hMr.2 m).comp (b.isRightExactBilinear.2 n)).comp H.isRightExactLinear)
      (fun X => H.toFunctor.map (b.balancing m X n).hom ≫ (e m (X ⊙ₗ n)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor X n))
      (fun X => (e (m ⊙ᵣ X) n).hom ≫
        (b'.functor.map (δᵣ F.toFunctor m X)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) X (G.toFunctor.obj n)).hom) ?_ ?_ ?_ β
    · intro X X' f
      change H.toFunctor.map ((b.functor.map (m ⊴ᵣ f)).app n) ≫
          H.toFunctor.map (b.balancing m X' n).hom ≫ (e m (X' ⊙ₗ n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor X' n) =
        (H.toFunctor.map (b.balancing m X n).hom ≫ (e m (X ⊙ₗ n)).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δₗ G.toFunctor X n)) ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (f ⊵ₗ G.toFunctor.obj n)
      rw [← H.toFunctor.map_comp_assoc, balancing_naturality_middle,
        H.toFunctor.map_comp_assoc, reassoc_of% he₂ m (f ⊵ₗ n), ← Functor.map_comp,
        δₗ_naturality_left, Functor.map_comp]
      simp only [Category.assoc]
    · intro X X' f
      change H.toFunctor.map ((b.functor.map (m ⊴ᵣ f)).app n) ≫ (e (m ⊙ᵣ X') n).hom ≫
          (b'.functor.map (δᵣ F.toFunctor m X')).app (G.toFunctor.obj n) ≫
            (b'.balancing (F.toFunctor.obj m) X' (G.toFunctor.obj n)).hom =
        ((e (m ⊙ᵣ X) n).hom ≫ (b'.functor.map (δᵣ F.toFunctor m X)).app (G.toFunctor.obj n) ≫
          (b'.balancing (F.toFunctor.obj m) X (G.toFunctor.obj n)).hom) ≫
            (b'.functor.obj (F.toFunctor.obj m)).map (f ⊵ₗ G.toFunctor.obj n)
      rw [reassoc_of% he₁ (m ⊴ᵣ f) n, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        δᵣ_naturality_right, Functor.map_comp, NatTrans.comp_app, Category.assoc,
        Category.assoc, Category.assoc, balancing_naturality_middle]
    · change H.toFunctor.map (b.balancing m (𝟙_ (FGModuleCat.{w} W)) n).hom ≫
          (e m (𝟙_ (FGModuleCat.{w} W) ⊙ₗ n)).hom ≫
            (b'.functor.obj (F.toFunctor.obj m)).map
              (δₗ G.toFunctor (𝟙_ (FGModuleCat.{w} W)) n) =
        (e (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} W)) n).hom ≫
          (b'.functor.map (δᵣ F.toFunctor m (𝟙_ (FGModuleCat.{w} W)))).app
            (G.toFunctor.obj n) ≫
            (b'.balancing (F.toFunctor.obj m) (𝟙_ (FGModuleCat.{w} W))
              (G.toFunctor.obj n)).hom
      rw [← cancel_mono ((b'.functor.obj (F.toFunctor.obj m)).map
        (λₗ[FGModuleCat.{w} W] (G.toFunctor.obj n)).hom)]
      simp only [Category.assoc]
      rw [← Functor.map_comp, δₗ_unitality_hom, ← he₂, ← H.toFunctor.map_comp_assoc,
        b.triangle, b'.triangle, ← NatTrans.comp_app, ← Functor.map_comp, δᵣ_unitality_hom,
        ← he₁]
  · intro a m n
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) M).flip.obj m ⋙
        b.functor.flip.obj n) ⋙ H.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} S) P').flip.obj
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)))
      (((hMl.2 m).comp (b.isRightExactBilinear.2 n)).comp H.isRightExactLinear)
      (fun X => H.toFunctor.map (δₗ (b.functor.flip.obj n) X m) ≫
        δₗ H.toFunctor X ((b.functor.obj m).obj n) ≫ (X ⊴ₗ (e m n).hom))
      (fun X => (e (X ⊙ₗ m) n).hom ≫
        (b'.functor.map (δₗ F.toFunctor X m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) X (F.toFunctor.obj m)) ?_ ?_ ?_ a
    · intro X X' f
      change H.toFunctor.map ((b.functor.map (f ⊵ₗ m)).app n) ≫
          H.toFunctor.map (δₗ (b.functor.flip.obj n) X' m) ≫
            δₗ H.toFunctor X' ((b.functor.obj m).obj n) ≫ (X' ⊴ₗ (e m n).hom) =
        (H.toFunctor.map (δₗ (b.functor.flip.obj n) X m) ≫
          δₗ H.toFunctor X ((b.functor.obj m).obj n) ≫ (X ⊴ₗ (e m n).hom)) ≫
            (f ⊵ₗ (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
      rw [← H.toFunctor.map_comp_assoc, leftLineator_naturality_left,
        H.toFunctor.map_comp_assoc, δₗ_naturality_left_assoc,
        ← MonoidalLeftAction.action_exchange]
      simp only [Category.assoc]
    · intro X X' f
      change H.toFunctor.map ((b.functor.map (f ⊵ₗ m)).app n) ≫ (e (X' ⊙ₗ m) n).hom ≫
          (b'.functor.map (δₗ F.toFunctor X' m)).app (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) X' (F.toFunctor.obj m) =
        ((e (X ⊙ₗ m) n).hom ≫ (b'.functor.map (δₗ F.toFunctor X m)).app (G.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) X (F.toFunctor.obj m)) ≫
            (f ⊵ₗ (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
      rw [reassoc_of% he₁ (f ⊵ₗ m) n, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        δₗ_naturality_left, Functor.map_comp, NatTrans.comp_app, Category.assoc,
        Category.assoc, Category.assoc, leftLineator_naturality_left]
    · change H.toFunctor.map (δₗ (b.functor.flip.obj n) (𝟙_ (FGModuleCat.{w} S)) m) ≫
          δₗ H.toFunctor (𝟙_ (FGModuleCat.{w} S)) ((b.functor.obj m).obj n) ≫
            (𝟙_ (FGModuleCat.{w} S) ⊴ₗ (e m n).hom) =
        (e (𝟙_ (FGModuleCat.{w} S) ⊙ₗ m) n).hom ≫
          (b'.functor.map (δₗ F.toFunctor (𝟙_ (FGModuleCat.{w} S)) m)).app
            (G.toFunctor.obj n) ≫
            δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) (𝟙_ (FGModuleCat.{w} S))
              (F.toFunctor.obj m)
      rw [← cancel_mono (λₗ[FGModuleCat.{w} S]
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))).hom]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
        ← H.toFunctor.map_comp_assoc, leftLineator_unit,
        leftLineator_unit, ← NatTrans.comp_app, ← Functor.map_comp,
        δₗ_unitality_hom, ← he₁]
  · intro m n c
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} T) N).flip.obj n ⋙
        b.functor.obj m) ⋙ H.toFunctor)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} T) P').flip.obj
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)))
      (((hNr.2 n).comp (b.isRightExactBilinear.1 m)).comp H.isRightExactLinear)
      (fun Y => H.toFunctor.map (δᵣ (b.functor.obj m) n Y) ≫
        δᵣ H.toFunctor ((b.functor.obj m).obj n) Y ≫ ((e m n).hom ⊵ᵣ Y))
      (fun Y => (e m (n ⊙ᵣ Y)).hom ≫
        (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n Y) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) Y) ?_ ?_ ?_ c
    · intro Y Y' f
      change H.toFunctor.map ((b.functor.obj m).map (n ⊴ᵣ f)) ≫
          H.toFunctor.map (δᵣ (b.functor.obj m) n Y') ≫
            δᵣ H.toFunctor ((b.functor.obj m).obj n) Y' ≫ ((e m n).hom ⊵ᵣ Y') =
        (H.toFunctor.map (δᵣ (b.functor.obj m) n Y) ≫
          δᵣ H.toFunctor ((b.functor.obj m).obj n) Y ≫ ((e m n).hom ⊵ᵣ Y)) ≫
            ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⊴ᵣ f)
      rw [← H.toFunctor.map_comp_assoc, rightLineator_naturality_right,
        H.toFunctor.map_comp_assoc, δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange]
      simp only [Category.assoc]
    · intro Y Y' f
      change H.toFunctor.map ((b.functor.obj m).map (n ⊴ᵣ f)) ≫ (e m (n ⊙ᵣ Y')).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n Y') ≫
            δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) Y' =
        ((e m (n ⊙ᵣ Y)).hom ≫ (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n Y) ≫
          δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) Y) ≫
            ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) ⊴ᵣ f)
      rw [reassoc_of% he₂ m (n ⊴ᵣ f), ← Functor.map_comp_assoc, δᵣ_naturality_right,
        Functor.map_comp_assoc, Category.assoc, Category.assoc,
        rightLineator_naturality_right]
    · change H.toFunctor.map (δᵣ (b.functor.obj m) n (𝟙_ (FGModuleCat.{w} T))) ≫
          δᵣ H.toFunctor ((b.functor.obj m).obj n) (𝟙_ (FGModuleCat.{w} T)) ≫
            ((e m n).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} T)) =
        (e m (n ⊙ᵣ 𝟙_ (FGModuleCat.{w} T))).hom ≫
          (b'.functor.obj (F.toFunctor.obj m)).map
            (δᵣ G.toFunctor n (𝟙_ (FGModuleCat.{w} T))) ≫
            δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) (𝟙_ (FGModuleCat.{w} T))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} T]
        ((b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))).hom]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc,
        ← H.toFunctor.map_comp_assoc, rightLineator_unit,
        rightLineator_unit, ← Functor.map_comp, δᵣ_unitality_hom, ← he₂]

end Induced

section Associator

variable {k : Type w} [Field k]
  {R₁ : Type w} [CommRing R₁] [Algebra k R₁] [IsNoetherianRing R₁]
  {R₂ : Type w} [CommRing R₂] [Algebra k R₂] [IsNoetherianRing R₂]
  {R₃ : Type w} [CommRing R₃] [Algebra k R₃] [IsNoetherianRing R₃]
  {R₄ : Type w} [CommRing R₄] [Algebra k R₄] [IsNoetherianRing R₄]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction (FGModuleCat.{w} R₁) M] [MonoidalRightAction (FGModuleCat.{w} R₂) M]
  [BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₂) M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction (FGModuleCat.{w} R₂) N] [MonoidalRightAction (FGModuleCat.{w} R₃) N]
  [BimoduleCategory (FGModuleCat.{w} R₂) (FGModuleCat.{w} R₃) N]
variable {Z : Type (w + 1)} [Category.{w} Z] [Preadditive Z] [Linear k Z]
  [MonoidalLeftAction (FGModuleCat.{w} R₃) Z] [MonoidalRightAction (FGModuleCat.{w} R₄) Z]
  [BimoduleCategory (FGModuleCat.{w} R₃) (FGModuleCat.{w} R₄) Z]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction (FGModuleCat.{w} R₁) P] [MonoidalRightAction (FGModuleCat.{w} R₃) P]
  [BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₃) P]
variable {Q : Type (w + 1)} [Category.{w} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction (FGModuleCat.{w} R₂) Q] [MonoidalRightAction (FGModuleCat.{w} R₄) Q]
  [BimoduleCategory (FGModuleCat.{w} R₂) (FGModuleCat.{w} R₄) Q]
variable {X : Type (w + 1)} [Category.{w} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction (FGModuleCat.{w} R₁) X] [MonoidalRightAction (FGModuleCat.{w} R₄) X]
  [BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄) X]
variable {Y : Type (w + 1)} [Category.{w} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction (FGModuleCat.{w} R₁) Y] [MonoidalRightAction (FGModuleCat.{w} R₄) Y]
  [BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄) Y]

/-- Over modules over commutative Noetherian rings `R₁`, `R₂`, `R₃` and `R₄`, a bimodule
functor `a` is an associator for four balanced functors, whose functors of one variable are
linear for the outer actions, as soon as there are isomorphisms
`a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` natural in the three variables: their
compatibility with the balancings and with the lineators is automatic. The actions on the
three source categories are assumed right exact and linear in each variable. -/
theorem isAssociator_of_natIso
    (hMl : IsRightExactBilinear k (MonoidalLeftAction.curriedAction (FGModuleCat.{w} R₁) M))
    (hMr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} R₂) M))
    (hNr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} R₃) N))
    (hZr : IsRightExactBilinear k (MonoidalRightAction.curriedAction (FGModuleCat.{w} R₄) Z))
    (bP : BalancedFunctor k (FGModuleCat.{w} R₂) M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) (FGModuleCat.{w} R₁)]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) (FGModuleCat.{w} R₃)]
    (bX : BalancedFunctor k (FGModuleCat.{w} R₃) P Z X)
    [∀ x : Z, Functor.LeftLinear (bX.functor.flip.obj x) (FGModuleCat.{w} R₁)]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) (FGModuleCat.{w} R₄)]
    (bQ : BalancedFunctor k (FGModuleCat.{w} R₃) N Z Q)
    [∀ x : Z, Functor.LeftLinear (bQ.functor.flip.obj x) (FGModuleCat.{w} R₂)]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) (FGModuleCat.{w} R₄)]
    (bY : BalancedFunctor k (FGModuleCat.{w} R₂) M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) (FGModuleCat.{w} R₁)]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) (FGModuleCat.{w} R₄)]
    (a : BimoduleFunctor k (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄) X Y)
    (e : ∀ (m : M) (n : N) (x : Z),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
    (he : ∀ {m m' : M} {n n' : N} {x x' : Z} (f : m ⟶ m') (g : n ⟶ n') (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n ≫
            (bP.functor.obj m').map g)).app x ≫
          (bX.functor.obj ((bP.functor.obj m').obj n')).map h) ≫ (e m' n' x').hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h))
    (hbP : bP.IsBimoduleBalanced (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₃))
    (hbX : bX.IsBimoduleBalanced (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄))
    (hbQ : bQ.IsBimoduleBalanced (FGModuleCat.{w} R₂) (FGModuleCat.{w} R₄))
    (hbY : bY.IsBimoduleBalanced (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄)) :
    IsAssociator bP bX bQ bY a := by
  have he₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : Z),
      a.toFunctor.map ((bX.functor.map ((bP.functor.map f).app n)).app x) ≫ (e m' n x).hom =
        (e m n x).hom ≫ (bY.functor.map f).app ((bQ.functor.obj n).obj x) := by
    intro m m' f n x
    have h := he f (𝟙 n) (𝟙 x)
    simpa using h
  have he₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : Z),
      a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map g)).app x) ≫ (e m n' x).hom =
        (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.map g).app x) := by
    intro m n n' g x
    have h := he (𝟙 m) g (𝟙 x)
    simpa using h
  have he₃ : ∀ (m : M) (n : N) {x x' : Z} (h : x ⟶ x'),
      a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map h) ≫ (e m n x').hom =
        (e m n x).hom ≫ (bY.functor.obj m).map ((bQ.functor.obj n).map h) := by
    intro m n x x' h
    have h' := he (𝟙 m) (𝟙 n) h
    simpa using h'
  refine ⟨hbP, hbX, hbQ, hbY, e, he, ?_, ?_, ?_, ?_⟩
  · intro m β n x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalRightAction.curriedAction (FGModuleCat.{w} R₂) M).flip.obj m ⋙
        bP.functor.flip.obj n) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} R₂) Q).flip.obj
        ((bQ.functor.obj n).obj x) ⋙ bY.functor.obj m)
      ((((hMr.2 m).comp (bP.isRightExactBilinear.2 n)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (bP.balancing m V n).hom).app x) ≫
        (e m (V ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V n))
      (fun V => (e (m ⊙ᵣ V) n x).hom ≫
        (bY.balancing m V ((bQ.functor.obj n).obj x)).hom) ?_ ?_ ?_ β
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (m ⊴ᵣ f)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (bP.balancing m V' n).hom).app x) ≫
            (e m (V' ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V' n) =
        (a.toFunctor.map ((bX.functor.map (bP.balancing m V n).hom).app x) ≫
          (e m (V ⊙ₗ n) x).hom ≫ (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) V n)) ≫
            (bY.functor.obj m).map (f ⊵ₗ (bQ.functor.obj n).obj x)
      rw [← a.toFunctor.map_comp_assoc, ← NatTrans.comp_app, ← Functor.map_comp,
        balancing_naturality_middle, Functor.map_comp, NatTrans.comp_app,
        a.toFunctor.map_comp_assoc, reassoc_of% he₂ m (f ⊵ₗ n) x, ← Functor.map_comp,
        leftLineator_naturality_left, Functor.map_comp]
      simp only [Category.assoc]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (m ⊴ᵣ f)).app n)).app x) ≫
          (e (m ⊙ᵣ V') n x).hom ≫ (bY.balancing m V' ((bQ.functor.obj n).obj x)).hom =
        ((e (m ⊙ᵣ V) n x).hom ≫ (bY.balancing m V ((bQ.functor.obj n).obj x)).hom) ≫
          (bY.functor.obj m).map (f ⊵ₗ (bQ.functor.obj n).obj x)
      rw [reassoc_of% he₁ (m ⊴ᵣ f) n x, balancing_naturality_middle, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (bP.balancing m (𝟙_ (FGModuleCat.{w} R₂)) n).hom).app x) ≫
          (e m (𝟙_ (FGModuleCat.{w} R₂) ⊙ₗ n) x).hom ≫
            (bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) (𝟙_ (FGModuleCat.{w} R₂)) n) =
        (e (m ⊙ᵣ 𝟙_ (FGModuleCat.{w} R₂)) n x).hom ≫
          (bY.balancing m (𝟙_ (FGModuleCat.{w} R₂)) ((bQ.functor.obj n).obj x)).hom
      rw [← cancel_mono ((bY.functor.obj m).map
        (λₗ[FGModuleCat.{w} R₂] ((bQ.functor.obj n).obj x)).hom)]
      simp only [Category.assoc]
      rw [← Functor.map_comp, leftLineator_unit, ← he₂, ← a.toFunctor.map_comp_assoc,
        ← NatTrans.comp_app, ← Functor.map_comp, bP.triangle, bY.triangle, ← he₁]
  · intro m n γ x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalRightAction.curriedAction (FGModuleCat.{w} R₃) N).flip.obj n ⋙
        bP.functor.obj m) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := ((MonoidalLeftAction.curriedAction (FGModuleCat.{w} R₃) Z).flip.obj x ⋙
        bQ.functor.obj n) ⋙ bY.functor.obj m)
      ((((hNr.2 n).comp (bP.isRightExactBilinear.1 m)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x ≫
        (bX.balancing ((bP.functor.obj m).obj n) V x).hom) ≫ (e m n (V ⊙ₗ x)).hom)
      (fun V => (e m (n ⊙ᵣ V) x).hom ≫
        (bY.functor.obj m).map (bQ.balancing n V x).hom) ?_ ?_ ?_ γ
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V')).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) V' x).hom) ≫ (e m n (V' ⊙ₗ x)).hom =
        (a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x ≫
          (bX.balancing ((bP.functor.obj m).obj n) V x).hom) ≫ (e m n (V ⊙ₗ x)).hom) ≫
            (bY.functor.obj m).map ((bQ.functor.obj n).map (f ⊵ₗ x))
      have h1 : a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V')).app x) =
          a.toFunctor.map ((bX.functor.map (δᵣ (bP.functor.obj m) n V)).app x) ≫
            a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).obj n ⊴ᵣ f)).app x) := by
        rw [← a.toFunctor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
          rightLineator_naturality_right, Functor.map_comp, NatTrans.comp_app,
          a.toFunctor.map_comp]
      have h2 : a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).obj n ⊴ᵣ f)).app x) ≫
          a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) V' x).hom =
          a.toFunctor.map (bX.balancing ((bP.functor.obj m).obj n) V x).hom ≫
            a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (f ⊵ₗ x)) := by
        rw [← a.toFunctor.map_comp, balancing_naturality_middle, a.toFunctor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, he₃]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.obj m).map (n ⊴ᵣ f))).app x) ≫
          (e m (n ⊙ᵣ V') x).hom ≫ (bY.functor.obj m).map (bQ.balancing n V' x).hom =
        ((e m (n ⊙ᵣ V) x).hom ≫ (bY.functor.obj m).map (bQ.balancing n V x).hom) ≫
          (bY.functor.obj m).map ((bQ.functor.obj n).map (f ⊵ₗ x))
      rw [reassoc_of% he₂ m (n ⊴ᵣ f) x, ← Functor.map_comp, balancing_naturality_middle,
        Functor.map_comp, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (δᵣ (bP.functor.obj m) n (𝟙_ (FGModuleCat.{w} R₃)))).app x ≫
              (bX.balancing ((bP.functor.obj m).obj n) (𝟙_ (FGModuleCat.{w} R₃)) x).hom) ≫
          (e m n (𝟙_ (FGModuleCat.{w} R₃) ⊙ₗ x)).hom =
        (e m (n ⊙ᵣ 𝟙_ (FGModuleCat.{w} R₃)) x).hom ≫
          (bY.functor.obj m).map (bQ.balancing n (𝟙_ (FGModuleCat.{w} R₃)) x).hom
      rw [← cancel_mono ((bY.functor.obj m).map
        ((bQ.functor.obj n).map (λₗ[FGModuleCat.{w} R₃] x).hom))]
      simp only [Category.assoc]
      rw [← he₃, ← a.toFunctor.map_comp_assoc, Category.assoc, bX.triangle,
        ← NatTrans.comp_app, ← Functor.map_comp, rightLineator_unit, ← Functor.map_comp,
        bQ.triangle, ← he₂]
  · intro α m n x
    refine eq_of_natural_of_unit
      (Φ := (((MonoidalLeftAction.curriedAction (FGModuleCat.{w} R₁) M).flip.obj m ⋙
        bP.functor.flip.obj n) ⋙ bX.functor.flip.obj x) ⋙ a.toFunctor)
      (Ψ := (MonoidalLeftAction.curriedAction (FGModuleCat.{w} R₁) Y).flip.obj
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)))
      ((((hMl.2 m).comp (bP.isRightExactBilinear.2 n)).comp
        (bX.isRightExactBilinear.2 x)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x ≫
          δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
        δₗ a.toFunctor V ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
          (V ⊴ₗ (e m n x).hom))
      (fun V => (e (V ⊙ₗ m) n x).hom ≫
        δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V m) ?_ ?_ ?_ α
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V' m)).app x ≫
              δₗ (bX.functor.flip.obj x) V' ((bP.functor.obj m).obj n)) ≫
            δₗ a.toFunctor V' ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
              (V' ⊴ₗ (e m n x).hom) =
        (a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x ≫
            δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor V ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (V ⊴ₗ (e m n x).hom)) ≫
          (f ⊵ₗ (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
      have h1 : a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V' m)).app x) =
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) V m)).app x) ≫
            a.toFunctor.map ((bX.functor.map (f ⊵ₗ (bP.functor.obj m).obj n)).app x) := by
        rw [← a.toFunctor.map_comp, ← NatTrans.comp_app, ← Functor.map_comp,
          leftLineator_naturality_left, Functor.map_comp, NatTrans.comp_app,
          a.toFunctor.map_comp]
      have h2 : a.toFunctor.map ((bX.functor.map (f ⊵ₗ (bP.functor.obj m).obj n)).app x) ≫
          a.toFunctor.map (δₗ (bX.functor.flip.obj x) V' ((bP.functor.obj m).obj n)) =
          a.toFunctor.map (δₗ (bX.functor.flip.obj x) V ((bP.functor.obj m).obj n)) ≫
            a.toFunctor.map (f ⊵ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x) := by
        rw [← a.toFunctor.map_comp, leftLineator_naturality_left, a.toFunctor.map_comp]
      simp only [Functor.map_comp, Category.assoc]
      rw [reassoc_of% h1, reassoc_of% h2, δₗ_naturality_left_assoc,
        MonoidalLeftAction.action_exchange]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.map ((bP.functor.map (f ⊵ₗ m)).app n)).app x) ≫
          (e (V' ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V' m =
        ((e (V ⊙ₗ m) n x).hom ≫ δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) V m) ≫
          (f ⊵ₗ (bY.functor.obj m).obj ((bQ.functor.obj n).obj x))
      rw [reassoc_of% he₁ (f ⊵ₗ m) n x, leftLineator_naturality_left, Category.assoc]
    · change a.toFunctor.map
            ((bX.functor.map (δₗ (bP.functor.flip.obj n) (𝟙_ (FGModuleCat.{w} R₁)) m)).app x ≫
              δₗ (bX.functor.flip.obj x) (𝟙_ (FGModuleCat.{w} R₁)) ((bP.functor.obj m).obj n)) ≫
          δₗ a.toFunctor (𝟙_ (FGModuleCat.{w} R₁))
              ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
            (𝟙_ (FGModuleCat.{w} R₁) ⊴ₗ (e m n x).hom) =
        (e (𝟙_ (FGModuleCat.{w} R₁) ⊙ₗ m) n x).hom ≫
          δₗ (bY.functor.flip.obj ((bQ.functor.obj n).obj x)) (𝟙_ (FGModuleCat.{w} R₁)) m
      rw [← cancel_mono (λₗ[FGModuleCat.{w} R₁]
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom]
      simp only [Category.assoc]
      rw [← MonoidalLeftAction.actionUnitIso_hom_naturality, δₗ_unitality_hom_assoc,
        ← a.toFunctor.map_comp_assoc, Category.assoc, leftLineator_unit,
        ← NatTrans.comp_app, ← Functor.map_comp, leftLineator_unit, leftLineator_unit,
        ← he₁]
  · intro m n x d
    refine eq_of_natural_of_unit
      (Φ := ((MonoidalRightAction.curriedAction (FGModuleCat.{w} R₄) Z).flip.obj x ⋙
        bX.functor.obj ((bP.functor.obj m).obj n)) ⋙ a.toFunctor)
      (Ψ := (MonoidalRightAction.curriedAction (FGModuleCat.{w} R₄) Y).flip.obj
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x)))
      (((hZr.2 x).comp (bX.isRightExactBilinear.1 _)).comp a.isRightExactLinear)
      (fun V => a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V) ≫
        δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V ≫
          ((e m n x).hom ⊵ᵣ V))
      (fun V => (e m n (x ⊙ᵣ V)).hom ≫
        (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V) ?_ ?_ ?_ d
    · intro V V' f
      change a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (x ⊴ᵣ f)) ≫
          a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V') ≫
            δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V' ≫
              ((e m n x).hom ⊵ᵣ V') =
        (a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x V) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) V ≫
            ((e m n x).hom ⊵ᵣ V)) ≫
          ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⊴ᵣ f)
      rw [← a.toFunctor.map_comp_assoc, rightLineator_naturality_right,
        a.toFunctor.map_comp_assoc, δᵣ_naturality_right_assoc,
        MonoidalRightAction.action_exchange]
      simp only [Category.assoc]
    · intro V V' f
      change a.toFunctor.map ((bX.functor.obj ((bP.functor.obj m).obj n)).map (x ⊴ᵣ f)) ≫
          (e m n (x ⊙ᵣ V')).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V') ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V' =
        ((e m n (x ⊙ᵣ V)).hom ≫ (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x V) ≫
          δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) V) ≫
          ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x) ⊴ᵣ f)
      rw [reassoc_of% he₃ m n (x ⊴ᵣ f), ← Functor.map_comp_assoc,
        rightLineator_naturality_right, Functor.map_comp_assoc, Category.assoc,
        Category.assoc, rightLineator_naturality_right]
    · change a.toFunctor.map
            (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x (𝟙_ (FGModuleCat.{w} R₄))) ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)
              (𝟙_ (FGModuleCat.{w} R₄)) ≫
            ((e m n x).hom ⊵ᵣ 𝟙_ (FGModuleCat.{w} R₄)) =
        (e m n (x ⊙ᵣ 𝟙_ (FGModuleCat.{w} R₄))).hom ≫
          (bY.functor.obj m).map (δᵣ (bQ.functor.obj n) x (𝟙_ (FGModuleCat.{w} R₄))) ≫
            δᵣ (bY.functor.obj m) ((bQ.functor.obj n).obj x) (𝟙_ (FGModuleCat.{w} R₄))
      rw [← cancel_mono (ρᵣ[FGModuleCat.{w} R₄]
        ((bY.functor.obj m).obj ((bQ.functor.obj n).obj x))).hom]
      simp only [Category.assoc]
      rw [← MonoidalRightAction.actionUnitIso_hom_naturality, δᵣ_unitality_hom_assoc,
        ← a.toFunctor.map_comp_assoc, rightLineator_unit, rightLineator_unit,
        ← Functor.map_comp, rightLineator_unit, ← he₃]

end Associator

section Cells

variable (k : Type w) [Field k] {S : Type w} [CommRing S] [Algebra k S] [Module.Finite k S]
  [IsSemisimpleRing S] {W : Type w} [CommRing W] [Algebra k W] [Module.Finite k W]
  [IsSemisimpleRing W] {T : Type w} [CommRing T] [Algebra k T] [Module.Finite k T]
  [IsSemisimpleRing T]

/-- Between finite bimodule categories over the modules over commutative semisimple algebras
`S` and `T`, every natural transformation between 2-morphisms is a 3-morphism: it commutes
with the lineators. -/
theorem isBimoduleTransformation_of_commAlg
    {M N : FinBimodCat k (commAlg k S) (commAlg k T)} {f g : M ⟶ N}
    (η : f.toFunctor ⟶ g.toFunctor) :
    IsBimoduleTransformation (commAlg k S).carrier (commAlg k T).carrier η := by
  have : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  have : IsNoetherianRing T := IsNoetherianRing.of_finite k T
  let : MonoidalLeftAction (FGModuleCat.{w} S) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) M.carrier := M.rightAction
  let : MonoidalLeftAction (FGModuleCat.{w} S) N.carrier := N.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) N.carrier := N.rightAction
  let : f.toFunctor.LeftLinear (FGModuleCat.{w} S) := f.leftLinear
  let : f.toFunctor.RightLinear (FGModuleCat.{w} T) := f.rightLinear
  let : g.toFunctor.LeftLinear (FGModuleCat.{w} S) := g.leftLinear
  let : g.toFunctor.RightLinear (FGModuleCat.{w} T) := g.rightLinear
  exact isBimoduleTransformation_of_natTrans M.leftAction_bilinear M.rightAction_bilinear
    f.isRightExactLinear η

/-- Between finite bimodule categories over the modules over commutative semisimple algebras,
a natural isomorphism between the underlying functors of two 2-morphisms is an isomorphism
of 2-morphisms. -/
def isoOfNatIsoOfCommAlg {M N : FinBimodCat k (commAlg k S) (commAlg k T)} {f g : M ⟶ N}
    (e : f.toFunctor ≅ g.toFunctor) : f ≅ g where
  hom := ⟨e.hom, isBimoduleTransformation_of_commAlg k e.hom⟩
  inv := ⟨e.inv, isBimoduleTransformation_of_commAlg k e.inv⟩
  hom_inv_id := BimoduleFunctor.hom_ext e.hom_inv_id
  inv_hom_id := BimoduleFunctor.hom_ext e.inv_hom_id

/-- Between finite bimodule categories over the modules over commutative semisimple algebras
`S`, `W` and `T`, a 2-morphism `H` is induced by the 2-morphisms `F` and `G`, with respect
to presentations `c` and `c'` of composites, as soon as there are isomorphisms
`H (m ⊠ n) ≅ F m ⊠ G n` natural in `m` and `n`: the compatibility with the balancings and
the lineators is automatic. -/
theorem isInduced_of_commAlg {M M' : FinBimodCat k (commAlg k S) (commAlg k W)}
    {N N' : FinBimodCat k (commAlg k W) (commAlg k T)}
    {P P' : FinBimodCat k (commAlg k S) (commAlg k T)}
    (c : FinBimodCat.Composite M N P) (c' : FinBimodCat.Composite M' N' P') (F : M ⟶ M')
    (G : N ⟶ N') (H : P ⟶ P')
    (e : ∀ (m : M.carrier) (n : N.carrier),
      H.toFunctor.obj ((c.functor.functor.obj m).obj n) ≅
        (c'.functor.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n))
    (he : ∀ {m m' : M.carrier} {n n' : N.carrier} (f : m ⟶ m') (g : n ⟶ n'),
      H.toFunctor.map ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map g) ≫
          (e m' n').hom =
        (e m n).hom ≫ (c'.functor.functor.map (F.toFunctor.map f)).app (G.toFunctor.obj n) ≫
          (c'.functor.functor.obj (F.toFunctor.obj m')).map (G.toFunctor.map g)) :
    c.IsInduced c' F G H := by
  have : IsNoetherianRing S := IsNoetherianRing.of_finite k S
  have : IsNoetherianRing W := IsNoetherianRing.of_finite k W
  have : IsNoetherianRing T := IsNoetherianRing.of_finite k T
  let : MonoidalLeftAction (FGModuleCat.{w} S) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} W) M.carrier := M.rightAction
  let : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} W) M.carrier := M.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} W) N.carrier := N.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) N.carrier := N.rightAction
  let : BimoduleCategory (FGModuleCat.{w} W) (FGModuleCat.{w} T) N.carrier := N.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} S) P.carrier := P.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) P.carrier := P.rightAction
  let : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) P.carrier := P.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} S) M'.carrier := M'.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} W) M'.carrier := M'.rightAction
  let : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} W) M'.carrier := M'.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} W) N'.carrier := N'.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) N'.carrier := N'.rightAction
  let : BimoduleCategory (FGModuleCat.{w} W) (FGModuleCat.{w} T) N'.carrier := N'.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} S) P'.carrier := P'.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} T) P'.carrier := P'.rightAction
  let : BimoduleCategory (FGModuleCat.{w} S) (FGModuleCat.{w} T) P'.carrier := P'.bimodule
  let : ∀ n : N.carrier,
      Functor.LeftLinear (c.functor.functor.flip.obj n) (FGModuleCat.{w} S) :=
    c.leftLinear
  let : ∀ m : M.carrier, Functor.RightLinear (c.functor.functor.obj m) (FGModuleCat.{w} T) :=
    c.rightLinear
  let : ∀ n : N'.carrier,
      Functor.LeftLinear (c'.functor.functor.flip.obj n) (FGModuleCat.{w} S) :=
    c'.leftLinear
  let : ∀ m : M'.carrier,
      Functor.RightLinear (c'.functor.functor.obj m) (FGModuleCat.{w} T) :=
    c'.rightLinear
  exact isInducedFunctor_of_natIso M.leftAction_bilinear M.rightAction_bilinear
    N.rightAction_bilinear c.functor c'.functor F G H e he

end Cells

section AssociatorCells

variable (k : Type w) [Field k]
  {R₁ : Type w} [CommRing R₁] [Algebra k R₁] [Module.Finite k R₁] [IsSemisimpleRing R₁]
  {R₂ : Type w} [CommRing R₂] [Algebra k R₂] [Module.Finite k R₂] [IsSemisimpleRing R₂]
  {R₃ : Type w} [CommRing R₃] [Algebra k R₃] [Module.Finite k R₃] [IsSemisimpleRing R₃]
  {R₄ : Type w} [CommRing R₄] [Algebra k R₄] [Module.Finite k R₄] [IsSemisimpleRing R₄]

/-- Between finite bimodule categories over the modules over commutative semisimple algebras
`R₁`, `R₂`, `R₃` and `R₄`, a 2-morphism `a` from `(M ⊠ N) ⊠ K` to `M ⊠ (N ⊠ K)` is the
associativity equivalence of the four presentations of composites as soon as there are
isomorphisms `a ((m ⊠ n) ⊠ x) ≅ m ⊠ (n ⊠ x)` natural in `m`, `n` and `x`: the compatibility
with the balancings and the lineators is automatic. -/
theorem isAssociator_of_commAlg {M : FinBimodCat k (commAlg k R₁) (commAlg k R₂)}
    {N : FinBimodCat k (commAlg k R₂) (commAlg k R₃)}
    {K : FinBimodCat k (commAlg k R₃) (commAlg k R₄)}
    {P : FinBimodCat k (commAlg k R₁) (commAlg k R₃)}
    {Q : FinBimodCat k (commAlg k R₂) (commAlg k R₄)}
    {X Y : FinBimodCat k (commAlg k R₁) (commAlg k R₄)}
    (cP : FinBimodCat.Composite M N P) (cX : FinBimodCat.Composite P K X)
    (cQ : FinBimodCat.Composite N K Q) (cY : FinBimodCat.Composite M Q Y) (a : X ⟶ Y)
    (e : ∀ (m : M.carrier) (n : N.carrier) (x : K.carrier),
      a.toFunctor.obj ((cX.functor.functor.obj ((cP.functor.functor.obj m).obj n)).obj x) ≅
        (cY.functor.functor.obj m).obj ((cQ.functor.functor.obj n).obj x))
    (he : ∀ {m m' : M.carrier} {n n' : N.carrier} {x x' : K.carrier} (f : m ⟶ m')
      (g : n ⟶ n') (h : x ⟶ x'),
      a.toFunctor.map ((cX.functor.functor.map ((cP.functor.functor.map f).app n ≫
            (cP.functor.functor.obj m').map g)).app x ≫
          (cX.functor.functor.obj ((cP.functor.functor.obj m').obj n')).map h) ≫
          (e m' n' x').hom =
        (e m n x).hom ≫ (cY.functor.functor.map f).app ((cQ.functor.functor.obj n).obj x) ≫
          (cY.functor.functor.obj m').map
            ((cQ.functor.functor.map g).app x ≫ (cQ.functor.functor.obj n').map h)) :
    FinBimodCat.Composite.IsAssociator cP cX cQ cY a := by
  have : IsNoetherianRing R₁ := IsNoetherianRing.of_finite k R₁
  have : IsNoetherianRing R₂ := IsNoetherianRing.of_finite k R₂
  have : IsNoetherianRing R₃ := IsNoetherianRing.of_finite k R₃
  have : IsNoetherianRing R₄ := IsNoetherianRing.of_finite k R₄
  let : MonoidalLeftAction (FGModuleCat.{w} R₁) M.carrier := M.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₂) M.carrier := M.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₂) M.carrier := M.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₂) N.carrier := N.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₃) N.carrier := N.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₂) (FGModuleCat.{w} R₃) N.carrier := N.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₃) K.carrier := K.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₄) K.carrier := K.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₃) (FGModuleCat.{w} R₄) K.carrier := K.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₁) P.carrier := P.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₃) P.carrier := P.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₃) P.carrier := P.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₂) Q.carrier := Q.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₄) Q.carrier := Q.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₂) (FGModuleCat.{w} R₄) Q.carrier := Q.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₁) X.carrier := X.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₄) X.carrier := X.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄) X.carrier := X.bimodule
  let : MonoidalLeftAction (FGModuleCat.{w} R₁) Y.carrier := Y.leftAction
  let : MonoidalRightAction (FGModuleCat.{w} R₄) Y.carrier := Y.rightAction
  let : BimoduleCategory (FGModuleCat.{w} R₁) (FGModuleCat.{w} R₄) Y.carrier := Y.bimodule
  let : ∀ n : N.carrier, Functor.LeftLinear (cP.functor.functor.flip.obj n)
    (FGModuleCat.{w} R₁) := cP.leftLinear
  let : ∀ m : M.carrier, Functor.RightLinear (cP.functor.functor.obj m)
    (FGModuleCat.{w} R₃) := cP.rightLinear
  let : ∀ x : K.carrier, Functor.LeftLinear (cX.functor.functor.flip.obj x)
    (FGModuleCat.{w} R₁) := cX.leftLinear
  let : ∀ p : P.carrier, Functor.RightLinear (cX.functor.functor.obj p)
    (FGModuleCat.{w} R₄) := cX.rightLinear
  let : ∀ x : K.carrier, Functor.LeftLinear (cQ.functor.functor.flip.obj x)
    (FGModuleCat.{w} R₂) := cQ.leftLinear
  let : ∀ n : N.carrier, Functor.RightLinear (cQ.functor.functor.obj n)
    (FGModuleCat.{w} R₄) := cQ.rightLinear
  let : ∀ q : Q.carrier, Functor.LeftLinear (cY.functor.functor.flip.obj q)
    (FGModuleCat.{w} R₁) := cY.leftLinear
  let : ∀ m : M.carrier, Functor.RightLinear (cY.functor.functor.obj m)
    (FGModuleCat.{w} R₄) := cY.rightLinear
  exact isAssociator_of_natIso M.leftAction_bilinear M.rightAction_bilinear
    N.rightAction_bilinear K.rightAction_bilinear cP.functor cX.functor cQ.functor
    cY.functor a e he cP.isBimoduleBalanced cX.isBimoduleBalanced cQ.isBimoduleBalanced
    cY.isBimoduleBalanced

end AssociatorCells

end TensorCat.CommModules
