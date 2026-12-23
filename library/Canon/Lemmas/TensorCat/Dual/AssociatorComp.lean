/-
An associator followed by a functor induced by the identity and a comparison functor.
-/
import Canon.Lemmas.PrTensor.BalancedComparison
import Canon.Lemmas.TensorCat.Dual.AssociatorIso
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Composing an associator with an induced functor

Let `a : X → Y` be a bimodule functor with isomorphisms
`e m n x : a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` of associator type
(`TensorCat.IsAssociatorIso`). Let `G : Q → Q'` be a bimodule functor with a comparison
`eG n x : G (bQ (n, x)) ≅ bQ' (n, x)` to a second balanced functor `bQ'`, compatible with the
balancings and with the lineators, and let `h : Y → Y'` be induced by the identity of `M` and
by `G`, through isomorphisms `e₂ m q : h (bY (m, q)) ≅ bY' (m, G q)`.

* `TensorCat.IsAssociatorIso.comp`: the composite `X → Y → Y'` is of associator type for `bP`,
  `bX`, `bQ'`, `bY'`, with the isomorphisms `h (e m n x) ≫ e₂ m (bQ (n, x)) ≫ bY' (m, eG n x)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

open PrTensorLemmas (IsBalancedComparison)

universe u

variable {k : Type u} [Field k]
variable {A B C D : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} B]
  [MonoidalCategory B] [Category.{u} C] [MonoidalCategory C] [Category.{u} D]
  [MonoidalCategory D]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {K : Type (u + 1)} [Category.{u} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K] [BimoduleCategory C D K]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q] [BimoduleCategory B D Q]
variable {X : Type (u + 1)} [Category.{u} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type (u + 1)} [Category.{u} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

variable {bP : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
  {bX : BalancedFunctor k C P K X}
  [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
  [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
  {bQ : BalancedFunctor k C N K Q}
  [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
  {bY : BalancedFunctor k B M Q Y}
  [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]

variable {Q' : Type (u + 1)} [Category.{u} Q'] [Preadditive Q'] [Linear k Q']
  [MonoidalLeftAction B Q'] [MonoidalRightAction D Q'] [BimoduleCategory B D Q']
variable {Y' : Type (u + 1)} [Category.{u} Y'] [Preadditive Y'] [Linear k Y']
  [MonoidalLeftAction A Y'] [MonoidalRightAction D Y'] [BimoduleCategory A D Y']
variable {bQ' : BalancedFunctor k C N K Q'}
  [∀ x : K, Functor.LeftLinear (bQ'.functor.flip.obj x) B]
  [∀ n : N, Functor.RightLinear (bQ'.functor.obj n) D]
  {bY' : BalancedFunctor k B M Q' Y'}
  [∀ q : Q', Functor.LeftLinear (bY'.functor.flip.obj q) A]
  [∀ m : M, Functor.RightLinear (bY'.functor.obj m) D]

omit [BimoduleCategory B C N] [BimoduleCategory C D K] [BimoduleCategory A C P] in
/-- **An associator followed by an induced functor is of associator type.** Let the
isomorphisms `e m n x : a (bX (bP (m, n), x)) ≅ bY (m, bQ (n, x))` exhibit the bimodule functor
`a` as an associator, let `G : Q → Q'` be a bimodule functor with isomorphisms
`eG n x : G (bQ (n, x)) ≅ bQ' (n, x)` that are natural, take the balancing of `bQ` to that of
`bQ'` and take the left and right lineators of `bQ` and `G` to those of `bQ'`, and let the
isomorphisms `e₂ m q : h (bY (m, q)) ≅ bY' (m, G q)` exhibit the bimodule functor `h` as
induced by the identity of `M` and by `G`. Then the isomorphisms
`h (e m n x) ≫ e₂ m (bQ (n, x)) ≫ bY' (m, eG n x)` exhibit the composite of `a` and `h` as an
associator for `bP`, `bX`, `bQ'` and `bY'`. -/
theorem IsAssociatorIso.comp {a : BimoduleFunctor k A D X Y}
    {e : ∀ (m : M) (n : N) (x : K),
      a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≅
        (bY.functor.obj m).obj ((bQ.functor.obj n).obj x)}
    (he : IsAssociatorIso bP bX bQ bY a e) (hbY' : bY'.IsBimoduleBalanced A D)
    {G : BimoduleFunctor k B D Q Q'}
    {eG : ∀ (n : N) (x : K),
      G.toFunctor.obj ((bQ.functor.obj n).obj x) ≅ (bQ'.functor.obj n).obj x}
    (hG : IsBalancedComparison bQ bQ' G.toFunctor eG)
    (hGl : ∀ (β : B) (n : N) (x : K),
      G.toFunctor.map (δₗ (bQ.functor.flip.obj x) β n) ≫
          δₗ G.toFunctor β ((bQ.functor.obj n).obj x) ≫ (β ⊴ₗ (eG n x).hom) =
        (eG (β ⊙ₗ n) x).hom ≫ δₗ (bQ'.functor.flip.obj x) β n)
    (hGr : ∀ (n : N) (x : K) (d : D),
      G.toFunctor.map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ G.toFunctor ((bQ.functor.obj n).obj x) d ≫ ((eG n x).hom ⊵ᵣ d) =
        (eG n (x ⊙ᵣ d)).hom ≫ δᵣ (bQ'.functor.obj n) x d)
    {h : BimoduleFunctor k A D Y Y'}
    {e₂ : ∀ (m : M) (q : Q),
      h.toFunctor.obj ((bY.functor.obj m).obj q) ≅
        (bY'.functor.obj ((BimoduleFunctor.id k A B M).toFunctor.obj m)).obj
          (G.toFunctor.obj q)}
    (he₂ : IsInducedFunctorIso bY bY' (BimoduleFunctor.id k A B M) G h e₂) :
    IsAssociatorIso bP bX bQ' bY' (a.comp h)
      (fun m n x => h.toFunctor.mapIso (e m n x) ≪≫ e₂ m ((bQ.functor.obj n).obj x) ≪≫
        (bY'.functor.obj m).mapIso (eG n x)) := by
  obtain ⟨hnat, hB, hC, hl, hr⟩ := he
  obtain ⟨εnat, εbal, εl, εr⟩ := he₂
  obtain ⟨hG1, hG2, hG3⟩ := hG
  let ε : ∀ (m : M) (q : Q), h.toFunctor.obj ((bY.functor.obj m).obj q) ≅
      (bY'.functor.obj m).obj (G.toFunctor.obj q) := e₂
  have εnat' : ∀ {m m' : M} {q q' : Q} (f : m ⟶ m') (g : q ⟶ q'),
      h.toFunctor.map ((bY.functor.map f).app q ≫ (bY.functor.obj m').map g) ≫
          (ε m' q').hom =
        (ε m q).hom ≫ (bY'.functor.map f).app (G.toFunctor.obj q) ≫
          (bY'.functor.obj m').map (G.toFunctor.map g) :=
    fun f g => εnat f g
  have εq : ∀ (m : M) {q q' : Q} (g : q ⟶ q'),
      h.toFunctor.map ((bY.functor.obj m).map g) ≫ (ε m q').hom =
        (ε m q).hom ≫ (bY'.functor.obj m).map (G.toFunctor.map g) := by
    intro m q q' g
    simpa using εnat' (𝟙 m) g
  have εbal' : ∀ (m : M) (β : B) (q : Q),
      h.toFunctor.map (bY.balancing m β q).hom ≫ (ε m (β ⊙ₗ q)).hom ≫
          (bY'.functor.obj m).map (δₗ G.toFunctor β q) =
        (ε (m ⊙ᵣ β) q).hom ≫ (bY'.balancing m β (G.toFunctor.obj q)).hom := by
    intro m β q
    have h := εbal m β q
    simp only [BimoduleFunctor.δᵣ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  have εl' : ∀ (α : A) (m : M) (q : Q),
      h.toFunctor.map (δₗ (bY.functor.flip.obj q) α m) ≫
          δₗ h.toFunctor α ((bY.functor.obj m).obj q) ≫ (α ⊴ₗ (ε m q).hom) =
        (ε (α ⊙ₗ m) q).hom ≫ δₗ (bY'.functor.flip.obj (G.toFunctor.obj q)) α m := by
    intro α m q
    have h := εl α m q
    simp only [BimoduleFunctor.δₗ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  have εr' : ∀ (m : M) (q : Q) (d : D),
      h.toFunctor.map (δᵣ (bY.functor.obj m) q d) ≫
          δᵣ h.toFunctor ((bY.functor.obj m).obj q) d ≫ ((ε m q).hom ⊵ᵣ d) =
        (ε m (q ⊙ᵣ d)).hom ≫ (bY'.functor.obj m).map (δᵣ G.toFunctor q d) ≫
          δᵣ (bY'.functor.obj m) (G.toFunctor.obj q) d :=
    fun m q d => εr m q d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g hh
    change h.toFunctor.map (a.toFunctor.map
          ((bX.functor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map hh)) ≫
        h.toFunctor.map (e m' n' x').hom ≫ (ε m' ((bQ.functor.obj n').obj x')).hom ≫
          (bY'.functor.obj m').map (eG n' x').hom =
      (h.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom ≫
          (bY'.functor.obj m).map (eG n x).hom) ≫
        (bY'.functor.map f).app ((bQ'.functor.obj n).obj x) ≫
          (bY'.functor.obj m').map ((bQ'.functor.map g).app x ≫ (bQ'.functor.obj n').map hh)
    have h1 : G.toFunctor.map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map hh) ≫
        (eG n' x').hom =
        (eG n x).hom ≫ (bQ'.functor.map g).app x ≫ (bQ'.functor.obj n').map hh := by
      rw [G.toFunctor.map_comp, Category.assoc, hG2 n' hh, reassoc_of% hG1 g x]
    rw [← h.toFunctor.map_comp_assoc, hnat f g hh, h.toFunctor.map_comp, Category.assoc,
      reassoc_of% εnat' f, ← (bY'.functor.obj m').map_comp, h1, (bY'.functor.obj m').map_comp,
      ← (bY'.functor.map f).naturality_assoc, Category.assoc, Category.assoc]
  · intro m β n x
    change h.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (bP.balancing m β n).hom).app x)) ≫
        (h.toFunctor.map (e m (β ⊙ₗ n) x).hom ≫
          (ε m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom ≫
            (bY'.functor.obj m).map (eG (β ⊙ₗ n) x).hom) ≫
          (bY'.functor.obj m).map (δₗ (bQ'.functor.flip.obj x) β n) =
      (h.toFunctor.map (e (m ⊙ᵣ β) n x).hom ≫ (ε (m ⊙ᵣ β) ((bQ.functor.obj n).obj x)).hom ≫
          (bY'.functor.obj (m ⊙ᵣ β)).map (eG n x).hom) ≫
        (bY'.balancing m β ((bQ'.functor.obj n).obj x)).hom
    have h1 : (bY'.functor.obj m).map (eG (β ⊙ₗ n) x).hom ≫
        (bY'.functor.obj m).map (δₗ (bQ'.functor.flip.obj x) β n) =
        (bY'.functor.obj m).map (G.toFunctor.map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (bY'.functor.obj m).map (δₗ G.toFunctor β ((bQ.functor.obj n).obj x)) ≫
            (bY'.functor.obj m).map (β ⊴ₗ (eG n x).hom) := by
      rw [← Functor.map_comp, ← hGl β n x, Functor.map_comp, Functor.map_comp]
    have h2 : (ε m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom ≫
        (bY'.functor.obj m).map (G.toFunctor.map (δₗ (bQ.functor.flip.obj x) β n)) =
        h.toFunctor.map ((bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (ε m (β ⊙ₗ (bQ.functor.obj n).obj x)).hom :=
      (εq m (δₗ (bQ.functor.flip.obj x) β n)).symm
    have h3 : (bY'.balancing m β (G.toFunctor.obj ((bQ.functor.obj n).obj x))).hom ≫
        (bY'.functor.obj m).map (β ⊴ₗ (eG n x).hom) =
        (bY'.functor.obj (m ⊙ᵣ β)).map (eG n x).hom ≫
          (bY'.balancing m β ((bQ'.functor.obj n).obj x)).hom := by
      simpa using (bY'.balancing_naturality (𝟙 m) (𝟙 β) (eG n x).hom).symm
    simp only [Category.assoc]
    rw [h1, reassoc_of% h2, ← h.toFunctor.map_comp_assoc, ← h.toFunctor.map_comp_assoc,
      Category.assoc, hB m β n x, h.toFunctor.map_comp, Category.assoc,
      reassoc_of% εbal' m β, h3]
  · intro m n γ x
    change h.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)) ≫
        h.toFunctor.map (e m n (γ ⊙ₗ x)).hom ≫ (ε m ((bQ.functor.obj n).obj (γ ⊙ₗ x))).hom ≫
          (bY'.functor.obj m).map (eG n (γ ⊙ₗ x)).hom =
      (h.toFunctor.map (e m (n ⊙ᵣ γ) x).hom ≫ (ε m ((bQ.functor.obj (n ⊙ᵣ γ)).obj x)).hom ≫
          (bY'.functor.obj m).map (eG (n ⊙ᵣ γ) x).hom) ≫
        (bY'.functor.obj m).map (bQ'.balancing n γ x).hom
    rw [← h.toFunctor.map_comp_assoc, hC m n γ x, h.toFunctor.map_comp, Category.assoc,
      reassoc_of% εq m, ← (bY'.functor.obj m).map_comp, hG3 n γ x,
      (bY'.functor.obj m).map_comp, Category.assoc, Category.assoc]
  · intro α m n x
    change h.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))) ≫
        (h.toFunctor.map (δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ h.toFunctor α
            (a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))) ≫
          (α ⊴ₗ (h.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom ≫
            (bY'.functor.obj m).map (eG n x).hom)) =
      (h.toFunctor.map (e (α ⊙ₗ m) n x).hom ≫ (ε (α ⊙ₗ m) ((bQ.functor.obj n).obj x)).hom ≫
          (bY'.functor.obj (α ⊙ₗ m)).map (eG n x).hom) ≫
        δₗ (bY'.functor.flip.obj ((bQ'.functor.obj n).obj x)) α m
    have h1 := δₗ_naturality_right h.toFunctor α (e m n x).hom
    have h4 : δₗ (bY'.functor.flip.obj (G.toFunctor.obj ((bQ.functor.obj n).obj x))) α m ≫
        (α ⊴ₗ (bY'.functor.obj m).map (eG n x).hom) =
        (bY'.functor.obj (α ⊙ₗ m)).map (eG n x).hom ≫
          δₗ (bY'.functor.flip.obj ((bQ'.functor.obj n).obj x)) α m :=
      (hbY'.1 α m (eG n x).hom).symm
    simp only [Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [← reassoc_of% h1, ← h.toFunctor.map_comp_assoc, ← h.toFunctor.map_comp_assoc,
      Category.assoc, hl α m n x, h.toFunctor.map_comp, Category.assoc,
      reassoc_of% εl' α m, h4]
  · intro m n x d
    change h.toFunctor.map (a.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)) ≫
        (h.toFunctor.map (δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d) ≫
          δᵣ h.toFunctor
            (a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) d) ≫
          ((h.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom ≫
            (bY'.functor.obj m).map (eG n x).hom) ⊵ᵣ d) =
      (h.toFunctor.map (e m n (x ⊙ᵣ d)).hom ≫ (ε m ((bQ.functor.obj n).obj (x ⊙ᵣ d))).hom ≫
          (bY'.functor.obj m).map (eG n (x ⊙ᵣ d)).hom) ≫
        (bY'.functor.obj m).map (δᵣ (bQ'.functor.obj n) x d) ≫
          δᵣ (bY'.functor.obj m) ((bQ'.functor.obj n).obj x) d
    have h1 := δᵣ_naturality_left h.toFunctor (e m n x).hom d
    have h5 := δᵣ_naturality_left (bY'.functor.obj m) (eG n x).hom d
    have h6 : (bY'.functor.obj m).map (eG n (x ⊙ᵣ d)).hom ≫
        (bY'.functor.obj m).map (δᵣ (bQ'.functor.obj n) x d) =
        (bY'.functor.obj m).map (G.toFunctor.map (δᵣ (bQ.functor.obj n) x d)) ≫
          (bY'.functor.obj m).map (δᵣ G.toFunctor ((bQ.functor.obj n).obj x) d) ≫
            (bY'.functor.obj m).map ((eG n x).hom ⊵ᵣ d) := by
      rw [← Functor.map_comp, ← hGr n x d, Functor.map_comp, Functor.map_comp]
    simp only [Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [← reassoc_of% h1, ← h.toFunctor.map_comp_assoc, ← h.toFunctor.map_comp_assoc,
      Category.assoc, hr m n x d, h.toFunctor.map_comp, h.toFunctor.map_comp, Category.assoc,
      Category.assoc, reassoc_of% εr' m, reassoc_of% εq m, reassoc_of% h6, h5]

end TensorCat
