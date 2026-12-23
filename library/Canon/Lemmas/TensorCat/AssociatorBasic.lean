/-
First properties of the associator of the composition of bimodule categories: invariance
under isomorphism and composition with induced functors.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleAssociator
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Invariance and composition of associators

* `TensorCat.IsAssociator.of_iso`: a bimodule functor isomorphic to an associator is an
  associator. With `TensorCat.IsAssociator.nonempty_iso` this says that, for universal
  `bP` and `bX`, the associators form exactly one isomorphism class of bimodule functors.
* `TensorCat.IsAssociator.comp_isInducedFunctor`: an associator followed by a bimodule
  functor induced by identity functors is an associator for the new target.
* `TensorCat.isAssociator_of_isZero`: into a bimodule category all of whose objects are zero
  objects, every bimodule functor is an associator.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Associator

variable {k : Type w} [Field k]
variable {A B C D : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C] [Category.{v} D]
  [MonoidalCategory D]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N]
variable {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K]
  [MonoidalLeftAction C K] [MonoidalRightAction D K]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
  [MonoidalLeftAction B Q] [MonoidalRightAction D Q]
variable {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X]
  [MonoidalLeftAction A X] [MonoidalRightAction D X] [BimoduleCategory A D X]
variable {Y : Type u} [Category.{v} Y] [Preadditive Y] [Linear k Y]
  [MonoidalLeftAction A Y] [MonoidalRightAction D Y] [BimoduleCategory A D Y]

/-- A bimodule functor that is isomorphic, as a bimodule functor, to an associator is an
associator for the same balanced functors. -/
theorem IsAssociator.of_iso [BimoduleCategory A B M] [BimoduleCategory B C N]
    [BimoduleCategory C D K] [BimoduleCategory A C P] [BimoduleCategory B D Q]
    {bP : BalancedFunctor k B M N P}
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
    {a a' : BimoduleFunctor k A D X Y} (η : a ≅ a') (h : IsAssociator bP bX bQ bY a) :
    IsAssociator bP bX bQ bY a' := by
  obtain ⟨hbP, hbX, hbQ, hbY, e, hnat, hB, hC, hl, hr⟩ := h
  let ι : ∀ ξ : X, a'.toFunctor.obj ξ ≅ a.toFunctor.obj ξ := fun ξ =>
    { hom := η.inv.1.app ξ
      inv := η.hom.1.app ξ
      hom_inv_id := congrArg (fun t : a' ⟶ a' => t.1.app ξ) η.inv_hom_id
      inv_hom_id := congrArg (fun t : a ⟶ a => t.1.app ξ) η.hom_inv_id }
  have hι : ∀ {ξ ξ' : X} (f : ξ ⟶ ξ'),
      a'.toFunctor.map f ≫ (ι ξ').hom = (ι ξ).hom ≫ a.toFunctor.map f :=
    fun f => η.inv.1.naturality f
  refine ⟨hbP, hbX, hbQ, hbY, fun m n x => ι _ ≪≫ e m n x, ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g h
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hι, hnat f g h]
  · intro m β n x
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hι, hB m β n x]
  · intro m n γ x
    simp only [Iso.trans_hom, Category.assoc]
    rw [reassoc_of% hι, hC m n γ x]
  · intro α m n x
    have h1 : δₗ a'.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) ≫
        α ⊴ₗ (ι ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom =
        (ι (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom ≫
          δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) :=
      η.inv.2.1 α _
    have h2 : a'.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
          δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) ≫
        (ι (α ⊙ₗ (bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom =
        (ι ((bX.functor.obj ((bP.functor.obj (α ⊙ₗ m)).obj n)).obj x)).hom ≫
          a.toFunctor.map ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n)) :=
      hι _
    simp only [Iso.trans_hom, Category.assoc, MonoidalLeftAction.actionHomRight_comp]
    rw [reassoc_of% h1, reassoc_of% h2, hl α m n x]
  · intro m n x d
    have h1 : δᵣ a'.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d ≫
        ((ι ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)).hom ⊵ᵣ d) =
        (ι ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x ⊙ᵣ d)).hom ≫
          δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d :=
      η.inv.2.2 _ d
    have h2 : a'.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) ≫
        (ι ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x ⊙ᵣ d)).hom =
        (ι ((bX.functor.obj ((bP.functor.obj m).obj n)).obj (x ⊙ᵣ d))).hom ≫
          a.toFunctor.map (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d) :=
      hι _
    simp only [Iso.trans_hom, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
    rw [reassoc_of% h1, reassoc_of% h2, hr m n x d]

variable {Y' : Type u} [Category.{v} Y'] [Preadditive Y'] [Linear k Y']
  [MonoidalLeftAction A Y'] [MonoidalRightAction D Y'] [BimoduleCategory A D Y']

/-- An associator followed by a bimodule functor induced by identity functors is an
associator: if `a : X → Y` is an associator for `bP`, `bX`, `bQ`, `bY` and `H : Y → Y'` is
induced by the identity functors of `M` and `Q`, with respect to `bY` and a second balanced
functor `bY' : M × Q → Y'`, then the composite `X → Y → Y'` is an associator for `bP`, `bX`,
`bQ`, `bY'`. -/
theorem IsAssociator.comp_isInducedFunctor [BimoduleCategory A B M] [BimoduleCategory B C N]
    [BimoduleCategory C D K] [BimoduleCategory A C P] [BimoduleCategory B D Q]
    {bP : BalancedFunctor k B M N P}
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
    {bY' : BalancedFunctor k B M Q Y'}
    [∀ q : Q, Functor.LeftLinear (bY'.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY'.functor.obj m) D]
    {a : BimoduleFunctor k A D X Y} {H : BimoduleFunctor k A D Y Y'}
    (h : IsAssociator bP bX bQ bY a)
    (hH : IsInducedFunctor bY bY' (BimoduleFunctor.id k A B M) (BimoduleFunctor.id k B D Q) H)
    (hbY' : bY'.IsBimoduleBalanced A D) : IsAssociator bP bX bQ bY' (a.comp H) := by
  obtain ⟨hbP, hbX, hbQ, hbY, e, hnat, hB, hC, hl, hr⟩ := h
  obtain ⟨ε₀, εnat, εbal, εl, εr⟩ := hH
  let ε : ∀ (m : M) (q : Q),
      H.toFunctor.obj ((bY.functor.obj m).obj q) ≅ (bY'.functor.obj m).obj q := ε₀
  have εnat' : ∀ {m m' : M} {q q' : Q} (f : m ⟶ m') (g : q ⟶ q'),
      H.toFunctor.map ((bY.functor.map f).app q ≫ (bY.functor.obj m').map g) ≫ (ε m' q').hom =
        (ε m q).hom ≫ (bY'.functor.map f).app q ≫ (bY'.functor.obj m').map g :=
    fun f g => εnat f g
  have εq : ∀ (m : M) {q q' : Q} (g : q ⟶ q'),
      H.toFunctor.map ((bY.functor.obj m).map g) ≫ (ε m q').hom =
        (ε m q).hom ≫ (bY'.functor.obj m).map g := by
    intro m q q' g
    simpa using εnat' (𝟙 m) g
  have εbal' : ∀ (m : M) (β : B) (q : Q),
      H.toFunctor.map (bY.balancing m β q).hom ≫ (ε m (β ⊙ₗ q)).hom =
        (ε (m ⊙ᵣ β) q).hom ≫ (bY'.balancing m β q).hom := by
    intro m β q
    have h := εbal m β q
    simp only [BimoduleFunctor.δₗ_id, BimoduleFunctor.δᵣ_id, BimoduleFunctor.id_obj,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h
    exact h
  have εl' : ∀ (α : A) (m : M) (q : Q),
      H.toFunctor.map (δₗ (bY.functor.flip.obj q) α m) ≫
          δₗ H.toFunctor α ((bY.functor.obj m).obj q) ≫ (α ⊴ₗ (ε m q).hom) =
        (ε (α ⊙ₗ m) q).hom ≫ δₗ (bY'.functor.flip.obj q) α m := by
    intro α m q
    have h := εl α m q
    simp only [BimoduleFunctor.δₗ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      NatTrans.id_app, Category.id_comp] at h
    exact h
  have εr' : ∀ (m : M) (q : Q) (d : D),
      H.toFunctor.map (δᵣ (bY.functor.obj m) q d) ≫
          δᵣ H.toFunctor ((bY.functor.obj m).obj q) d ≫ ((ε m q).hom ⊵ᵣ d) =
        (ε m (q ⊙ᵣ d)).hom ≫ δᵣ (bY'.functor.obj m) q d := by
    intro m q d
    have h := εr m q d
    simp only [BimoduleFunctor.δᵣ_id, BimoduleFunctor.id_obj, CategoryTheory.Functor.map_id,
      Category.id_comp] at h
    exact h
  refine ⟨hbP, hbX, hbQ, hbY',
    fun m n x => (H.toFunctor.mapIso (e m n x) ≪≫ ε m ((bQ.functor.obj n).obj x) :
    H.toFunctor.obj (a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≅
      (bY'.functor.obj m).obj ((bQ.functor.obj n).obj x)), ?_, ?_, ?_, ?_, ?_⟩
  · intro m m' n n' x x' f g h
    change H.toFunctor.map (a.toFunctor.map
          ((bX.functor.map ((bP.functor.map f).app n ≫ (bP.functor.obj m').map g)).app x ≫
            (bX.functor.obj ((bP.functor.obj m').obj n')).map h)) ≫
        H.toFunctor.map (e m' n' x').hom ≫ (ε m' ((bQ.functor.obj n').obj x')).hom =
      (H.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom) ≫
        (bY'.functor.map f).app ((bQ.functor.obj n).obj x) ≫
          (bY'.functor.obj m').map ((bQ.functor.map g).app x ≫ (bQ.functor.obj n').map h)
    rw [← H.toFunctor.map_comp_assoc, hnat f g h, H.toFunctor.map_comp, Category.assoc,
      εnat' f _, Category.assoc]
  · intro m β n x
    change H.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (bP.balancing m β n).hom).app x)) ≫
        (H.toFunctor.map (e m (β ⊙ₗ n) x).hom ≫
          (ε m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom) ≫
            (bY'.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
      (H.toFunctor.map (e (m ⊙ᵣ β) n x).hom ≫ (ε (m ⊙ᵣ β) ((bQ.functor.obj n).obj x)).hom) ≫
        (bY'.balancing m β ((bQ.functor.obj n).obj x)).hom
    have h1 : (ε m ((bQ.functor.obj (β ⊙ₗ n)).obj x)).hom ≫
        (bY'.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n) =
        H.toFunctor.map ((bY.functor.obj m).map (δₗ (bQ.functor.flip.obj x) β n)) ≫
          (ε m (β ⊙ₗ (bQ.functor.obj n).obj x)).hom :=
      (εq m (δₗ (bQ.functor.flip.obj x) β n)).symm
    rw [Category.assoc, h1, ← H.toFunctor.map_comp_assoc, ← H.toFunctor.map_comp_assoc,
      Category.assoc, hB m β n x, H.toFunctor.map_comp, Category.assoc, εbal', Category.assoc]
  · intro m n γ x
    change H.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (δᵣ (bP.functor.obj m) n γ)).app x ≫
            (bX.balancing ((bP.functor.obj m).obj n) γ x).hom)) ≫
        H.toFunctor.map (e m n (γ ⊙ₗ x)).hom ≫ (ε m ((bQ.functor.obj n).obj (γ ⊙ₗ x))).hom =
      (H.toFunctor.map (e m (n ⊙ᵣ γ) x).hom ≫ (ε m ((bQ.functor.obj (n ⊙ᵣ γ)).obj x)).hom) ≫
        (bY'.functor.obj m).map (bQ.balancing n γ x).hom
    rw [← H.toFunctor.map_comp_assoc, hC m n γ x, H.toFunctor.map_comp, Category.assoc,
      εq m, Category.assoc]
  · intro α m n x
    change H.toFunctor.map (a.toFunctor.map
          ((bX.functor.map (δₗ (bP.functor.flip.obj n) α m)).app x ≫
            δₗ (bX.functor.flip.obj x) α ((bP.functor.obj m).obj n))) ≫
        (H.toFunctor.map (δₗ a.toFunctor α ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) ≫
          δₗ H.toFunctor α
            (a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x))) ≫
          (α ⊴ₗ (H.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom)) =
      (H.toFunctor.map (e (α ⊙ₗ m) n x).hom ≫ (ε (α ⊙ₗ m) ((bQ.functor.obj n).obj x)).hom) ≫
        δₗ (bY'.functor.flip.obj ((bQ.functor.obj n).obj x)) α m
    have h1 := δₗ_naturality_right H.toFunctor α (e m n x).hom
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← reassoc_of% h1,
      ← H.toFunctor.map_comp_assoc, ← H.toFunctor.map_comp_assoc, Category.assoc,
      hl α m n x, H.toFunctor.map_comp, Category.assoc, εl', Category.assoc]
  · intro m n x d
    change H.toFunctor.map (a.toFunctor.map
          (δᵣ (bX.functor.obj ((bP.functor.obj m).obj n)) x d)) ≫
        (H.toFunctor.map (δᵣ a.toFunctor ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x) d) ≫
          δᵣ H.toFunctor
            (a.toFunctor.obj ((bX.functor.obj ((bP.functor.obj m).obj n)).obj x)) d) ≫
          ((H.toFunctor.map (e m n x).hom ≫ (ε m ((bQ.functor.obj n).obj x)).hom) ⊵ᵣ d) =
      (H.toFunctor.map (e m n (x ⊙ᵣ d)).hom ≫ (ε m ((bQ.functor.obj n).obj (x ⊙ᵣ d))).hom) ≫
        (bY'.functor.obj m).map (δᵣ (bQ.functor.obj n) x d) ≫
          δᵣ (bY'.functor.obj m) ((bQ.functor.obj n).obj x) d
    have h1 := δᵣ_naturality_left H.toFunctor (e m n x).hom d
    rw [MonoidalRightAction.comp_actionHomLeft, Category.assoc, ← reassoc_of% h1,
      ← H.toFunctor.map_comp_assoc, ← H.toFunctor.map_comp_assoc, Category.assoc,
      hr m n x d, H.toFunctor.map_comp, H.toFunctor.map_comp, Category.assoc, Category.assoc,
      εr', ← Category.assoc (H.toFunctor.map ((bY.functor.obj m).map _)), εq m, Category.assoc,
      Category.assoc]

/-- Into a bimodule category all of whose objects are zero objects, every bimodule functor
is an associator for balanced functors of bimodule categories. -/
theorem isAssociator_of_isZero [BimoduleCategory A B M] [BimoduleCategory B C N]
    [BimoduleCategory C D K] [BimoduleCategory A C P] [BimoduleCategory B D Q]
    (bP : BalancedFunctor k B M N P)
    [∀ n : N, Functor.LeftLinear (bP.functor.flip.obj n) A]
    [∀ m : M, Functor.RightLinear (bP.functor.obj m) C]
    (bX : BalancedFunctor k C P K X)
    [∀ x : K, Functor.LeftLinear (bX.functor.flip.obj x) A]
    [∀ p : P, Functor.RightLinear (bX.functor.obj p) D]
    (bQ : BalancedFunctor k C N K Q)
    [∀ x : K, Functor.LeftLinear (bQ.functor.flip.obj x) B]
    [∀ n : N, Functor.RightLinear (bQ.functor.obj n) D]
    (bY : BalancedFunctor k B M Q Y)
    [∀ q : Q, Functor.LeftLinear (bY.functor.flip.obj q) A]
    [∀ m : M, Functor.RightLinear (bY.functor.obj m) D]
    (a : BimoduleFunctor k A D X Y) (hY : ∀ y : Y, Limits.IsZero y)
    (hbP : bP.IsBimoduleBalanced A C) (hbX : bX.IsBimoduleBalanced A D)
    (hbQ : bQ.IsBimoduleBalanced B D) (hbY : bY.IsBimoduleBalanced A D) :
    IsAssociator bP bX bQ bY a :=
  ⟨hbP, hbX, hbQ, hbY, fun _ _ _ => (hY _).iso (hY _), fun _ _ _ => (hY _).eq_of_tgt _ _,
    fun _ _ _ _ => (hY _).eq_of_tgt _ _, fun _ _ _ _ => (hY _).eq_of_tgt _ _,
    fun _ _ _ _ => (hY _).eq_of_tgt _ _, fun _ _ _ _ => (hY _).eq_of_tgt _ _⟩

end Associator

end TensorCat
