/-
Natural transformations out of the target of a balanced functor that is universal for one category.
-/
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.RelativeDeligne

/-!
# Natural transformations determined at pure tensors

For a balanced functor `b : M × N → P` and a category `L`, composition with `b` takes right exact
linear functors `P ⥤ L` to balanced functors `M × N → L`.  If it is faithful, natural
transformations between the former are determined at the objects `b (m, n)`; if it is full, they can
be prescribed there.  Relative Deligne products and relative Deligne–Kelly products are two cases.

* `TensorCat.BalancedFunctor.natTrans_ext`, `TensorCat.BalancedFunctor.exists_natTrans`: for one
  balanced functor.
* `TensorCat.BalancedFunctor.natTrans_ext₃`, `TensorCat.BalancedFunctor.exists_natTrans₃`: for two,
  at the objects `(m ⊠ n) ⊠ x`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

section Lineators

variable {A E W Z : Type*} [Category* A] [MonoidalCategory A] [Category* E] [MonoidalCategory E]
  [Category* W] [MonoidalLeftAction A W] [MonoidalRightAction E W]
  [Category* Z] [MonoidalLeftAction A Z] [MonoidalRightAction E Z]

/-- The left lineators of a functor, as natural transformations. -/
@[simps]
def leftLineatorNatTrans (F : W ⥤ Z) [F.LeftLinear A] (α : A) :
    (MonoidalLeftAction.curriedAction A W).obj α ⋙ F ⟶
      F ⋙ (MonoidalLeftAction.curriedAction A Z).obj α where
  app w := δₗ F α w
  naturality _ _ f := δₗ_naturality_right F α f

/-- The right lineators of a functor, as natural transformations. -/
@[simps]
def rightLineatorNatTrans (F : W ⥤ Z) [F.RightLinear E] (ε : E) :
    (MonoidalRightAction.curriedAction E W).obj ε ⋙ F ⟶
      F ⋙ (MonoidalRightAction.curriedAction E Z).obj ε where
  app w := δᵣ F w ε
  naturality _ _ f := δᵣ_naturality_left F f ε

end Lineators

namespace BalancedFunctor

variable {k : Type w} [Field k] {B C : Type u} [Category.{v} B] [MonoidalCategory B]
  [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] {b : BalancedFunctor k B M N P}

section Pairs

variable {H H' : P ⥤ L} (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')

include hH hH'

/-- Natural transformations between right exact linear functors agree when they agree at the objects
`b (m, n)`. -/
theorem natTrans_ext [(b.postcompFunctor L).Faithful] {θ θ' : H ⟶ H'}
    (h : ∀ (m : M) (n : N),
      θ.app ((b.functor.obj m).obj n) = θ'.app ((b.functor.obj m).obj n)) : θ = θ' := by
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  exact congrArg (fun t => t.hom) ((b.postcompFunctor L).map_injective (X := X) (Y := X')
    (a₁ := ObjectProperty.homMk θ) (a₂ := ObjectProperty.homMk θ')
    (Hom.ext (NatTrans.ext (funext fun m => NatTrans.ext (funext fun n => h m n)))))

/-- A natural balanced family of morphisms at the objects `b (m, n)` extends to a natural
transformation of right exact linear functors. -/
theorem exists_natTrans [(b.postcompFunctor L).Full]
    (θ : ∀ (m : M) (n : N), H.obj ((b.functor.obj m).obj n) ⟶ H'.obj ((b.functor.obj m).obj n))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((b.functor.map f).app n) ≫ θ m' n = θ m n ≫ H'.map ((b.functor.map f).app n))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((b.functor.obj m).map g) ≫ θ m n' = θ m n ≫ H'.map ((b.functor.obj m).map g))
    (h₃ : ∀ (m : M) (c : B) (n : N), H.map (b.balancing m c n).hom ≫ θ m (c ⊙ₗ n) =
      θ (m ⊙ᵣ c) n ≫ H'.map (b.balancing m c n).hom) :
    ∃ φ : H ⟶ H', ∀ (m : M) (n : N), φ.app ((b.functor.obj m).obj n) = θ m n := by
  let X : (rightExactLinear k P L).FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P L).FullSubcategory := ⟨H', hH'⟩
  let t : (b.postcompFunctor L).obj X ⟶ (b.postcompFunctor L).obj X' :=
    ⟨⟨fun m => ⟨θ m, fun _ _ g => h₂ m g⟩, fun _ _ f => NatTrans.ext (funext fun n => h₁ f n)⟩, h₃⟩
  exact ⟨((b.postcompFunctor L).preimage t).hom, fun m n =>
    congrArg (fun s => (s.natTrans.app m).app n) ((b.postcompFunctor L).map_preimage t)⟩

end Pairs

/-- A law for natural transformations holds at an object if it holds at the source of an invertible
morphism to it. -/
theorem law_of_isIso {K V : Type*} [Category K] [Category V] {H H' : K ⥤ V} (φ : H ⟶ H') {x y : K}
    (r : x ⟶ y) [IsIso r] {z : V} {f : H.obj y ⟶ z} {f' : H'.obj y ⟶ z}
    (h : H.map r ≫ f = φ.app x ≫ H'.map r ≫ f') : f = φ.app y ≫ f' := by
  rw [← cancel_epi (H.map r), h, φ.naturality_assoc]

variable [MonoidalRightAction C P]
  {K : Type u} [Category.{v} K] [Preadditive K] [Linear k K] [MonoidalLeftAction C K]
  {X : Type u} [Category.{v} X] [Preadditive X] [Linear k X] {c : BalancedFunctor k C P K X}

/-- The balancing of a balanced functor, as a natural transformation of functors of the first
variable. -/
@[simps]
def balancingLeft (c : BalancedFunctor k C P K X) (γ : C) (x : K) :
    (MonoidalRightAction.curriedAction C P).obj γ ⋙ c.functor.flip.obj x ⟶
      c.functor.flip.obj (γ ⊙ₗ x) where
  app p := (c.balancing p γ x).hom
  naturality p p' f := by
    change (c.functor.map (f ⊵ᵣ γ)).app x ≫ (c.balancing p' γ x).hom =
      (c.balancing p γ x).hom ≫ (c.functor.map f).app (γ ⊙ₗ x)
    simpa using c.balancing_naturality f (𝟙 γ) (𝟙 x)

variable {H H' : X ⥤ L} (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')

include hH hH'

/-- Natural transformations between right exact linear functors agree when they agree at the objects
`(m ⊠ n) ⊠ x`. -/
theorem natTrans_ext₃ [(b.postcompFunctor L).Faithful] [(c.postcompFunctor L).Faithful]
    {θ θ' : H ⟶ H'} (h : ∀ (m : M) (n : N) (x : K),
      θ.app ((c.functor.obj ((b.functor.obj m).obj n)).obj x) =
        θ'.app ((c.functor.obj ((b.functor.obj m).obj n)).obj x)) : θ = θ' :=
  natTrans_ext (b := c) hH hH' fun p x => congrArg (fun t => t.app p) (natTrans_ext (b := b)
    (θ := Functor.whiskerLeft (c.functor.flip.obj x) θ)
    (θ' := Functor.whiskerLeft (c.functor.flip.obj x) θ') ((c.isRightExactBilinear.2 x).comp hH)
    ((c.isRightExactBilinear.2 x).comp hH') fun m n => h m n x)

/-- A natural family of morphisms at the objects `(m ⊠ n) ⊠ x` that is balanced over both categories
extends to a natural transformation of right exact linear functors. -/
theorem exists_natTrans₃ [(b.postcompFunctor L).Full] [(b.postcompFunctor L).Faithful]
    [(c.postcompFunctor L).Full] [MonoidalRightAction C N]
    [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
    (hP : ∀ γ : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj γ))
    (θ : ∀ (m : M) (n : N) (x : K), H.obj ((c.functor.obj ((b.functor.obj m).obj n)).obj x) ⟶
      H'.obj ((c.functor.obj ((b.functor.obj m).obj n)).obj x))
    (h₁ : ∀ {m m' : M} (f : m ⟶ m') (n : N) (x : K),
      H.map ((c.functor.map ((b.functor.map f).app n)).app x) ≫ θ m' n x =
        θ m n x ≫ H'.map ((c.functor.map ((b.functor.map f).app n)).app x))
    (h₂ : ∀ (m : M) {n n' : N} (g : n ⟶ n') (x : K),
      H.map ((c.functor.map ((b.functor.obj m).map g)).app x) ≫ θ m n' x =
        θ m n x ≫ H'.map ((c.functor.map ((b.functor.obj m).map g)).app x))
    (h₃ : ∀ (m : M) (n : N) {x x' : K} (j : x ⟶ x'),
      H.map ((c.functor.obj ((b.functor.obj m).obj n)).map j) ≫ θ m n x' =
        θ m n x ≫ H'.map ((c.functor.obj ((b.functor.obj m).obj n)).map j))
    (h₄ : ∀ (m : M) (β : B) (n : N) (x : K),
      H.map ((c.functor.map (b.balancing m β n).hom).app x) ≫ θ m (β ⊙ₗ n) x =
        θ (m ⊙ᵣ β) n x ≫ H'.map ((c.functor.map (b.balancing m β n).hom).app x))
    (h₅ : ∀ (m : M) (n : N) (γ : C) (x : K),
      H.map ((c.functor.map (δᵣ (b.functor.obj m) n γ)).app x ≫
            (c.balancing ((b.functor.obj m).obj n) γ x).hom) ≫ θ m n (γ ⊙ₗ x) =
        θ m (n ⊙ᵣ γ) x ≫ H'.map ((c.functor.map (δᵣ (b.functor.obj m) n γ)).app x ≫
            (c.balancing ((b.functor.obj m).obj n) γ x).hom)) :
    ∃ φ : H ⟶ H', ∀ (m : M) (n : N) (x : K),
      φ.app ((c.functor.obj ((b.functor.obj m).obj n)).obj x) = θ m n x := by
  have hc (x : K) := (c.isRightExactBilinear.2 x).comp hH
  have hc' (x : K) := (c.isRightExactBilinear.2 x).comp hH'
  choose φ hφ using fun x : K => exists_natTrans (b := b) (hc x) (hc' x) (fun m n => θ m n x)
    (fun f n => h₁ f n x) (fun m _ _ g => h₂ m g x) fun m β n => h₄ m β n x
  obtain ⟨ψ, hψ⟩ := exists_natTrans (b := c) hH hH' (fun p x => (φ x).app p)
    (fun f x => (φ x).naturality f)
    (fun p x x' j => congrArg (fun t => t.app p) (natTrans_ext (b := b)
      (θ := Functor.whiskerRight (c.functor.flip.map j) H ≫ φ x')
      (θ' := φ x ≫ Functor.whiskerRight (c.functor.flip.map j) H') (hc x) (hc' x') fun m n =>
        (congrArg (_ ≫ ·) (hφ x' m n)).trans ((h₃ m n j).trans (congrArg (· ≫ _) (hφ x m n).symm))))
    fun p γ x => congrArg (fun t => t.app p) (natTrans_ext (b := b)
      (θ := Functor.whiskerRight (c.balancingLeft γ x) H ≫ φ (γ ⊙ₗ x))
      (θ' := Functor.whiskerLeft ((MonoidalRightAction.curriedAction C P).obj γ) (φ x) ≫
        Functor.whiskerRight (c.balancingLeft γ x) H') ((hP γ).comp (hc x)) (hc' (γ ⊙ₗ x))
        fun m n => law_of_isIso (φ x) (δᵣ (b.functor.obj m) n γ) (by
          have h := h₅ m n γ x
          rw [H.map_comp, H'.map_comp, Category.assoc] at h
          exact (congrArg (_ ≫ _ ≫ ·) (hφ _ m n)).trans
            (h.trans (congrArg (· ≫ _) (hφ x m (n ⊙ᵣ γ)).symm))))
  exact ⟨ψ, fun m n x => (hψ _ x).trans (hφ x m n)⟩

omit hH hH' in
/-- Natural transformations between right exact linear functors agree when they agree at the objects
`((m ⊠ n) ⊠ x) ⊠ l`. -/
theorem natTrans_ext₄ {D : Type u} [Category.{v} D] [MonoidalCategory D] [MonoidalRightAction D X]
    {K' : Type u} [Category.{v} K'] [Preadditive K'] [Linear k K'] [MonoidalLeftAction D K']
    {W : Type u} [Category.{v} W] [Preadditive W] [Linear k W] {d : BalancedFunctor k D X K' W}
    {H H' : W ⥤ L} (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    [(b.postcompFunctor L).Faithful] [(c.postcompFunctor L).Faithful]
    [(d.postcompFunctor L).Faithful] {θ θ' : H ⟶ H'} (h : ∀ (m : M) (n : N) (x : K) (l : K'),
      θ.app ((d.functor.obj ((c.functor.obj ((b.functor.obj m).obj n)).obj x)).obj l) =
        θ'.app ((d.functor.obj ((c.functor.obj ((b.functor.obj m).obj n)).obj x)).obj l)) :
    θ = θ' :=
  natTrans_ext (b := d) hH hH' fun p l => congrArg (fun t => t.app p) (natTrans_ext₃ (b := b)
    (c := c) (θ := Functor.whiskerLeft (d.functor.flip.obj l) θ)
    (θ' := Functor.whiskerLeft (d.functor.flip.obj l) θ') ((d.isRightExactBilinear.2 l).comp hH)
    ((d.isRightExactBilinear.2 l).comp hH') fun m n x => h m n x l)

end BalancedFunctor

end TensorCat
