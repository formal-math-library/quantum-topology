import Canon.Lemmas.CategoryTheory.StableSystem.Extend
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualAssociativity

/-!
# Classes of products

Let spaces `Y a b` for pairs of levels compose associatively and let modules over a monoidal
category of stable systems have values on them.  A product of systems may be seen by classes
`μ^*(A ⊗ B) ⟶ A ⊠ B` of the values, and maps out of products by classes `A ⊠ B ⟶ μ^*S`.

## Main definitions

* `SatakeTheory.ProductClasses`: natural and associative classes of the products of stable systems.
* `SatakeTheory.DualProductClasses`: classes of the maps out of products, associative up to constants.
-/

noncomputable section

universe t w v v' u u'

open CategoryTheory Limits Abelian LanglandsSatake MonoidalCategory StableSystem

namespace SatakeTheory

open AssociatorSystem

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  {k : Type t} [Field k] (N : AssociatorSystem E) {Y : ℕ → ℕ → V}
  {μ : ∀ {a b c}, a ≤ b → b ≤ c → ((E.tensor.obj (Y b c)).obj (Y a b) ⟶ Y a c)}
  (hμ : ∀ {a b c e} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e),
    N.assocV (Y c e) (Y b c) (Y a b) ≫ E.tmap (𝟙 _) (μ hab hbc) ≫ μ (hab.trans hbc) hce =
      E.tmap (μ hbc hce) (𝟙 _) ≫ μ hab (hbc.trans hce))
  (d : ℕ → ℕ → ℕ → ℕ)

section

variable {C : ℕ → Type*} [∀ n, Category (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear k (C n)]
  {T : ∀ n, C n ⥤ C (n + 1)} [∀ n, (T n).Additive] [∀ n, (T n).Linear k]
  (O : ObjectProperty (StableSystemCat k T)) [MonoidalCategory O.FullSubcategory]
  (L : ∀ a b, C b ⥤ M (Y a b))

/-- **Classes of the products of stable systems**: at each level one class `μ^*(A ⊗ B) ⟶ A ⊠ B` of
the values, natural for compatible families of maps and associative at wide levels, such that maps
into a product are seen by it. -/
structure ProductClasses where
  /-- The class of a product. -/
  toExt (A B : O.FullSubcategory) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Ext ((Φ.pull (μ hab hbc)).obj ((L a c).obj (StableSystem.obj (A ⊗ B).obj c)))
      (((E.ext _ _).obj ((L b c).obj (StableSystem.obj A.obj c))).obj
        ((L a b).obj (StableSystem.obj B.obj b))) (d a b c)
  natural {A A' B B' : O.FullSubcategory} (f : A ⟶ A') (g : B ⟶ B')
    (fs : compatibleFamilies k A.obj A'.obj) (gs : compatibleFamilies k B.obj B'.obj)
    (hs : compatibleFamilies k (A ⊗ B).obj (A' ⊗ B').obj) (_ : Hom.mk fs = f.hom)
    (_ : Hom.mk gs = g.hom) (_ : Hom.mk hs = (f ⊗ₘ g).hom) :
    ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
      (Ext.mk₀ ((Φ.pull _).map ((L a c).map (hs.1 c)))).comp
          (toExt A' B' (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _) =
        (toExt A B _ _).comp (Ext.mk₀ (E.emap ((L b c).map (fs.1 c)) ((L a b).map (gs.1 b))))
          (add_zero _)
  assoc (A B C : O.FullSubcategory) (αs : compatibleFamilies k ((A ⊗ B) ⊗ C).obj (A ⊗ B ⊗ C).obj)
    (_ : Hom.mk αs = (α_ A B C).hom.hom) :
    ∃ n, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e)
      {l} (h : d a b e + d b c e = l) (h' : d a c e + d a b c = l),
      N.AreAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
        (firstComp h (toExt A B _ _) (toExt (A ⊗ B) C _ _)) (lastComp h' (toExt B C _ _)
          ((Ext.mk₀ ((Φ.pull _).map ((L a e).map (αs.1 e)))).comp (toExt A (B ⊗ C) _ _)
            (zero_add _)))
  injective (A B S : O.FullSubcategory) : ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
    Function.Injective fun g : StableSystem.obj S.obj c ⟶ StableSystem.obj (A ⊗ B).obj c =>
      (Ext.mk₀ ((Φ.pull _).map ((L a c).map g))).comp
        (toExt A B (by omega : a ≤ b) (by omega : b ≤ c)) (zero_add _)

end

variable {𝒮 : Type*} [Category 𝒮] [MonoidalCategory 𝒮] [Preadditive 𝒮] [Linear k 𝒮] {I : Type*}
  (s : I → 𝒮) (A : I → ∀ a b, M (Y a b)) [∀ P, Linear k (M P)]
  [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
    IsIso ((Φ.compMap g f h e).app K)]
  [∀ (P : V) (K : M P), IsIso ((Φ.idMap P).app K)]
  [∀ {P U Q W : V} (f : P ⟶ U) (g : Q ⟶ W) (A : M U) (B : M W), IsIso (E.theta f g A B)]

variable (k) in
/-- **Classes of the maps out of products**: the maps `s i ⊗ s j ⟶ s l` have classes from the
product of the values to the inverse image of the value, linear, injective at wide levels and
compatible with associativity up to a constant for each four levels. -/
structure DualProductClasses where
  /-- The class of a map. -/
  toExt (i j l : I) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) : (s i ⊗ s j ⟶ s l) →ₗ[k]
    Ext (((E.ext _ _).obj (A i b c)).obj (A j a b)) ((Φ.pull (μ hab hbc)).obj (A l a c)) (d a b c)
  /-- The constants. -/
  unit : ℕ → ℕ → ℕ → ℕ → kˣ
  injective (i j l : I) : ∃ n, ∀ a b c (hab : a + n ≤ b) (hbc : b + n ≤ c),
    Function.Injective (toExt i j l (by omega : a ≤ b) (by omega : b ≤ c))
  assoc {i j g l : I} {κ κ' : Type} [Fintype κ] [Fintype κ'] (m : κ → I)
    (p : ∀ x, s i ⊗ s j ⟶ s (m x)) (q : ∀ x, s (m x) ⊗ s g ⟶ s l) (m' : κ' → I)
    (p' : ∀ x, s j ⊗ s g ⟶ s (m' x)) (q' : ∀ x, s i ⊗ s (m' x) ⟶ s l)
    (_ : ∑ x, p x ▷ s g ≫ q x = (α_ _ _ _).hom ≫ ∑ x, s i ◁ p' x ≫ q' x) :
    ∃ n, ∀ a b c e (hab : a + n ≤ b) (hbc : b + n ≤ c) (hce : c + n ≤ e)
      {y} (h : d b c e + d a b e = y) (h' : d a b c + d a c e = y),
      N.AreDualAssociated (hμ (by omega : a ≤ b) (by omega : b ≤ c) (by omega : c ≤ e))
        (unit a b c e • ∑ x, dualFirstComp h (toExt i j (m x) _ _ (p x))
          (toExt (m x) g l _ _ (q x)))
        (∑ x, dualLastComp h' (toExt j g (m' x) _ _ (p' x)) (toExt i (m' x) l _ _ (q' x)))

end SatakeTheory
