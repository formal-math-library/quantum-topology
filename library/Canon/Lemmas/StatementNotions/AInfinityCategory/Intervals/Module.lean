/-
Modules over disk-like A-infinity categories of dimension one, with families that act on all marked
intervals.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Category

/-!
# Modules with actions on all marked intervals

The data of a right and of a left module over a disk-like A∞ `1`-category as Morrison and Walker list
them: complexes for the marked intervals, on which homeomorphisms act, gluing of plain intervals at
the end that is not marked, and actions of the chains on the families of homeomorphisms between any
two marked intervals and on the families of collar maps of any marked interval.

## Main definitions

* `PLBlob.IntervalRightModule A M`: the right module structures of this kind on the complexes
  `M x J`.
* `PLBlob.IntervalLeftModule A N`: the left module structures of this kind on the complexes
  `N x J`.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- A **right module** over a disk-like A∞ `1`-category, with the complexes `M x J` for the
intervals `J` with marked first end and second end `x`.  Homeomorphisms and collar maps of marked
intervals preserve the marked end. -/
structure IntervalRightModule (A : IntervalCategory hom)
    (M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The action of the category. -/
  act (x y : Obj) : GluingMap (M x) (hom x y) (M y)
  act_natural (x y : Obj) : GluingMap.IsNatural (act x y)
  act_assoc (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    act x y hab hbc ▷ _ ≫ act y z (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ A.comp x y z hbc hcd ≫ act x z hab (hbc.trans hcd)
  /-- The action of the chains on the families of embeddings. -/
  families (x : Obj) (J J' : OneBall) : familyChains K {0} J J' ⊗ (M x).obj J ⟶ (M x).obj J'
  families_coherent (x : Obj) :
    DGCategory.IsCoherentAction (B := fun J : FamilyInterval {0} => (M x).obj J.ball)
      fun J J' => families x J'.ball J.ball
  /-- A single homeomorphism acts as it does on the complexes of the module. -/
  families_homeo (x : Obj) {J J' : OneBall} (f : J ⟶ J') (φ : (intervalEmbeddings {0} J J') _⦋0⦌)
    (_ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x J J' = (λ_ _).hom ≫ (M x).map f
  /-- A single collar map glues a product morphism on and maps the result back by a
  homeomorphism. -/
  families_collar (x : Obj) {a b b' : ℝ} (hab : a < b) (hb : b ≤ b')
    (s : OneBall.mk (hab.trans_le hb) ⟶ .mk hab)
    (φ : (intervalEmbeddings {0} (.mk hab) (.mk hab)) _⦋0⦌)
    (_ : ∀ p (u : Icc a b) (v : Icc a b'), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padAbove (act x x) (A.product x) hab hb ≫ (M x).map s
  /-- Families on a marked interval and an adjacent plain one that fit together act on the result of
  gluing through the parts. -/
  families_act (x y : Obj) {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') {L L' : SSet.{w}} (i : L ⟶ intervalEmbeddings {0} (.mk hab) (.mk hab'))
    (j : L' ⟶ intervalEmbeddings ∅ (.mk hbc) (.mk hbc'))
    (k : L ⊗ L' ⟶ intervalEmbeddings {0} (.mk (hab.trans hbc)) (.mk (hab'.trans hbc')))
    (_ : ∀ (n : ℕ) (s : L _⦋n⦌) (t : L' _⦋n⦌) (p) (v : Icc a c),
      (∀ u : Icc a b, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (i.app _ s).down.1 p u) ∧
      (∀ u : Icc b c, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (j.app _ t).down.1 p u)) :
    Nonempty (Homotopy
      (((shuffleMap K L L' ≫ SSet.chainComplexMap k _) ⊗ₘ act x y hab hbc) ≫ families y _ _)
      (exchange _ _ _ _ ≫ ((SSet.chainComplexMap i _ ▷ _ ≫ families x _ _) ⊗ₘ
        (SSet.chainComplexMap j _ ▷ _ ≫ A.families x y _ _)) ≫ act x y hab' hbc'))

/-- A **left module** over a disk-like A∞ `1`-category, with the complexes `N x J` for the
intervals `J` with first end `x` and marked second end.  Homeomorphisms and collar maps of marked
intervals preserve the marked end. -/
structure IntervalLeftModule (A : IntervalCategory hom)
    (N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The action of the category. -/
  act (x y : Obj) : GluingMap (hom x y) (N y) (N x)
  act_natural (x y : Obj) : GluingMap.IsNatural (act x y)
  act_assoc (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    A.comp x y z hab hbc ▷ _ ≫ act x z (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ act y z hbc hcd ≫ act x y hab (hbc.trans hcd)
  /-- The action of the chains on the families of embeddings. -/
  families (x : Obj) (J J' : OneBall) : familyChains K {1} J J' ⊗ (N x).obj J ⟶ (N x).obj J'
  families_coherent (x : Obj) :
    DGCategory.IsCoherentAction (B := fun J : FamilyInterval {1} => (N x).obj J.ball)
      fun J J' => families x J'.ball J.ball
  /-- A single homeomorphism acts as it does on the complexes of the module. -/
  families_homeo (x : Obj) {J J' : OneBall} (f : J ⟶ J') (φ : (intervalEmbeddings {1} J J') _⦋0⦌)
    (_ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x J J' = (λ_ _).hom ≫ (N x).map f
  /-- A single collar map glues a product morphism on and maps the result back by a
  homeomorphism. -/
  families_collar (x : Obj) {a' a b : ℝ} (ha : a' ≤ a) (hab : a < b)
    (s : OneBall.mk (ha.trans_lt hab) ⟶ .mk hab)
    (φ : (intervalEmbeddings {1} (.mk hab) (.mk hab)) _⦋0⦌)
    (_ : ∀ p (u : Icc a b) (v : Icc a' b), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padBelow (act x x) (A.product x) ha hab ≫ (N x).map s
  /-- Families on a marked interval and an adjacent plain one that fit together act on the result of
  gluing through the parts. -/
  families_act (x y : Obj) {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') {L L' : SSet.{w}} (i : L ⟶ intervalEmbeddings ∅ (.mk hab) (.mk hab'))
    (j : L' ⟶ intervalEmbeddings {1} (.mk hbc) (.mk hbc'))
    (k : L ⊗ L' ⟶ intervalEmbeddings {1} (.mk (hab.trans hbc)) (.mk (hab'.trans hbc')))
    (_ : ∀ (n : ℕ) (s : L _⦋n⦌) (t : L' _⦋n⦌) (p) (v : Icc a c),
      (∀ u : Icc a b, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (i.app _ s).down.1 p u) ∧
      (∀ u : Icc b c, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (j.app _ t).down.1 p u)) :
    Nonempty (Homotopy
      (((shuffleMap K L L' ≫ SSet.chainComplexMap k _) ⊗ₘ act x y hab hbc) ≫ families x _ _)
      (exchange _ _ _ _ ≫ ((SSet.chainComplexMap i _ ▷ _ ≫ A.families x y _ _) ⊗ₘ
        (SSet.chainComplexMap j _ ▷ _ ≫ families y _ _)) ≫ act x y hab' hbc'))

end PLBlob

end
