/-
Disk-like A-infinity categories of dimension one, with families that act on all intervals.
-/
import Canon.Lemmas.ChainFactorization.DGCategoryModule
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Families
import Canon.Lemmas.StatementNotions.ChainPairing.Exchange
import Canon.StatementNotions.AInfinityCategory

/-!
# A∞ `1`-categories with actions on all intervals

The data of a disk-like A∞ `1`-category as Morrison and Walker list them: morphisms on intervals on
which homeomorphisms act, composition, product morphisms, and actions of the chains on the families
of homeomorphisms between any two intervals and on the families of collar maps of any interval.

## Main definitions

* `PLBlob.IntervalCategory hom`: the structures of this kind on the complexes `hom x y J`.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- A **disk-like A∞ `1`-category** with the complexes `hom x y J` as morphisms on the interval `J`
with first end `x` and second end `y`, and with actions on all intervals.  Composition is strictly
associative and commutes with homeomorphisms of intervals; product morphisms are carried to each
other by homeomorphisms and by composition.  For all intervals `J` and `J'` the chains on the
families of embeddings of `J` in `J'` act, associatively up to coherent homotopy.  They comprise the
action of the chains on the homeomorphisms, which are the embeddings that are onto, and for `J = J'`
the action of the chains on the collar maps of `J`; and every embedding is the composite of a collar
map and a homeomorphism.  All of them keep the labels of the ends.  A single homeomorphism acts as
it does on the complexes of morphisms, and a single collar map glues product morphisms on and maps
the result back by a homeomorphism.  Families on two adjacent intervals that fit together act on a
composite, up to homotopy, as the composite of their actions.

See more: morrison-walker-blob-complex p.62 ; morrison-walker-blob-complex p.63 ; morrison-walker-blob-complex p.65
Convention: dimension one and oriented balls; homeomorphisms and families of them are piecewise linear. -/
structure IntervalCategory {Obj : Type}
    (hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ) where
  /-- The composition of morphisms on adjacent intervals. -/
  comp (x y z : Obj) : GluingMap (hom x y) (hom y z) (hom x z)
  comp_natural (x y z : Obj) : GluingMap.IsNatural (comp x y z)
  comp_assoc (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
      (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd)
  /-- The product morphisms. -/
  product (x : Obj) (J : OneBall) : 𝟙_ _ ⟶ (hom x x).obj J
  product_map (x : Obj) {J J' : OneBall} (f : J ⟶ J') :
    product x J ≫ (hom x x).map f = product x J'
  product_comp (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c) :
    (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _
  /-- The action of the chains on the families of homeomorphisms and of collar maps. -/
  families (x y : Obj) (J J' : OneBall) :
    familyChains K ∅ J J' ⊗ (hom x y).obj J ⟶ (hom x y).obj J'
  families_coherent (x y : Obj) :
    DGCategory.IsCoherentAction (B := fun J : FamilyInterval ∅ => (hom x y).obj J.ball)
      fun J J' => families x y J'.ball J.ball
  /-- A single homeomorphism acts as it does on the complexes of morphisms. -/
  families_homeo (x y : Obj) {J J' : OneBall} (f : J ⟶ J') (φ : (intervalEmbeddings ∅ J J') _⦋0⦌)
    (_ : ∀ p u, φ.down.1 p u = f.1 u) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x y J J' = (λ_ _).hom ≫ (hom x y).map f
  /-- A single collar map glues product morphisms on and maps the result back by a homeomorphism. -/
  families_collar (x y : Obj) {a' a b b' : ℝ} (ha : a' ≤ a) (hab : a < b) (hb : b ≤ b')
    (s : OneBall.mk (ha.trans_lt (hab.trans_le hb)) ⟶ .mk hab)
    (φ : (intervalEmbeddings ∅ (.mk hab) (.mk hab)) _⦋0⦌)
    (_ : ∀ p (u : Icc a b) (v : Icc a' b'), (u : ℝ) = v → φ.down.1 p u = s.1 v) :
    unitHom (simplexChain K φ) ▷ _ ≫ families x y (.mk hab) (.mk hab) =
      (λ_ _).hom ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
        GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb) ≫ (hom x y).map s
  /-- Families on adjacent intervals that fit together act on composites through their factors. -/
  families_comp (x y z : Obj) {a b c a' b' c' : ℝ} (hab : a < b) (hbc : b < c) (hab' : a' < b')
    (hbc' : b' < c') {L M : SSet.{w}} (i : L ⟶ intervalEmbeddings ∅ (.mk hab) (.mk hab'))
    (j : M ⟶ intervalEmbeddings ∅ (.mk hbc) (.mk hbc'))
    (k : L ⊗ M ⟶ intervalEmbeddings ∅ (.mk (hab.trans hbc)) (.mk (hab'.trans hbc')))
    (_ : ∀ (n : ℕ) (s : L _⦋n⦌) (t : M _⦋n⦌) (p) (v : Icc a c),
      (∀ u : Icc a b, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (i.app _ s).down.1 p u) ∧
      (∀ u : Icc b c, (u : ℝ) = v →
        ((k.app _ (prodSimplex s t)).down.1 p v : ℝ) = (j.app _ t).down.1 p u)) :
    Nonempty (Homotopy
      (((shuffleMap K L M ≫ SSet.chainComplexMap k _) ⊗ₘ comp x y z hab hbc) ≫ families x z _ _)
      (exchange _ _ _ _ ≫ ((SSet.chainComplexMap i _ ▷ _ ≫ families x y _ _) ⊗ₘ
        (SSet.chainComplexMap j _ ▷ _ ≫ families y z _ _)) ≫ comp x y z hab' hbc'))

end PLBlob

end
