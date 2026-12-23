/-
A-infinity categories with actions on all intervals, restricted to the unit interval.
-/
import Canon.Lemmas.ChainFactorization.DGCategoryOneObject
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Collars
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.Extension
import Canon.Lemmas.StatementNotions.AInfinityCategory.Intervals.GluingSquare
import Canon.Lemmas.StatementNotions.AInfinityCategory.SingleEmbeddings

/-!
# Restriction to the unit interval

An A∞ `1`-category in which families of homeomorphisms and collar maps act on all intervals
restricts to one in which they act on the unit interval.  Every A∞ `1`-category arises in this way,
and it determines the actions on all intervals up to homotopy.

## Main definitions

* `PLBlob.IntervalCategory.restrict D`: the restriction.

## Main results

* `PLBlob.AInfinityCategory.exists_intervalCategory`: every A∞ `1`-category is the restriction of
  one with actions on all intervals, which is unique up to homotopy of the actions.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open ChainFactorization StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

namespace IntervalCategory

variable (D : IntervalCategory hom)

/-- The action of the families of embeddings of the unit interval in itself. -/
def unitFamilies (x y : Obj) :
    (embeddingChains K ∅).X ⊗ (hom x y).obj .unit ⟶ (hom x y).obj .unit :=
  intervalEmbeddings.ofUnitChains K ∅ ▷ _ ≫ D.families x y .unit .unit

/-- A single embedding moves a morphism to the image and glues product morphisms on. -/
theorem vertexChain_unitFamilies (x y : Obj) (φ : (embeddings ∅) _⦋0⦌) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab)
    (hf : ∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) :
    vertexChain K φ ▷ _ ≫ D.unitFamilies x y =
      (λ_ _).hom ≫ (hom x y).map f ≫ GluingMap.padAbove (D.comp x y y) (D.product y) hab hb ≫
        GluingMap.padBelow (D.comp x x y) (D.product x) ha (hab.trans_le hb) := by
  obtain ⟨a', b', ha', hb', s, hs⟩ := OneBall.exists_extension ha hab hb f
  rw [unitFamilies, ← comp_whiskerRight_assoc, vertexChain_ofUnitChains]
  refine (D.families_collar x y ha' zero_lt_one hb' s _ fun p u v huv => ?_).trans ?_
  · exact Subtype.ext ((hf p u).trans (hs u v huv))
  · have h := GluingMap.pad_map (D.comp_natural x y y) (D.comp_natural x x y) (D.product_map y)
      (D.product_map x) ha' zero_lt_one hb' ha hab hb f s hs
    exact congrArg _ ((Category.assoc _ _ _).symm.trans h)

/-- The identity of the unit interval acts as the identity. -/
theorem vertexChain_one_unitFamilies (x y : Obj) :
    vertexChain K 1 ▷ _ ≫ D.unitFamilies x y = (λ_ _).hom :=
  (D.vertexChain_unitFamilies x y 1 le_rfl zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)

/-- The **restriction** of the actions on all intervals to the unit interval. -/
def restrict : AInfinityCategory hom where
  comp := D.comp
  comp_natural := D.comp_natural
  comp_assoc := D.comp_assoc
  product := D.product
  product_map := D.product_map
  product_comp := D.product_comp
  families := D.unitFamilies
  families_coherent x y :=
    (D.families_coherent x y).restrict (X := FamilyInterval.mk .unit)
      (intervalEmbeddings.mul_ofUnit ∅ K)
  families_vertex := D.vertexChain_unitFamilies
  families_below x y z _ _ _ f := actsOnPart_of_vertex f (D.vertexChain_one_unitFamilies x y)
    (D.vertexChain_one_unitFamilies x z) _
  families_above x y z _ _ _ f := actsOnPart_of_vertex f (D.vertexChain_one_unitFamilies y z)
    (D.vertexChain_one_unitFamilies x z) _

/-- The families of homeomorphisms and of collar maps act, up to homotopy, in one way only. -/
theorem nonempty_homotopy_families (D' : IntervalCategory hom) (x y : Obj) (J J' : OneBall) :
    Nonempty (Homotopy (D.families x y J J') (D'.families x y J J')) := by
  obtain ⟨f⟩ := OneBall.nonempty_hom J J'
  obtain ⟨φ, hφ⟩ := intervalEmbeddings.exists_vertex (empty_subset _) f
  exact nonempty_homotopy_of_vertex_eq (intervalEmbeddings.contraction ∅ J J')
    ((D.families_homeo x y f φ hφ).trans (D'.families_homeo x y f φ hφ).symm)

end IntervalCategory

namespace AInfinityCategory

variable (A : AInfinityCategory hom)

/-- The extension of the action on the unit interval to all intervals. -/
def extend : IntervalCategory hom where
  comp := A.comp
  comp_natural := A.comp_natural
  comp_assoc := A.comp_assoc
  product := A.product
  product_map := A.product_map
  product_comp := A.product_comp
  families := A.intervalFamilies
  families_coherent x y := isCoherentAction_extendedAction (A.families_coherent x y)
  families_homeo := A.intervalFamilies_homeo
  families_collar := A.intervalFamilies_collar
  families_comp x y z _ _ _ _ _ _ hab hbc hab' hbc' _ _ i j k _ :=
    have h (x y : Obj) {J J' : OneBall} (f : J ⟶ J') :=
      (intervalEmbeddings.exists_vertex (empty_subset _) f).imp (A.intervalFamilies_homeo x y f)
    GluingMap.nonempty_homotopy_families (A.comp_natural x y z) (h x y) (h y z) (h x z) hab hbc hab'
      hbc' i j k

theorem restrict_extend : A.extend.restrict = A := by
  have h : A.extend.unitFamilies = A.families :=
    funext fun x => funext fun y => ofUnitChains_extendedAction
  cases A
  exact (AInfinityCategory.mk.injEq ..).mpr ⟨rfl, rfl, h⟩

/-- Every **A∞ `1`-category** is the restriction of one in which the families of homeomorphisms and
of collar maps act on all intervals.  It has the same composition and the same product morphisms,
and its actions are unique up to homotopy. -/
theorem exists_intervalCategory (A : AInfinityCategory hom) :
    ∃ D : IntervalCategory hom, D.restrict = A ∧
      ∀ D' : IntervalCategory hom, D'.restrict = A → D'.comp = D.comp ∧ D'.product = D.product ∧
        ∀ x y J J', Nonempty (Homotopy (D'.families x y J J') (D.families x y J J')) :=
  ⟨A.extend, A.restrict_extend, fun D' h =>
    ⟨congrArg AInfinityCategory.comp h, congrArg AInfinityCategory.product h,
      D'.nonempty_homotopy_families A.extend⟩⟩

end AInfinityCategory

end PLBlob

end
