/-
Laws of A∞ modules that follow from the action of single embeddings.
-/
import Canon.Lemmas.StatementNotions.AInfinityCategory.Category
import Canon.StatementNotions.AInfinityCategoryModule

/-!
# Laws that follow from the action of single embeddings

The embeddings of the unit interval in itself that fix an end contract to the identity.  So an
action of the chains on their families in which the identity acts as the identity is associative up
to coherent homotopy, and compatible with gluing up to homotopy.  In the definitions of A∞
`1`-categories and of their modules these two laws therefore follow from the prescribed action of
the single embeddings.

## Main results

* `PLBlob.isCoherentAction_of_vertex`: associativity up to coherent homotopy.
* `PLBlob.AInfinityCategory.exists_of_vertex`: categories without the two laws are categories.
* `PLBlob.AInfinityCategory.exists_families_eq`: the families may act in any way that agrees on
  single embeddings.
* `PLBlob.AInfinityCategory.exists_rightModule_of_vertex`,
  `PLBlob.AInfinityCategory.exists_leftModule_of_vertex`: modules without the two laws are modules.
-/

open CategoryTheory MonoidalCategory Set Simplicial
open StatementNotions.ChainPairing StatementNotions.SimplicialMonoid

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K]

/-- An action of the families of embeddings in which the identity acts as the identity is
associative up to coherent homotopy. -/
theorem isCoherentAction_of_vertex {X : ChainComplex (ModuleCat.{w} K) ℕ}
    {T : Set (Icc (0 : ℝ) 1)} {e : (embeddingChains K T).X ⊗ X ⟶ X}
    (he : vertexChain K 1 ▷ X ≫ e = (λ_ X).hom) : IsCoherentAction e := by
  obtain ⟨h⟩ := nonempty_homotopy_trivialAction he (𝟙 (embeddings T))
  refine .of_homotopy (A := embeddingChains K T) (trivialAction_assoc (embeddings T))
    ((Homotopy.ofEq ?_).trans h)
  rw [CategoryTheory.Functor.map_id, Mon.id_hom', id_whiskerRight, Category.id_comp]

namespace AInfinityCategory

variable {Obj : Type} {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}

/-- Gluing maps and product morphisms with the strict laws and an action of the families of
embeddings form an A∞ `1`-category as soon as the single embeddings act as they should:
associativity up to coherent homotopy and compatibility with composition follow. -/
theorem exists_of_vertex (comp : ∀ x y z, GluingMap (hom x y) (hom y z) (hom x z))
    (comp_natural : ∀ x y z, GluingMap.IsNatural (comp x y z))
    (comp_assoc : ∀ (x y z t : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      comp x y z hab hbc ▷ _ ≫ comp x z t (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ comp y z t hbc hcd ≫ comp x y t hab (hbc.trans hcd))
    (product : ∀ (x : Obj) (J : OneBall), 𝟙_ _ ⟶ (hom x x).obj J)
    (product_map : ∀ (x : Obj) {J J' : OneBall} (f : J ⟶ J'),
      product x J ≫ (hom x x).map f = product x J')
    (product_comp : ∀ (x : Obj) {a b c : ℝ} (hab : a < b) (hbc : b < c),
      (λ_ _).inv ≫ (product x _ ⊗ₘ product x _) ≫ comp x x x hab hbc = product x _)
    (families : ∀ x y, (embeddingChains K ∅).X ⊗ (hom x y).obj .unit ⟶ (hom x y).obj .unit)
    (families_vertex : ∀ (x y : Obj) (φ : (embeddings ∅) _⦋0⦌) {a b : ℝ} (ha : 0 ≤ a)
      (hab : a < b) (hb : b ≤ 1) (f : OneBall.unit ⟶ .mk hab),
      (∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) →
        vertexChain K φ ▷ _ ≫ families x y =
          (λ_ _).hom ≫ (hom x y).map f ≫ GluingMap.padAbove (comp x y y) (product y) hab hb ≫
            GluingMap.padBelow (comp x x y) (product x) ha (hab.trans_le hb)) :
    ∃ A : AInfinityCategory hom, A.comp = comp ∧ A.product = product ∧ A.families = families := by
  have one (x y : Obj) : vertexChain K 1 ▷ _ ≫ families x y = (λ_ _).hom :=
    (families_vertex x y 1 le_rfl zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)
  exact ⟨{ comp, comp_natural, comp_assoc, product, product_map, product_comp, families,
           families_vertex
           families_coherent x y := isCoherentAction_of_vertex (one x y)
           families_below x y z _ _ _ f := actsOnPart_of_vertex f (one x y) (one x z) _
           families_above x y z _ _ _ f := actsOnPart_of_vertex f (one y z) (one x z) _ },
    rfl, rfl, rfl⟩

variable (A : AInfinityCategory hom)

/-- A single homeomorphism acts as it does on the complexes of morphisms. -/
theorem vertexChain_families (x y : Obj) {f : OneBall.unit ⟶ .unit} {φ : (embeddings ∅) _⦋0⦌}
    (hφ : ∀ p x, φ.1 p x = f.1 x) :
    vertexChain K φ ▷ _ ≫ A.families x y = (λ_ _).hom ≫ (hom x y).map f :=
  (A.families_vertex x y φ le_rfl zero_lt_one le_rfl f fun p q =>
    congrArg Subtype.val (hφ p q)).trans (by simp)

/-- The action of the families of embeddings can be replaced by any other one in which single
embeddings act in the same way. -/
theorem exists_families_eq
    (a : ∀ x y, (embeddingChains K ∅).X ⊗ (hom x y).obj .unit ⟶ (hom x y).obj .unit)
    (ha : ∀ x y φ, vertexChain K φ ▷ _ ≫ a x y = vertexChain K φ ▷ _ ≫ A.families x y) :
    ∃ B : AInfinityCategory hom, B.comp = A.comp ∧ B.product = A.product ∧ B.families = a :=
  exists_of_vertex A.comp A.comp_natural A.comp_assoc A.product A.product_map A.product_comp a
    fun x y φ _ _ h0 hab h1 f hf => (ha x y φ).trans (A.families_vertex x y φ h0 hab h1 f hf)

/-- Gluing maps with the strict laws and an action of the families of embeddings form a right module
as soon as the single embeddings act as they should: associativity up to coherent homotopy and
compatibility with gluing follow. -/
theorem exists_rightModule_of_vertex {M : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (act : ∀ x y, GluingMap (M x) (hom x y) (M y))
    (act_natural : ∀ x y, GluingMap.IsNatural (act x y))
    (act_assoc : ∀ (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      act x y hab hbc ▷ _ ≫ act y z (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ A.comp x y z hbc hcd ≫ act x z hab (hbc.trans hcd))
    (families : ∀ x, (embeddingChains K {0}).X ⊗ (M x).obj .unit ⟶ (M x).obj .unit)
    (families_vertex : ∀ (x : Obj) (φ : (embeddings {0}) _⦋0⦌) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1)
      (f : OneBall.unit ⟶ .mk hb),
      (∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) →
        vertexChain K φ ▷ _ ≫ families x =
          (λ_ _).hom ≫ (M x).map f ≫ GluingMap.padAbove (act x x) (A.product x) hb hb') :
    ∃ R : A.RightModule M, R.act = act ∧ R.families = families := by
  have one (x : Obj) : vertexChain K 1 ▷ _ ≫ families x = (λ_ _).hom :=
    (families_vertex x 1 zero_lt_one le_rfl (𝟙 _) fun _ _ => rfl).trans (by simp)
  exact ⟨{ act, act_natural, act_assoc, families, families_vertex
           families_coherent x := isCoherentAction_of_vertex (one x)
           families_below x y _ _ _ f := actsOnPart_of_vertex f (one x) (one y) _
           families_above x y _ _ _ f :=
            actsOnPart_of_vertex f (A.vertexChain_one_families x y) (one y) _ }, rfl, rfl⟩

/-- Gluing maps with the strict laws and an action of the families of embeddings form a left module
as soon as the single embeddings act as they should: associativity up to coherent homotopy and
compatibility with gluing follow. -/
theorem exists_leftModule_of_vertex {N : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ}
    (act : ∀ x y, GluingMap (hom x y) (N y) (N x))
    (act_natural : ∀ x y, GluingMap.IsNatural (act x y))
    (act_assoc : ∀ (x y z : Obj) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d),
      A.comp x y z hab hbc ▷ _ ≫ act x z (hab.trans hbc) hcd =
        (α_ _ _ _).hom ≫ _ ◁ act y z hbc hcd ≫ act x y hab (hbc.trans hcd))
    (families : ∀ x, (embeddingChains K {1}).X ⊗ (N x).obj .unit ⟶ (N x).obj .unit)
    (families_vertex : ∀ (x : Obj) (φ : (embeddings {1}) _⦋0⦌) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
      (f : OneBall.unit ⟶ .mk ha'),
      (∀ p (x : Icc (0 : ℝ) 1), ((φ.1 p x : Icc (0 : ℝ) 1) : ℝ) = f.1 x) →
        vertexChain K φ ▷ _ ≫ families x =
          (λ_ _).hom ≫ (N x).map f ≫ GluingMap.padBelow (act x x) (A.product x) ha ha') :
    ∃ L : A.LeftModule N, L.act = act ∧ L.families = families := by
  have one (x : Obj) : vertexChain K 1 ▷ _ ≫ families x = (λ_ _).hom :=
    (families_vertex x 1 le_rfl zero_lt_one (𝟙 _) fun _ _ => rfl).trans (by simp)
  exact ⟨{ act, act_natural, act_assoc, families, families_vertex
           families_coherent x := isCoherentAction_of_vertex (one x)
           families_below x y _ _ _ f :=
            actsOnPart_of_vertex f (A.vertexChain_one_families x y) (one x) _
           families_above x y _ _ _ f := actsOnPart_of_vertex f (one y) (one x) _ }, rfl, rfl⟩

end AInfinityCategory

end PLBlob

end
