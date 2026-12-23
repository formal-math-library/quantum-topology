/-
Conjugation of the trees of routes in the link of a vertex.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.WalkSum

/-!
# Trees conjugated by an object

An object `κ` on the right of the trees of the link of a vertex is absorbed by chosen morphisms
`X u c ⊗ κ ⟶ X u c'` and back, one pair of families at every vertex of the link.  The tree of a
labelling, conjugated at its two ends, becomes a combination of trees of labellings of the same
route, whose coefficients are sums of products of the coefficients of the single vectors.  As the
conjugation at the ends commutes with whatever acts on the word, these coefficients commute with
the coefficients of every morphism that carries the trees of one route to those of another.

## Main definitions

* `ShortProofs.TuraevViroExtended.LinkData.Conjugation`: the families and their coefficients.
* `ShortProofs.TuraevViroExtended.LinkData.Conjugation.treeCoeff`: the coefficients on a route.

## Main results

* `ShortProofs.TuraevViroExtended.LinkData.Conjugation.conj_tree`: the conjugated tree.
* `ShortProofs.TuraevViroExtended.LinkData.Conjugation.sum_treeCoeff_mul`: the coefficients
  commute with those of a morphism of words.
-/

universe w v u uJ uI uT uX

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory Route

namespace LinkData

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {U : Type} [DecidableEq U] {J : Type uJ} [Fintype J]
  {I : Type uI} [Fintype I] [DecidableEq I] {T : Type uT}

open Classical in
/-- Families of morphisms that absorb an object at the vertices of a link, complete and
orthogonal, with the coefficients of the vectors that they conjugate. -/
structure Conjugation (D : LinkData k C U J I T) (κ : C) where
  /-- The members of the family at a vertex between two colours. -/
  Idx : U → J → J → Type uX
  [fintype : ∀ u c c', Fintype (Idx u c c')]
  /-- The morphisms that absorb the object. -/
  inj : ∀ {u c c'}, Idx u c c' → (D.vertexObj u c ⊗ κ ⟶ D.vertexObj u c')
  /-- The morphisms back. -/
  proj : ∀ {u c c'}, Idx u c c' → (D.vertexObj u c' ⟶ D.vertexObj u c ⊗ κ)
  complete : ∀ u c, ∑ c', D.dim c' • ∑ ε : Idx u c c', inj ε ≫ proj ε = 𝟙 _
  proj_inj : ∀ {u c c'} (β α : Idx u c c'),
    proj β ≫ inj α = if β = α then (D.dim c')⁻¹ • 𝟙 _ else 0
  proj_inj_of_ne : ∀ {u c c' c''} (β : Idx u c c') (α : Idx u c c''), c' ≠ c'' →
    proj β ≫ inj α = 0
  /-- The coefficient of a vector in a conjugated vector. -/
  coeff : ∀ {u v c b c' b'}, Idx v b b' → Idx u c c' → I → I → k
  conj_node : ∀ {u v c b c' b'} (β : Idx v b b') (α : Idx u c c'), ∀ i ∈ D.states u v c b,
    proj β ≫ D.node u v c b i ▷ κ ≫ (α_ _ _ _).hom ≫ D.edgeObj u v ◁ inj α =
      ∑ i' ∈ D.states u v c' b', coeff β α i i' • D.node u v c' b' i'

namespace Conjugation

variable {D : LinkData k C U J I T} {κ : C} (G : D.Conjugation κ)

/-- The families of a conjugation are finite. -/
instance (u : U) (c c' : J) : Fintype (G.Idx u c c') :=
  G.fintype u c c'

open Classical in
/-- The coefficient of one labelling of a route in another, conjugated at its two ends. -/
def treeCoeff : ∀ {p a : U} (γ : Route U p a) {b c b' c' : J},
    D.Lab γ b c → D.Lab γ b' c' → G.Idx p b b' → G.Idx a c c' → k
  | _, _, _, _, _, _, _, .nil _ b, .nil _ b', β, α => if β = α then (D.dim b')⁻¹ else 0
  | _, _, _, _, _, _, _, .cons (u := u) (γ := γ) c i x, .cons c' i' x', β, α =>
    D.dim c' * ∑ ε : G.Idx u c c', G.coeff β ε i i' * treeCoeff γ x x' ε α

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **A conjugated tree** is the combination of the trees of the labellings of its route with
the coefficients `treeCoeff`. -/
theorem conj_tree {p a : U} {γ : Route U p a} {b c : J} (x : D.Lab γ b c) {b' c' : J}
    (β : G.Idx p b b') (α : G.Idx a c c') :
    G.proj β ≫ D.tree γ x ▷ κ ≫ (α_ _ _ _).hom ≫ D.word γ ◁ G.inj α =
      ∑ x' : D.Lab γ b' c', G.treeCoeff γ x x' β α • D.tree γ x' := by
  classical
  induction x generalizing b' c' with
  | nil u b =>
    have h : G.proj β ≫ D.tree (.nil u) (Lab.nil u b : D.Lab _ b b) ▷ κ ≫ (α_ _ _ _).hom ≫
        D.word (.nil u) ◁ G.inj α = (G.proj β ≫ G.inj α) ≫ (λ_ _).inv := by
      simp only [tree, word, Category.assoc]
      rw [leftUnitor_inv_naturality]
      monoidal
    rw [h]
    rcases eq_or_ne b' c' with rfl | hne
    · rw [Finset.sum_eq_single (Lab.nil u b' : D.Lab _ b' b') (fun y _ hy => absurd
        (by cases y; rfl) hy) (fun h => absurd (Finset.mem_univ _) h)]
      rw [G.proj_inj, treeCoeff]
      split_ifs
      · exact Eq.trans (Linear.smul_comp _ _ _ _ _ _) (congrArg _ (Category.id_comp _))
      · exact Limits.zero_comp.trans (zero_smul k _).symm
    · rw [G.proj_inj_of_ne β α hne, Limits.zero_comp]
      exact (Finset.sum_eq_zero fun y _ => absurd (by cases y; rfl) hne).symm
  | @cons u a v γ b c d i x ih =>
    have h : G.proj β ≫ D.tree (.cons v γ) (Lab.cons d i x : D.Lab _ b c) ▷ κ ≫
        (α_ _ _ _).hom ≫ D.word (.cons v γ) ◁ G.inj α =
        (G.proj β ≫ D.node u v d b i ▷ κ ≫ (α_ _ _ _).hom) ≫
          D.edgeObj u v ◁ (𝟙 (D.vertexObj u d ⊗ κ) ≫ D.tree γ x ▷ κ ≫ (α_ _ _ _).hom ≫
            D.word γ ◁ G.inj α) ≫ (α_ _ _ _).inv := by
      simp only [tree, word, Category.id_comp, Category.assoc]
      monoidal
    rw [h, ← G.complete u d]
    simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc, ih,
      whiskerLeft_sum, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_comp,
      Preadditive.comp_sum, Linear.comp_smul, Finset.smul_sum, smul_smul]
    rw [← (labConsEquiv γ b' c').symm.sum_comp, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Fintype.sum_prod_type]
    have hn : ∀ (ε : G.Idx u d d') (y : D.Lab γ d' c'),
        G.proj β ≫ D.node u v d b i ▷ κ ≫ (α_ _ _ _).hom ≫ D.edgeObj u v ◁ G.inj ε ≫
            D.edgeObj u v ◁ D.tree γ y ≫ (α_ _ _ _).inv =
          ∑ i' : D.states u v d' b', G.coeff β ε i i' •
            (D.node u v d' b' i' ≫ D.edgeObj u v ◁ D.tree γ y ≫ (α_ _ _ _).inv) :=
        fun ε y => by
      have hc := congrArg (· ≫ D.edgeObj u v ◁ D.tree γ y ≫ (α_ _ _ _).inv)
        (G.conj_node β ε i i.2)
      rw [← Finset.sum_coe_sort (D.states u v d' b')] at hc
      simp only [Category.assoc, Preadditive.sum_comp, Linear.smul_comp] at hc
      exact hc
    simp only [hn, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [← Finset.sum_smul]
    refine congrArg (· • _) ?_
    refine Eq.trans ?_ (Finset.mul_sum _ _ _).symm
    exact Finset.sum_congr rfl fun ε _ => by ring

/-- **The coefficients of a conjugation commute** with those of a morphism of words that carries
trees to trees, when the trees of the second route are independent. -/
theorem sum_treeCoeff_mul {p a : U} {γ γ' : Route U p a} (T₀ : D.word γ ⟶ D.word γ')
    (M : ∀ b c, D.Lab γ b c → D.Lab γ' b c → k)
    (hM : ∀ b c (x : D.Lab γ b c), D.tree γ x ≫ T₀ ▷ D.vertexObj a c =
      ∑ z, M b c x z • D.tree γ' z)
    (hindep : ∀ b c (f : D.Lab γ' b c → k), ∑ z, f z • D.tree γ' z = 0 → f = 0)
    {b c b' c' : J} (β : G.Idx p b b') (α : G.Idx a c c') (x : D.Lab γ b c)
    (z' : D.Lab γ' b' c') :
    ∑ x', G.treeCoeff γ x x' β α * M b' c' x' z' =
      ∑ z, M b c x z * G.treeCoeff γ' z z' β α := by
  have h1 : G.proj β ≫ (D.tree γ x ≫ T₀ ▷ D.vertexObj a c) ▷ κ ≫ (α_ _ _ _).hom ≫
      D.word γ' ◁ G.inj α =
      (G.proj β ≫ D.tree γ x ▷ κ ≫ (α_ _ _ _).hom ≫ D.word γ ◁ G.inj α) ≫
        T₀ ▷ D.vertexObj a c' := by
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left_assoc, ← whisker_exchange]
  rw [hM, G.conj_tree x β α] at h1
  simp only [sum_whiskerRight, MonoidalLinear.smul_whiskerRight, Preadditive.sum_comp,
    Preadditive.comp_sum, Linear.smul_comp, Linear.comp_smul, G.conj_tree, hM, Finset.smul_sum,
    smul_smul] at h1
  rw [Finset.sum_comm] at h1
  conv_rhs at h1 => rw [Finset.sum_comm]
  simp only [← Finset.sum_smul] at h1
  have h2 := hindep b' c' (fun z'' => ∑ x', G.treeCoeff γ x x' β α * M b' c' x' z'' -
    ∑ z, M b c x z * G.treeCoeff γ' z z'' β α) (by
      simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self])
  exact sub_eq_zero.1 (congrFun h2 z')

end Conjugation

end LinkData

end ShortProofs.TuraevViroExtended
