import Canon.Lemmas.Links5.Connection.Relabel
import Canon.Lemmas.Links5.Proofs.Connection.Functor

/-!
# Products of connections in the proofs and published products

## Main definitions

* `Links5.pairEdge`, `Links5.unitEdge`: the vertical edges of a product and of the trivial
  connection in both versions.
* `Links5.toPublishedCore`: the functor `Links5.toPublished` is monoidal.
-/

open CategoryTheory MonoidalCategory
open scoped Matrix ComplexConjugate

noncomputable section

namespace Links5

open Published5 Subfactor

variable {K : StringGraph} (hK : K.IsConnected) {b : K.V} (hb : K.start b)

section Edges

variable (γ δ : Subfactor.Connection K K)

/-- The vertical edges of a product of connections. -/
def pairEdge (x z : K.V) : ((connection hK hb γ).prod (connection hK hb δ)).Edge x z ≃
    (connection hK hb (γ.comp δ)).Edge x z where
  toFun p := ⟨⟨(p.2.1.1, p.2.2.1), p.2.1.2.2.trans p.2.2.2.1.symm⟩, p.2.1.2.1, p.2.2.2.2⟩
  invFun q := ⟨γ.t q.1.1.1, ⟨q.1.1.1, q.2.1, rfl⟩, ⟨q.1.1.2, q.1.2.symm, q.2.2⟩⟩
  left_inv := fun ⟨_, ⟨_, _, rfl⟩, _⟩ => rfl
  right_inv _ := rfl

theorem pairEdge_val {x y z w : K.V} (k : (pointedGraph hK hb).Edge x y)
    (m : ((connection hK hb γ).prod (connection hK hb δ)).Edge x z)
    (m' : ((connection hK hb γ).prod (connection hK hb δ)).Edge y w)
    (l : (pointedGraph hK hb).Edge z w) :
    (connection hK hb (γ.comp δ)).val k (pairEdge hK hb γ δ x z m) (pairEdge hK hb γ δ y w m') l =
      ((connection hK hb γ).prod (connection hK hb δ)).val k m m' l := by
  obtain ⟨z', ⟨e, rfl, rfl⟩, f, hf, rfl⟩ := m
  obtain ⟨w', ⟨e', rfl, rfl⟩, f', hf', rfl⟩ := m'
  show conj (γ.W e e' * δ.W f f') = ∑ _h : PLift (K.adj (γ.t e) (γ.t e')),
    conj (γ.W e e') * conj (δ.W f f')
  rw [map_mul]
  by_cases h : K.adj (γ.t e) (γ.t e')
  · exact (Fintype.sum_subsingleton (fun _ : PLift (K.adj (γ.t e) (γ.t e')) =>
      conj (γ.W e e') * conj (δ.W f f')) ⟨h⟩).symm
  · rw [γ.W_eq_zero e e' fun h' => h h'.2, map_zero, zero_mul]
    exact Finset.sum_const_zero.symm

/-- The vertical edges of the trivial connection. -/
def unitEdge (x z : K.V) : (Published5.Connection.one (pointedGraph hK hb)).Edge x z ≃
    (connection hK hb (Connection.one K)).Edge x z where
  toFun p := ⟨x, rfl, p.down⟩
  invFun q := ⟨q.2.1.symm.trans q.2.2⟩
  left_inv _ := rfl
  right_inv := fun ⟨_, rfl, _⟩ => rfl

theorem unitEdge_val {x y z w : K.V} (k : (pointedGraph hK hb).Edge x y)
    (m : (Published5.Connection.one (pointedGraph hK hb)).Edge x z)
    (m' : (Published5.Connection.one (pointedGraph hK hb)).Edge y w)
    (l : (pointedGraph hK hb).Edge z w) :
    (connection hK hb (Connection.one K)).val k (unitEdge hK hb x z m) (unitEdge hK hb y w m') l =
      (Published5.Connection.one (pointedGraph hK hb)).val k m m' l := by
  obtain ⟨rfl⟩ := m
  obtain ⟨rfl⟩ := m'
  obtain ⟨k⟩ := k
  obtain ⟨l⟩ := l
  have h : (Published5.Connection.one (pointedGraph hK hb)).val ⟨k⟩ ⟨rfl⟩ ⟨rfl⟩ ⟨l⟩ = 1 := by
    show (if (⟨k⟩ : PLift (K.adj x y)) = ⟨l⟩ then (1 : ℂ) else 0) = 1
    exact if_pos rfl
  rw [h]
  show conj (if K.adj x y then (1 : ℂ) else 0) = 1
  rw [if_pos k, map_one]

end Edges

section Tensor

variable (γ δ : Subfactor.Connection K K)

/-- The product of two connections, compared with the product of the published connections. -/
def pairField : FlatField ((connection hK hb γ).prod (connection hK hb δ))
    (connection hK hb (γ.comp δ)) :=
  relabelFlat (pairEdge hK hb γ δ) (pairEdge_val hK hb γ δ)

variable {γ δ} {γ' δ' : Subfactor.Connection K K}

theorem besideRight_pairField (c : Connection.Flat γ γ') (δ : Subfactor.Connection K K) :
    compFlat (besideRight (toFlatField hK hb c) (connection hK hb δ)) (pairField hK hb γ' δ) =
      compFlat (pairField hK hb γ δ) (toFlatField hK hb ⟨_, flat_whiskerRight_mem c.2 δ⟩) := by
  refine FlatField.ext (funext fun x => funext fun z => Matrix.ext fun n m => ?_)
  obtain ⟨n, rfl⟩ := (pairEdge hK hb γ' δ x z).surjective n
  refine ((isRelabel_relabelFlat _ _).val_compFlat _ (pairEdge hK hb γ' δ x z).injective n m).trans
    (Eq.trans ?_ ((isRelabel_relabelFlat _ _).compFlat_val _ x z _ m).symm)
  obtain ⟨y, f, e⟩ := n
  obtain ⟨y', f', e'⟩ := m
  show amplify (connection hK hb δ).Edge (blocks hK hb c.1 x) z ⟨y, f, e⟩ ⟨y', f', e'⟩ =
    if e.1 = e'.1 then c.1 f.1 f'.1 else 0
  by_cases hy : y = y'
  · subst hy
    rw [amplify_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · rw [amplify_apply_of_ne _ _ hy, if_neg fun h => hy (e.2.1.symm.trans
      ((congrArg δ.s h).trans e'.2.1))]

theorem besideLeft_pairField (γ : Subfactor.Connection K K) (c : Connection.Flat δ δ') :
    compFlat (besideLeft (connection hK hb γ) (toFlatField hK hb c)) (pairField hK hb γ δ') =
      compFlat (pairField hK hb γ δ)
        (toFlatField hK hb (SmallIndexSubfactors.flatWhiskerLeft γ δ δ' c)) := by
  refine FlatField.ext (funext fun x => funext fun z => Matrix.ext fun n m => ?_)
  obtain ⟨n, rfl⟩ := (pairEdge hK hb γ δ' x z).surjective n
  refine ((isRelabel_relabelFlat _ _).val_compFlat _ (pairEdge hK hb γ δ' x z).injective n m).trans
    (Eq.trans ?_ ((isRelabel_relabelFlat _ _).compFlat_val _ x z _ m).symm)
  obtain ⟨y, e, f⟩ := n
  obtain ⟨y', e', f'⟩ := m
  show whisker ((connection hK hb γ).Edge x) (blocks hK hb c.1) z ⟨y, e, f⟩ ⟨y', e', f'⟩ =
    if e.1 = e'.1 then c.1 f.1 f'.1 else 0
  by_cases hy : y = y'
  · subst hy
    rw [whisker_apply]
    exact if_congr Subtype.ext_iff rfl rfl
  · rw [whisker_apply_of_ne _ _ hy, if_neg fun h => hy (e.2.2.symm.trans
      ((congrArg γ.t h).trans e'.2.2))]

/-- The flat field of a bijection of vertical edges. -/
theorem isRelabel_toFlatField {σ : γ.E ≃ γ'.E} (hs : ∀ e, γ'.s (σ e) = γ.s e)
    (ht : ∀ e, γ'.t (σ e) = γ.t e) (h : relabelMat σ ∈ Connection.Flat γ γ') :
    IsRelabel (toFlatField hK hb ⟨_, h⟩) fun _ _ m =>
      ⟨σ m.1, (hs m.1).trans m.2.1, (ht m.1).trans m.2.2⟩ := fun _ _ n m => by
  by_cases h : σ m.1 = n.1
  · exact (if_pos h).trans (if_pos (Subtype.ext h)).symm
  · exact (if_neg h).trans (if_neg fun h' => h (congrArg Subtype.val h')).symm

end Tensor

section Functor

variable {γ δ : ConnCat K}

/-- The published product of connections. -/
def tensorPublished (γ δ : ConnCat K) : (toPublished hK hb).obj γ ⊗ (toPublished hK hb).obj δ ≅
    (toPublished hK hb).obj (γ ⊗ δ) :=
  relabelIso (pairEdge (K := K) hK hb γ δ) (pairEdge_val (K := K) hK hb γ δ)

/-- The published trivial connection. -/
def unitPublished : 𝟙_ (ConnectionCategory (pointedGraph hK hb)) ≅
    (toPublished hK hb).obj (𝟙_ (ConnCat K)) :=
  relabelIso (unitEdge hK hb) (unitEdge_val hK hb)

theorem tensorPublished_natural_left (f : γ ⟶ δ) (ε : ConnCat K) :
    (toPublished hK hb).map f ▷ (toPublished hK hb).obj ε ≫ (tensorPublished hK hb δ ε).hom =
      (tensorPublished hK hb γ ε).hom ≫ (toPublished hK hb).map (f ▷ ε) := by
  obtain ⟨c, rfl⟩ := exists_ofField f
  rw [ofField_whiskerRight, toPublished_map_ofField, toPublished_map_ofField]
  refine (congrArg (· ≫ _) (ofFlat_whiskerRight _ _)).trans ((ofFlat_comp _ _).trans
    (Eq.trans ?_ (ofFlat_comp _ _).symm))
  exact congrArg ofFlat (besideRight_pairField (K := K) hK hb c ε)

theorem tensorPublished_natural_right (ε : ConnCat K) (f : γ ⟶ δ) :
    (toPublished hK hb).obj ε ◁ (toPublished hK hb).map f ≫ (tensorPublished hK hb ε δ).hom =
      (tensorPublished hK hb ε γ).hom ≫ (toPublished hK hb).map (ε ◁ f) := by
  obtain ⟨c, rfl⟩ := exists_ofField f
  rw [whiskerLeft_ofField, toPublished_map_ofField, toPublished_map_ofField]
  refine (congrArg (· ≫ _) (whiskerLeft_ofFlat _ _)).trans ((ofFlat_comp _ _).trans
    (Eq.trans ?_ (ofFlat_comp _ _).symm))
  exact congrArg ofFlat (besideLeft_pairField (K := K) hK hb ε c)

theorem toPublished_associativity (γ δ ε : ConnCat K) :
    (tensorPublished hK hb γ δ).hom ▷ (toPublished hK hb).obj ε ≫
        (tensorPublished hK hb (γ ⊗ δ) ε).hom ≫ (toPublished hK hb).map (α_ γ δ ε).hom =
      (α_ _ _ _).hom ≫ (toPublished hK hb).obj γ ◁ (tensorPublished hK hb δ ε).hom ≫
        (tensorPublished hK hb γ (δ ⊗ ε)).hom := by
  rw [associator_eq_ofField, toPublished_map_ofField, associator_hom]
  refine (congrArg₂ (· ≫ ·) (ofFlat_whiskerRight _ _) (ofFlat_comp _ _)).trans
    ((ofFlat_comp _ _).trans (Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (· ≫ _)
      (whiskerLeft_ofFlat _ _))).symm))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) (ofFlat_comp _ _)).trans (ofFlat_comp _ _)).symm
  refine congrArg ofFlat (IsRelabel.eq
    (((isRelabel_relabelFlat _ _).besideRight _).comp ((isRelabel_relabelFlat _ _).comp
      (isRelabel_toFlatField (K := K) hK hb (fun _ => rfl) (fun _ => rfl) _)))
    ((isRelabel_relabelFlat _ _).comp (((isRelabel_relabelFlat _ _).besideLeft _).comp
      (isRelabel_relabelFlat _ _))) fun x z m => ?_)
  rfl

theorem toPublished_left_unitality (γ : ConnCat K) : (λ_ ((toPublished hK hb).obj γ)).hom =
    (unitPublished hK hb).hom ▷ (toPublished hK hb).obj γ ≫
      (tensorPublished hK hb (𝟙_ (ConnCat K)) γ).hom ≫ (toPublished hK hb).map (λ_ γ).hom := by
  rw [leftUnitor_eq_ofField, toPublished_map_ofField, leftUnitor_hom]
  refine Eq.trans (congrArg ofFlat ?_) ((congrArg₂ (· ≫ ·) (ofFlat_whiskerRight _ _)
    (ofFlat_comp _ _)).trans (ofFlat_comp _ _)).symm
  refine IsRelabel.eq (isRelabel_relabelFlat _ _)
    (((isRelabel_relabelFlat _ _).besideRight _).comp ((isRelabel_relabelFlat _ _).comp
      (isRelabel_toFlatField (K := K) (σ := unitLeftEdge (K := K) γ) hK hb (fun p => p.2.symm)
        (fun _ => rfl) _))) fun x z m => ?_
  obtain ⟨y, ⟨rfl⟩, m⟩ := m
  rfl

theorem toPublished_right_unitality (γ : ConnCat K) : (ρ_ ((toPublished hK hb).obj γ)).hom =
    (toPublished hK hb).obj γ ◁ (unitPublished hK hb).hom ≫
      (tensorPublished hK hb γ (𝟙_ (ConnCat K))).hom ≫ (toPublished hK hb).map (ρ_ γ).hom := by
  rw [rightUnitor_eq_ofField, toPublished_map_ofField, rightUnitor_hom]
  refine Eq.trans (congrArg ofFlat ?_) ((congrArg₂ (· ≫ ·) (whiskerLeft_ofFlat _ _)
    (ofFlat_comp _ _)).trans (ofFlat_comp _ _)).symm
  refine IsRelabel.eq (isRelabel_relabelFlat _ _)
    (((isRelabel_relabelFlat _ _).besideLeft _).comp ((isRelabel_relabelFlat _ _).comp
      (isRelabel_toFlatField (K := K) (σ := unitRightEdge (K := K) γ) hK hb (fun _ => rfl)
        (fun p => p.2) _))) fun x z m => ?_
  obtain ⟨y, m, ⟨rfl⟩⟩ := m
  rfl

end Functor

/-- **The category of connections of the proofs is a monoidal subcategory of the published one.** -/
def toPublishedCore : (toPublished hK hb).CoreMonoidal where
  εIso := unitPublished hK hb
  μIso := tensorPublished hK hb
  μIso_hom_natural_left := tensorPublished_natural_left hK hb
  μIso_hom_natural_right := tensorPublished_natural_right hK hb
  associativity := toPublished_associativity hK hb
  left_unitality := toPublished_left_unitality hK hb
  right_unitality := toPublished_right_unitality hK hb

end Links5
