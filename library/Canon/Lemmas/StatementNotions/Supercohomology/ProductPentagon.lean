import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverPentagon
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedSummands
import Canon.Lemmas.StatementNotions.Supercohomology.ProductAssociativity

/-!
# The pentagon of the product of indexed linear Gray categories

Two morphisms from linear Gray categories with the same set of objects give a morphism from the
product with this set of objects to the product `IndexedCat.over`.  The associativity `overAssoc`
becomes `IndexedCat.assocHom` under these morphisms, and so the pentagon for a fixed set of objects
gives the pentagon for `IndexedCat.assocHom`.

## Main definitions

* `IndexedCat.pair`: the morphism to the product that two morphisms give.

## Main results

* `IndexedCat.pair_comp_assocHom`: the two associativities agree.
* `IndexedCat.assocHom_pentagon`: the pentagon.
-/

universe u

open CategoryTheory HigherFusion TensorCat FurtherProofs.RelativeProduct
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification.IndexedCat

variable {k : Type u} [Field k]

/-- A linear Gray category with a fixed set of objects. -/
abbrev of {μ : Type} (A : CentralCat.{u, u} k μ (SuperVec k).1) :
    IndexedCat.{u, u} k (SuperVec k).1 := ⟨μ, A⟩

section

variable {T : IndexedCat.{u, u} k (SuperVec k).1} {μ κ : Type}
  {A A₁ A₂ : CentralCat.{u, u} k μ (SuperVec k).1} {A' A'' : CentralCat.{u, u} k κ (SuperVec k).1}

variable (T) in
/-- The morphism from the restriction along a map of the sets of objects. -/
abbrev ofReindex (a : μ → T.index) : of (T.toCentralCat.reindex a) ⟶ T := ⟨a, 𝟙 _⟩

theorem ofHom_comp (a : A ⟶ A₁) (f : of A₁ ⟶ T) :
    ofHom a ≫ f = Hom.mk (X := of A) f.onIndex (a ≫ f.toHom) := rfl

theorem comp_ofHom (f : of A ⟶ of A') (a : A' ⟶ A'') : f ≫ ofHom a =
    Hom.mk (X := of A) (Y := of A'') f.onIndex (f.toHom ≫ reindexHom f.onIndex a) := rfl

theorem ofHom_comp_ofHom (a : A ⟶ A₁) (b : A₁ ⟶ A₂) : ofHom a ≫ ofHom b = ofHom (a ≫ b) := rfl

theorem comp_ofReindex (c : μ → κ) (a : κ → T.index)
    (f : A ⟶ T.toCentralCat.reindex fun i => a (c i)) :
    Hom.mk (X := of A) (Y := of (T.toCentralCat.reindex a)) c f ≫ ofReindex T a =
      Hom.mk (fun i => a (c i)) f :=
  congrArg (Hom.mk (X := of A) fun i => a (c i)) (Category.comp_id f)

theorem isIso_of_onIndex {f : of A ⟶ of A₁} (hf : f.onIndex = id) (h : IsIso f.toHom) :
    IsIso f := by
  obtain ⟨c, a⟩ := f
  dsimp only at hf
  subst hf
  change A ⟶ A₁ at a
  change IsIso a at h
  exact ⟨ofHom (inv a), congrArg (Hom.mk id) (IsIso.hom_inv_id a),
    congrArg (Hom.mk id) (IsIso.inv_hom_id a)⟩

end

variable [IsAlgClosed k] {T V W T' V' : IndexedCat.{u, u} k (SuperVec k).1} {μ κ : Type}
  {A B D A₁ B₁ : CentralCat.{u, u} k μ (SuperVec k).1}
  {A' B' D' A'' B'' : CentralCat.{u, u} k κ (SuperVec k).1}

/-- The product of two morphisms over the same map of the sets of objects. -/
noncomputable def pairOver (c : μ → κ) (f : A ⟶ A'.reindex c) (g : B ⟶ B'.reindex c) :
    of (MultifusionClassification.over A B) ⟶ of (MultifusionClassification.over A' B') :=
  ⟨c, overReindexed c f g⟩

/-- The morphism to the product that two morphisms from the same set of objects give. -/
noncomputable def pair (f : of A ⟶ T) (g : of B ⟶ V) :
    of (MultifusionClassification.over A B) ⟶ IndexedCat.over.obj (T, V) :=
  pairOver (A' := T.toCentralCat.reindex Prod.fst) (B' := V.toCentralCat.reindex Prod.snd)
    (fun i => (f.onIndex i, g.onIndex i)) f.toHom g.toHom

theorem pairOver_comp_pair (c : μ → κ) (a : A ⟶ A'.reindex c) (b : B ⟶ B'.reindex c)
    (f : of A' ⟶ T) (g : of B' ⟶ V) :
    pairOver c a b ≫ pair f g = pair (Hom.mk c a ≫ f) (Hom.mk c b ≫ g) :=
  Hom.ext rfl (heq_of_eq (overReindexed_comp (X'' := T.toCentralCat.reindex Prod.fst)
    (Y'' := V.toCentralCat.reindex Prod.snd) c (fun i => (f.onIndex i, g.onIndex i)) a b f.toHom
      g.toHom).symm)

open scoped Prod in
theorem pair_comp_map (f : of A ⟶ T) (g : of B ⟶ V) (f' : T ⟶ T') (g' : V ⟶ V') :
    pair f g ≫ IndexedCat.over.map (f' ×ₘ g') = pair (f ≫ f') (g ≫ g') :=
  Hom.ext rfl (heq_of_eq (overReindexed_comp (X'' := T'.toCentralCat.reindex Prod.fst)
    (Y'' := V'.toCentralCat.reindex Prod.snd) (X' := T.toCentralCat.reindex Prod.fst)
      (Y' := V.toCentralCat.reindex Prod.snd) (fun i => (f.onIndex i, g.onIndex i))
        (Prod.map f'.onIndex g'.onIndex) f.toHom g.toHom (reindexHom Prod.fst f'.toHom)
          (reindexHom Prod.snd g'.toHom)).symm)

theorem ofHom_comp_pair (a : A ⟶ A₁) (b : B ⟶ B₁) (f : of A₁ ⟶ T) (g : of B₁ ⟶ V) :
    ofHom (overMap a b) ≫ pair f g = pair (ofHom a ≫ f) (ofHom b ≫ g) := by
  rw [ofHom_comp, ofHom_comp, ofHom_comp]
  exact congrArg (Hom.mk (X := of (MultifusionClassification.over A B))
    (Y := IndexedCat.over.obj (T, V)) fun i => (f.onIndex i, g.onIndex i))
      (overMap_comp_overReindexed (X' := T.toCentralCat.reindex Prod.fst)
        (Y' := V.toCentralCat.reindex Prod.snd) (fun i => (f.onIndex i, g.onIndex i)) f.toHom
          g.toHom a b)

theorem pairOver_comp_ofHom (c : μ → κ) (f : A ⟶ A'.reindex c) (g : B ⟶ B'.reindex c)
    (a : A' ⟶ A'') (b : B' ⟶ B'') : pairOver c f g ≫ ofHom (overMap a b) =
      pairOver c (f ≫ reindexHom c a) (g ≫ reindexHom c b) := by
  rw [comp_ofHom]
  exact congrArg (Hom.mk (X := of (MultifusionClassification.over A B))
    (Y := of (MultifusionClassification.over A'' B'')) c) (overReindexed_comp_overMap c f g a b)

theorem pairOver_comp_overAssoc (c : μ → κ) (f : A ⟶ A'.reindex c) (g : B ⟶ B'.reindex c)
    (h : D ⟶ D'.reindex c) :
    pairOver c (A' := MultifusionClassification.over A' B') (overReindexed c f g) h ≫
        ofHom (overAssoc A' B' D') =
      ofHom (overAssoc A B D) ≫ pairOver c (B' := MultifusionClassification.over B' D') f
        (overReindexed c g h) := by
  rw [ofHom_comp, comp_ofHom]
  exact congrArg (Hom.mk
    (X := of (MultifusionClassification.over (MultifusionClassification.over A B) D))
    (Y := of (MultifusionClassification.over A' (MultifusionClassification.over B' D'))) c)
      (overReindexed_overAssoc c f g h)

/-! ### The associativity -/

theorem pair_ofReindex (b : μ → V.index) (d : μ → W.index) :
    pair (ofReindex V b) (ofReindex W d) = Hom.mk (Y := IndexedCat.over.obj (V, W))
      (fun i => (b i, d i)) (productOverReindex (fun i => (b i, d i))
        (V.toCentralCat.reindex Prod.fst) (𝟭 _) (W.toCentralCat.reindex Prod.snd)).hom :=
  congrArg (Hom.mk (X := of _) (Y := IndexedCat.over.obj (V, W)) fun i => (b i, d i))
    ((congrArg (· ≫ _) (overMap_id _ _)).trans (Category.id_comp _))

variable (T V W) in
theorem assocHom_eq : assocHom T V W =
    ofHom (overMap (restrictFirst W.index T.toCentralCat V.toCentralCat).inv
        (𝟙 (W.toCentralCat.reindex Prod.snd))) ≫
      ofHom (overAssoc (T.toCentralCat.reindex first) (V.toCentralCat.reindex second)
        (W.toCentralCat.reindex Prod.snd)) ≫
      pair (ofReindex T first) (pair (ofReindex V second) (ofReindex W Prod.snd)) := by
  rw [ofHom_comp, ofHom_comp, pair_ofReindex]
  rfl

theorem overReindexed_comp_restrictFirst_inv {ι κ ν : Type}
    {X : CentralCat.{u, u} k ι (SuperVec k).1} {Y : CentralCat.{u, u} k κ (SuperVec k).1}
    (c : μ → (ι × κ) × ν) (f : A ⟶ X.reindex fun i => (c i).1.1)
    (g : B ⟶ Y.reindex fun i => (c i).1.2) :
    overReindexed (X' := X.reindex Prod.fst) (Y' := Y.reindex Prod.snd) (fun i => (c i).1) f g ≫
        reindexHom c (restrictFirst ν X Y).inv =
      overReindexed (X' := X.reindex first) (Y' := Y.reindex second) c f g := by
  refine (congrArg (· ≫ reindexHom c (restrictFirst ν X Y).inv)
    (overReindexed_comp_productOverReindex c (Prod.fst : (ι × κ) × ν → ι × κ)
      (X'' := X.reindex Prod.fst) (Y'' := Y.reindex Prod.snd) f g).symm).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (reindexHom_hom_inv_id c (restrictFirst ν X Y))).trans (Category.comp_id _))

section

variable (f : of A ⟶ T) (g : of B ⟶ V) (h : of D ⟶ W)

theorem pair_comp_restrictFirst_inv :
    pair (pair f g) h ≫ ofHom (overMap (restrictFirst W.index T.toCentralCat V.toCentralCat).inv
        (𝟙 (W.toCentralCat.reindex Prod.snd))) =
      pairOver (A' := MultifusionClassification.over (T.toCentralCat.reindex first)
          (V.toCentralCat.reindex second)) (B' := W.toCentralCat.reindex Prod.snd)
        (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i))
        (overReindexed (X' := T.toCentralCat.reindex first) (Y' := V.toCentralCat.reindex second)
          (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i)) f.toHom g.toHom) h.toHom := by
  rw [pair]
  refine (pairOver_comp_ofHom _ _ _ _ _).trans (congrArg₂ (pairOver _) ?_ (Category.comp_id _))
  exact overReindexed_comp_restrictFirst_inv
    (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i)) f.toHom g.toHom

theorem pairOver_comp_pair_ofReindex :
    pairOver (A' := T.toCentralCat.reindex first) (B' := MultifusionClassification.over
          (V.toCentralCat.reindex second) (W.toCentralCat.reindex Prod.snd))
        (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i)) f.toHom
        (overReindexed (X' := V.toCentralCat.reindex second) (Y' := W.toCentralCat.reindex Prod.snd)
          (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i)) g.toHom h.toHom) ≫
      pair (ofReindex T first) (pair (ofReindex V second) (ofReindex W Prod.snd)) =
        pair f (pair g h) :=
  (pairOver_comp_pair _ _ _ _ _).trans (congrArg₂ pair (comp_ofReindex _ _ _)
    ((pairOver_comp_pair _ _ _ _ _).trans
      (congrArg₂ pair (comp_ofReindex _ _ _) (comp_ofReindex _ _ _))))

/-- The associativity for a fixed set of objects becomes the associativity of `IndexedCat.over`. -/
theorem pair_comp_assocHom :
    pair (pair f g) h ≫ assocHom T V W = ofHom (overAssoc A B D) ≫ pair f (pair g h) := by
  have h₁ := pairOver_comp_overAssoc (A' := T.toCentralCat.reindex first)
    (B' := V.toCentralCat.reindex second) (D' := W.toCentralCat.reindex Prod.snd)
      (fun i => ((f.onIndex i, g.onIndex i), h.onIndex i)) f.toHom g.toHom h.toHom
  rw [assocHom_eq]
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (pair_comp_restrictFirst_inv f g h)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pairOver_comp_pair_ofReindex f g h))

end

/-! ### The pentagon -/

/-- A pentagon gives another one if their objects are joined by morphisms. -/
theorem eq_of_pentagon {C : Type*} [Category* C] {P P₁ P₂ Q₁ Q₂ R R₁ R₂ R₃ R₄ : C} {φ : P ⟶ R}
    {a₁ : R ⟶ R₁} {a₂ : R₁ ⟶ R₂} {o₁ : P ⟶ P₁} {φ₁ : P₁ ⟶ R₁} {o₂ : P₁ ⟶ P₂} {φ₂ : P₂ ⟶ R₂}
    {b₁ : R ⟶ R₃} {b₂ : R₃ ⟶ R₄} {b₃ : R₄ ⟶ R₂} {o₃ : P ⟶ Q₁} {φ₃ : Q₁ ⟶ R₃} {o₄ : Q₁ ⟶ Q₂}
    {φ₄ : Q₂ ⟶ R₄} {o₅ : Q₂ ⟶ P₂} (h₁ : φ ≫ a₁ = o₁ ≫ φ₁) (h₂ : φ₁ ≫ a₂ = o₂ ≫ φ₂)
    (h₃ : φ ≫ b₁ = o₃ ≫ φ₃) (h₄ : φ₃ ≫ b₂ = o₄ ≫ φ₄) (h₅ : φ₄ ≫ b₃ = o₅ ≫ φ₂)
    (h : o₁ ≫ o₂ = o₃ ≫ o₄ ≫ o₅) : φ ≫ a₁ ≫ a₂ = φ ≫ b₁ ≫ b₂ ≫ b₃ := by
  rw [reassoc_of% h₁, h₂, reassoc_of% h₃, reassoc_of% h₄, h₅, reassoc_of% h]

theorem isIso_overMap {a : A ⟶ A₁} {b : B ⟶ B₁} (_ : IsIso a) (_ : IsIso b) :
    IsIso (overMap a b) :=
  ⟨overMap (inv a) (inv b), by rw [← overMap_comp, IsIso.hom_inv_id, IsIso.hom_inv_id, overMap_id],
    by rw [← overMap_comp, IsIso.inv_hom_id, IsIso.inv_hom_id, overMap_id]⟩

theorem isIso_pair {f : of A ⟶ T} {g : of B ⟶ V} (hf : IsIso f.toHom) (hg : IsIso g.toHom) :
    IsIso (pair f g).toHom :=
  IsIso.comp_isIso' (isIso_overMap hf hg) (Iso.isIso_hom (productOverReindex _ _ (𝟭 _) _))

open scoped Prod in
theorem pair_comp_pentagon {Z : IndexedCat.{u, u} k (SuperVec k).1}
    {F : CentralCat.{u, u} k μ (SuperVec k).1} (f : of A ⟶ T) (g : of B ⟶ V) (h : of D ⟶ W)
    (l : of F ⟶ Z) :
    pair (pair (pair f g) h) l ≫ assocHom (IndexedCat.over.obj (T, V)) W Z ≫
        assocHom T V (IndexedCat.over.obj (W, Z)) =
      pair (pair (pair f g) h) l ≫ IndexedCat.over.map (assocHom T V W ×ₘ 𝟙 Z) ≫
        assocHom T (IndexedCat.over.obj (V, W)) Z ≫
          IndexedCat.over.map (𝟙 T ×ₘ assocHom V W Z) := by
  refine eq_of_pentagon (pair_comp_assocHom (pair f g) h l) (pair_comp_assocHom f g (pair h l))
    (o₃ := ofHom (overMap (overAssoc A B D) (𝟙 F))) (φ₃ := pair (pair f (pair g h)) l)
      (Eq.trans ?_ (ofHom_comp_pair _ _ _ _).symm) (pair_comp_assocHom f (pair g h) l)
        (o₅ := ofHom (overMap (𝟙 A) (overAssoc B D F)))
          (Eq.trans ?_ (ofHom_comp_pair _ _ _ _).symm) ?_
  · exact (pair_comp_map (pair (pair f g) h) l (assocHom T V W) (𝟙 Z)).trans (congrArg₂ pair
      (pair_comp_assocHom f g h) ((Category.comp_id l).trans (Category.id_comp l).symm))
  · exact (pair_comp_map f (pair (pair g h) l) (𝟙 T) (assocHom V W Z)).trans (congrArg₂ pair
      ((Category.comp_id f).trans (Category.id_comp f).symm) (pair_comp_assocHom g h l))
  · rw [ofHom_comp_ofHom, overAssoc_pentagon, ofHom_comp_ofHom, ofHom_comp_ofHom]

open scoped Prod in
/-- **The pentagon** of the product of indexed linear Gray categories. -/
theorem assocHom_pentagon (T V W Z : IndexedCat.{u, u} k (SuperVec k).1) :
    assocHom (IndexedCat.over.obj (T, V)) W Z ≫ assocHom T V (IndexedCat.over.obj (W, Z)) =
      IndexedCat.over.map (assocHom T V W ×ₘ 𝟙 Z) ≫ assocHom T (IndexedCat.over.obj (V, W)) Z ≫
        IndexedCat.over.map (𝟙 T ×ₘ assocHom V W Z) := by
  let φ := pair (pair (pair (ofReindex T fun i : ((T.index × V.index) × W.index) × Z.index =>
    i.1.1.1) (ofReindex V fun i => i.1.1.2)) (ofReindex W fun i => i.1.2)) (ofReindex Z Prod.snd)
  have : IsIso φ := isIso_of_onIndex (A₁ := (IndexedCat.over.obj (IndexedCat.over.obj
    (IndexedCat.over.obj (T, V), W), Z)).toCentralCat) rfl (isIso_pair (isIso_pair (isIso_pair
      inferInstance inferInstance) inferInstance) inferInstance)
  exact (cancel_epi φ).1 (pair_comp_pentagon _ _ _ _)

end FurtherProofs.MultifusionClassification.IndexedCat
