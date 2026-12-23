import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.DenseIsomorphisms
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.OverAssociativity
import Canon.Lemmas.StatementNotions.Supercohomology.IndexedUnit

/-!
# Associativity of the product of indexed linear Gray categories

The product `IndexedCat.over` of two linear Gray categories with central functors from super vector
spaces has the pairs of objects as its objects. The associativity `overAssoc` of the products with a
fixed set of objects therefore gives a morphism between the two products of three factors, over the
bijection from `(ι × κ) × μ` to `ι × (κ × μ)`. It is natural in the three factors.

## Main definitions

* `IndexedCat.assocHom T V W`: the morphism from `(T × V) × W` to `T × (V × W)`.
* `IndexedCat.assoc V W`: the natural transformation of these for all `T`.

## Main results

* `IndexedCat.isDenseEmbedding_assocTo`: these morphisms are dense embeddings.
* `IndexedCat.assocHom_naturality`: they are natural in the three factors.
-/

universe u

open CategoryTheory HigherFusion TensorCat FurtherProofs.RelativeProduct
open HigherFusion.CentralCat (reindexHom)

namespace FurtherProofs.MultifusionClassification.IndexedCat

/-- A square and a hexagon side by side. -/
theorem comp_eq_of_hexagon {C : Type*} [Category* C] {A B B' D D' F F' G : C} {u : A ⟶ B}
    {r : B ⟶ D} {R : D ⟶ F} {s : F ⟶ G} {a' : B ⟶ B'} {r' : B' ⟶ D'} {R' : D' ⟶ G} {a : A ⟶ F'}
    {v : F' ⟶ B'} {x : A ⟶ D} {y : F' ⟶ D'} (h₁ : x = u ≫ r) (h₂ : y = v ≫ r')
    (h₃ : r ≫ R ≫ s = a' ≫ r' ≫ R') (h₄ : u ≫ a' = a ≫ v) :
    (x ≫ R) ≫ s = a ≫ y ≫ R' := by
  rw [h₁, h₂, Category.assoc, Category.assoc, h₃, reassoc_of% h₄, Category.assoc]

/-- A square with two isomorphisms. -/
theorem comp_eq_inv_comp {C : Type*} [Category* C] {A A' B D : C} {σ : A ≅ A'} {a : A' ⟶ D}
    {b : A ⟶ B} {s : B ⟶ D} {s' : D ⟶ B} (h : σ.hom ≫ a = b ≫ s) (hs : s ≫ s' = 𝟙 B) :
    a ≫ s' = σ.inv ≫ b := by
  rw [Iso.eq_inv_comp, reassoc_of% h, hs, Category.comp_id]

section

variable {k : Type u} [Field k]

theorem reindexHom_comp_comp {κ μ : Type} {X Y Z Z' : CentralCat.{u, u} k κ (SuperVec k).1}
    (c : μ → κ) (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ Z') :
    reindexHom c (f ≫ g ≫ h) = reindexHom c f ≫ reindexHom c g ≫ reindexHom c h := rfl

theorem reindexHom_hom_inv_id {κ μ : Type} {X Y : CentralCat.{u, u} k κ (SuperVec k).1} (c : μ → κ)
    (e : X ≅ Y) : reindexHom c e.hom ≫ reindexHom c e.inv = 𝟙 (X.reindex c) :=
  congrArg (reindexHom c) e.hom_inv_id

end

variable {k : Type u} [Field k] [IsAlgClosed k]

section

variable {κ μ : Type} {X Y Z : CentralCat.{u, u} k μ (SuperVec k).1}
  {X' Y' Z' : CentralCat.{u, u} k κ (SuperVec k).1} (c : μ → κ) (f : X ⟶ X'.reindex c)
  (g : Y ⟶ Y'.reindex c) (h : Z ⟶ Z'.reindex c)

theorem overReindexed_overAssoc :
    overReindexed c (X' := MultifusionClassification.over X' Y') (overReindexed c f g) h ≫
      reindexHom c (overAssoc X' Y' Z') =
    overAssoc X Y Z ≫ overReindexed c (Y' := MultifusionClassification.over Y' Z') f
      (overReindexed c g h) := by
  refine comp_eq_of_hexagon (C := CentralCat.{u, u} k μ (SuperVec k).1) ?_ ?_
    (overAssoc_reindex c X' Y' Z') (overAssoc_naturality f g h)
  · exact (congrArg (overMap _) (Category.comp_id h).symm).trans (overMap_comp _ _ _ _)
  · exact (congrArg (overMap · _) (Category.comp_id f).symm).trans (overMap_comp _ _ _ _)

omit h in
theorem overReindexed_comp_overMap {X'' Y'' : CentralCat.{u, u} k κ (SuperVec k).1} (f' : X' ⟶ X'')
    (g' : Y' ⟶ Y'') : overReindexed c f g ≫ reindexHom c (overMap f' g') =
      overReindexed c (f ≫ reindexHom c f') (g ≫ reindexHom c g') := by
  have h : overMap (reindexHom c f') (reindexHom c g') ≫ (productOverReindex c X'' (𝟭 _) Y'').hom =
      (productOverReindex c X' (𝟭 _) Y').hom ≫ reindexHom c (overMap f' g') :=
    productOverReindex_naturality c _ (overIdentity f') g'
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (overMap_comp _ _ _ _).symm)))

omit h in
theorem overMap_comp_overReindexed {X₀ Y₀ : CentralCat.{u, u} k μ (SuperVec k).1} (f₀ : X₀ ⟶ X)
    (g₀ : Y₀ ⟶ Y) : overMap f₀ g₀ ≫ overReindexed c f g =
      overReindexed c (f₀ ≫ f) (g₀ ≫ g) :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (overMap_comp _ _ _ _).symm)

end

section

variable {ι κ μ : Type} {X Y : CentralCat.{u, u} k μ (SuperVec k).1}
  {X' Y' : CentralCat.{u, u} k κ (SuperVec k).1} {X'' Y'' : CentralCat.{u, u} k ι (SuperVec k).1}
  (c : μ → κ) (d : κ → ι)

theorem productOverReindex_comp_overReindexed (f : X' ⟶ X''.reindex d) (g : Y' ⟶ Y''.reindex d) :
    (productOverReindex c X' (𝟭 _) Y').hom ≫ reindexHom c (overReindexed d f g) =
      overReindexed (X' := X'') (Y' := Y'') (d ∘ c) (reindexHom c f) (reindexHom c g) := by
  have h := overReindexed_comp c d (𝟙 (X'.reindex c)) (𝟙 (Y'.reindex c)) f g
  have h' : overReindexed c (𝟙 (X'.reindex c)) (𝟙 (Y'.reindex c)) =
      (productOverReindex c X' (𝟭 _) Y').hom :=
    (congrArg (· ≫ _) (overMap_id _ _)).trans (Category.id_comp _)
  exact (congrArg (· ≫ _) h'.symm).trans (h.symm.trans (congrArg₂ (overReindexed _)
    (Category.id_comp _) (Category.id_comp _)))

theorem overReindexed_comp_productOverReindex (f : X ⟶ (X''.reindex d).reindex c)
    (g : Y ⟶ (Y''.reindex d).reindex c) :
    overReindexed c f g ≫ reindexHom c (productOverReindex d X'' (𝟭 _) Y'').hom =
      overReindexed (X' := X'') (Y' := Y'') (d ∘ c) f g := by
  have h := overReindexed_comp c d f g (𝟙 (X''.reindex d)) (𝟙 (Y''.reindex d))
  have h' : overReindexed d (𝟙 (X''.reindex d)) (𝟙 (Y''.reindex d)) =
      (productOverReindex d X'' (𝟭 _) Y'').hom :=
    (congrArg (· ≫ _) (overMap_id _ _)).trans (Category.id_comp _)
  exact (congrArg (fun a => _ ≫ reindexHom c a) h'.symm).trans (h.symm.trans
    (congrArg₂ (overReindexed _) (Category.comp_id _) (Category.comp_id _)))

end

section

variable {ι ι' κ κ' μ μ' : Type}

/-- The first element of a triple. -/
abbrev first (i : (ι × κ) × μ) : ι := i.1.1

/-- The second element of a triple. -/
abbrev second (i : (ι × κ) × μ) : κ := i.1.2

/-- The second and the third element of a triple. -/
abbrev lastTwo (i : (ι × κ) × μ) : κ × μ := (i.1.2, i.2)

variable (T : CentralCat.{u, u} k ι (SuperVec k).1) (V : CentralCat.{u, u} k κ (SuperVec k).1)
  (W : CentralCat.{u, u} k μ (SuperVec k).1)

variable (μ) in
/-- The restriction of a product to triples of objects. -/
noncomputable abbrev restrictFirst :
    MultifusionClassification.over (T.reindex (first : (ι × κ) × μ → ι))
      (V.reindex (second : (ι × κ) × μ → κ)) ≅
    (MultifusionClassification.over (T.reindex Prod.fst) (V.reindex Prod.snd)).reindex
      (Prod.fst : (ι × κ) × μ → ι × κ) :=
  productOverReindex (Prod.fst : (ι × κ) × μ → ι × κ) (T.reindex Prod.fst) (𝟭 _)
    (V.reindex Prod.snd)

/-- The associator of products over super vector spaces, on triples of objects. -/
noncomputable def assocTo : MultifusionClassification.over
    ((MultifusionClassification.over (T.reindex Prod.fst) (V.reindex Prod.snd)).reindex
      (Prod.fst : (ι × κ) × μ → ι × κ)) (W.reindex Prod.snd) ⟶
    (MultifusionClassification.over (T.reindex Prod.fst) ((MultifusionClassification.over
      (V.reindex Prod.fst) (W.reindex Prod.snd)).reindex Prod.snd)).reindex
        (Equiv.prodAssoc ι κ μ) :=
  overMap (restrictFirst μ T V).inv (𝟙 (W.reindex Prod.snd)) ≫
    overAssoc (T.reindex first) (V.reindex second) (W.reindex Prod.snd) ≫
      overReindexed (X' := T.reindex Prod.fst) (Y' := (MultifusionClassification.over
        (V.reindex Prod.fst) (W.reindex Prod.snd)).reindex Prod.snd) (Equiv.prodAssoc ι κ μ)
        (𝟙 (T.reindex first)) (productOverReindex lastTwo (V.reindex Prod.fst) (𝟭 _)
          (W.reindex Prod.snd)).hom

variable {T V W} {T' : CentralCat.{u, u} k ι' (SuperVec k).1}
  {V' : CentralCat.{u, u} k κ' (SuperVec k).1} {W' : CentralCat.{u, u} k μ' (SuperVec k).1}
  (r : ι → ι') (s : κ → κ') (t : μ → μ') (f : T ⟶ T'.reindex r) (g : V ⟶ V'.reindex s)
  (h : W ⟶ W'.reindex t)

theorem restrictFirst_naturality :
    reindexHom (Prod.fst : (ι × κ) × μ → ι × κ) (overReindexed (X' := T'.reindex Prod.fst)
      (Y' := V'.reindex Prod.snd) (Prod.map r s) (reindexHom (Prod.fst : ι × κ → ι) f)
        (reindexHom (Prod.snd : ι × κ → κ) g)) ≫
      reindexHom (Prod.map (Prod.map r s) t) (restrictFirst μ' T' V').inv =
    (restrictFirst μ T V).inv ≫ overReindexed (X' := T'.reindex first) (Y' := V'.reindex second)
      (Prod.map (Prod.map r s) t) (reindexHom (first : (ι × κ) × μ → ι) f)
        (reindexHom (second : (ι × κ) × μ → κ) g) := by
  refine comp_eq_inv_comp (s := reindexHom (Prod.map (Prod.map r s) t)
    (restrictFirst μ' T' V').hom) ?_ (reindexHom_hom_inv_id _ (restrictFirst μ' T' V'))
  exact (productOverReindex_comp_overReindexed (Prod.fst : (ι × κ) × μ → ι × κ) (Prod.map r s)
    (X'' := T'.reindex Prod.fst) (Y'' := V'.reindex Prod.snd)
      (reindexHom (Prod.fst : ι × κ → ι) f) (reindexHom (Prod.snd : ι × κ → κ) g)).trans
    (overReindexed_comp_productOverReindex (Prod.map (Prod.map r s) t)
      (Prod.fst : (ι' × κ') × μ' → ι' × κ') (X'' := T'.reindex Prod.fst)
        (Y'' := V'.reindex Prod.snd) (reindexHom (first : (ι × κ) × μ → ι) f)
          (reindexHom (second : (ι × κ) × μ → κ) g)).symm

/-- The first three steps of a composite, one after the other. -/
theorem comp_eq_of_steps {C : Type*} [Category* C] {A A₁ A₂ A₃ B B₁ B₂ : C} {a : A ⟶ B}
    {p : B ⟶ B₁} {q : B₁ ⟶ B₂} {s : B₂ ⟶ A₃} {a₁ : A₁ ⟶ B₁} {a₂ : A₂ ⟶ B₂} {p' : A ⟶ A₁}
    {q' : A₁ ⟶ A₂} {s' : A₂ ⟶ A₃} (h₁ : a ≫ p = p' ≫ a₁) (h₂ : a₁ ≫ q = q' ≫ a₂)
    (h₃ : a₂ ≫ s = s') : a ≫ p ≫ q ≫ s = p' ≫ q' ≫ s' := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

theorem overReindexed_comp_restrictFirst :
    overReindexed (X' := (MultifusionClassification.over (T'.reindex Prod.fst)
        (V'.reindex Prod.snd)).reindex Prod.fst) (Y' := W'.reindex Prod.snd)
      (Prod.map (Prod.map r s) t)
      (reindexHom (Prod.fst : (ι × κ) × μ → ι × κ) (overReindexed (X' := T'.reindex Prod.fst)
        (Y' := V'.reindex Prod.snd) (Prod.map r s) (reindexHom (Prod.fst : ι × κ → ι) f)
          (reindexHom (Prod.snd : ι × κ → κ) g))) (reindexHom (Prod.snd : (ι × κ) × μ → μ) h) ≫
      reindexHom (Prod.map (Prod.map r s) t)
        (overMap (restrictFirst μ' T' V').inv (𝟙 (W'.reindex Prod.snd))) =
    overMap (restrictFirst μ T V).inv (𝟙 (W.reindex Prod.snd)) ≫
      overReindexed (X' := MultifusionClassification.over (T'.reindex first) (V'.reindex second))
        (Y' := W'.reindex Prod.snd) (Prod.map (Prod.map r s) t) (overReindexed
          (X' := T'.reindex first) (Y' := V'.reindex second) (Prod.map (Prod.map r s) t)
          (reindexHom (first : (ι × κ) × μ → ι) f) (reindexHom (second : (ι × κ) × μ → κ) g))
        (reindexHom (Prod.snd : (ι × κ) × μ → μ) h) :=
  (overReindexed_comp_overMap _ _ _ _ _).trans ((congrArg₂ (overReindexed _)
    (restrictFirst_naturality r s t f g)
      ((Category.comp_id _).trans (Category.id_comp _).symm)).trans
        (overMap_comp_overReindexed _ _ _ _ _).symm)

theorem overReindexed_comp_lastTwo :
    overReindexed (X' := V'.reindex second) (Y' := W'.reindex Prod.snd)
      (Prod.map (Prod.map r s) t) (reindexHom (second : (ι × κ) × μ → κ) g)
        (reindexHom (Prod.snd : (ι × κ) × μ → μ) h) ≫ reindexHom (Prod.map (Prod.map r s) t)
          (productOverReindex (lastTwo : (ι' × κ') × μ' → κ' × μ') (V'.reindex Prod.fst) (𝟭 _)
            (W'.reindex Prod.snd)).hom =
      (productOverReindex (lastTwo : (ι × κ) × μ → κ × μ) (V.reindex Prod.fst) (𝟭 _)
        (W.reindex Prod.snd)).hom ≫ reindexHom (lastTwo : (ι × κ) × μ → κ × μ) (overReindexed
          (X' := V'.reindex Prod.fst) (Y' := W'.reindex Prod.snd) (Prod.map s t)
            (reindexHom (Prod.fst : κ × μ → κ) g) (reindexHom (Prod.snd : κ × μ → μ) h)) :=
  (overReindexed_comp_productOverReindex (Prod.map (Prod.map r s) t)
    (lastTwo : (ι' × κ') × μ' → κ' × μ') (X'' := V'.reindex Prod.fst) (Y'' := W'.reindex Prod.snd)
      (reindexHom (second : (ι × κ) × μ → κ) g) (reindexHom (Prod.snd : (ι × κ) × μ → μ) h)).trans
    (productOverReindex_comp_overReindexed (lastTwo : (ι × κ) × μ → κ × μ) (Prod.map s t)
      (X'' := V'.reindex Prod.fst) (Y'' := W'.reindex Prod.snd)
        (reindexHom (Prod.fst : κ × μ → κ) g) (reindexHom (Prod.snd : κ × μ → μ) h)).symm

variable {r s t} in
theorem overReindexed_comp_prodAssoc {A : CentralCat.{u, u} k (κ × μ) (SuperVec k).1}
    {A' : CentralCat.{u, u} k (κ' × μ') (SuperVec k).1}
    {B : CentralCat.{u, u} k ((ι × κ) × μ) (SuperVec k).1}
    {B' : CentralCat.{u, u} k ((ι' × κ') × μ') (SuperVec k).1} {R : B ⟶ A.reindex lastTwo}
    {R' : B' ⟶ A'.reindex lastTwo} {u : B ⟶ B'.reindex (Prod.map (Prod.map r s) t)}
    {v : A ⟶ A'.reindex (Prod.map s t)} (h : u ≫ reindexHom (Prod.map (Prod.map r s) t) R' =
      R ≫ reindexHom (lastTwo : (ι × κ) × μ → κ × μ) v) :
    overReindexed (X' := T'.reindex first) (Prod.map (Prod.map r s) t)
        (reindexHom (first : (ι × κ) × μ → ι) f) u ≫
      reindexHom (Prod.map (Prod.map r s) t) (overReindexed (X' := T'.reindex Prod.fst)
        (Y' := A'.reindex Prod.snd) (Equiv.prodAssoc ι' κ' μ') (𝟙 (T'.reindex first)) R') =
    overReindexed (X' := T.reindex Prod.fst) (Y' := A.reindex Prod.snd) (Equiv.prodAssoc ι κ μ)
        (𝟙 (T.reindex first)) R ≫
      reindexHom (Equiv.prodAssoc ι κ μ) (overReindexed (X' := T'.reindex Prod.fst)
        (Y' := A'.reindex Prod.snd) (Prod.map r (Prod.map s t))
          (reindexHom (Prod.fst : ι × (κ × μ) → ι) f)
            (reindexHom (Prod.snd : ι × (κ × μ) → κ × μ) v)) := by
  refine (overReindexed_comp (Prod.map (Prod.map r s) t) (Equiv.prodAssoc ι' κ' μ')
    (X'' := T'.reindex Prod.fst) (Y'' := A'.reindex Prod.snd) _ _ _ _).symm.trans ?_
  refine (congrArg₂ (overReindexed _) ?_ ?_).trans (overReindexed_comp (Equiv.prodAssoc ι κ μ)
    (Prod.map r (Prod.map s t)) (X'' := T'.reindex Prod.fst) (Y'' := A'.reindex Prod.snd) _ _ _ _)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact h

theorem assocTo_naturality :
    overReindexed (X' := (MultifusionClassification.over (T'.reindex Prod.fst)
        (V'.reindex Prod.snd)).reindex Prod.fst) (Y' := W'.reindex Prod.snd)
      (Prod.map (Prod.map r s) t)
      (reindexHom (Prod.fst : (ι × κ) × μ → ι × κ) (overReindexed (X' := T'.reindex Prod.fst)
        (Y' := V'.reindex Prod.snd) (Prod.map r s) (reindexHom (Prod.fst : ι × κ → ι) f)
          (reindexHom (Prod.snd : ι × κ → κ) g))) (reindexHom (Prod.snd : (ι × κ) × μ → μ) h) ≫
      reindexHom (Prod.map (Prod.map r s) t) (assocTo T' V' W') =
    assocTo T V W ≫ reindexHom (Equiv.prodAssoc ι κ μ) (overReindexed (X' := T'.reindex Prod.fst)
      (Y' := (MultifusionClassification.over (V'.reindex Prod.fst) (W'.reindex Prod.snd)).reindex
        Prod.snd) (Prod.map r (Prod.map s t)) (reindexHom (Prod.fst : ι × (κ × μ) → ι) f)
          (reindexHom (Prod.snd : ι × (κ × μ) → κ × μ) (overReindexed (X' := V'.reindex Prod.fst)
            (Y' := W'.reindex Prod.snd) (Prod.map s t) (reindexHom (Prod.fst : κ × μ → κ) g)
              (reindexHom (Prod.snd : κ × μ → μ) h)))) :=
  (congrArg (_ ≫ ·) (reindexHom_comp_comp _ _ _ _)).trans
    ((comp_eq_of_steps (overReindexed_comp_restrictFirst r s t f g h)
      (overReindexed_overAssoc (Prod.map (Prod.map r s) t) (X' := T'.reindex first)
        (Y' := V'.reindex second) (Z' := W'.reindex Prod.snd)
        (reindexHom (first : (ι × κ) × μ → ι) f) (reindexHom (second : (ι × κ) × μ → κ) g)
          (reindexHom (Prod.snd : (ι × κ) × μ → μ) h))
      (overReindexed_comp_prodAssoc f (overReindexed_comp_lastTwo r s t g h))).trans
        ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))

end

theorem isDenseEmbedding_overReindexed {κ μ : Type} {X Y : CentralCat.{u, u} k μ (SuperVec k).1}
    {X' Y' : CentralCat.{u, u} k κ (SuperVec k).1} {c : μ → κ} {f : X ⟶ X'.reindex c}
    {g : Y ⟶ Y'.reindex c} (hf : IsDenseEmbedding f.functor) (hg : IsDenseEmbedding g.functor) :
    IsDenseEmbedding (overReindexed c f g).functor :=
  (isDenseEmbedding_overMap hf hg).comp (isDenseEmbedding_centralHom
    (productOverReindex c X' (𝟭 _) Y'))

theorem isDenseEmbedding_assocTo {ι κ μ : Type} (T : CentralCat.{u, u} k ι (SuperVec k).1)
    (V : CentralCat.{u, u} k κ (SuperVec k).1) (W : CentralCat.{u, u} k μ (SuperVec k).1) :
    IsDenseEmbedding (assocTo T V W).functor :=
  (isDenseEmbedding_overMap (isDenseEmbedding_centralHom (restrictFirst μ T V).symm)
    (isDenseEmbedding_id _)).comp ((isDenseEmbedding_overAssoc _ _ _).comp
      (isDenseEmbedding_overReindexed (isDenseEmbedding_id _)
        (isDenseEmbedding_centralHom (productOverReindex _ _ _ _))))

/-- The associator of products over super vector spaces, for three factors. -/
noncomputable def assocHom (T V W : IndexedCat.{u, u} k (SuperVec k).1) :
    IndexedCat.over.obj (IndexedCat.over.obj (T, V), W) ⟶
      IndexedCat.over.obj (T, IndexedCat.over.obj (V, W)) :=
  ⟨Equiv.prodAssoc _ _ _, assocTo T.toCentralCat V.toCentralCat W.toCentralCat⟩

open scoped Prod in
theorem assocHom_naturality {T T' V V' W W' : IndexedCat.{u, u} k (SuperVec k).1} (f : T ⟶ T')
    (g : V ⟶ V') (h : W ⟶ W') :
    IndexedCat.over.map (IndexedCat.over.map (f ×ₘ g) ×ₘ h) ≫ assocHom T' V' W' =
      assocHom T V W ≫ IndexedCat.over.map (f ×ₘ IndexedCat.over.map (g ×ₘ h)) :=
  comp_eq_comp rfl (heq_of_eq (assocTo_naturality f.onIndex g.onIndex h.onIndex f.toHom g.toHom
    h.toHom))

open scoped Prod in
/-- The associator of products over super vector spaces, natural in the first factor. -/
noncomputable def assoc (V W : IndexedCat.{u, u} k (SuperVec k).1) :
    Prod.sectL _ V ⋙ IndexedCat.over ⋙ Prod.sectL _ W ⋙ IndexedCat.over ⟶
      Prod.sectL _ (IndexedCat.over.obj (V, W)) ⋙ IndexedCat.over where
  app T := assocHom T V W
  naturality _ _ f := (assocHom_naturality f (𝟙 V) (𝟙 W)).trans (congrArg (fun a =>
    assocHom _ V W ≫ IndexedCat.over.map (f ×ₘ a)) (IndexedCat.over.map_id (V, W)))

end FurtherProofs.MultifusionClassification.IndexedCat
