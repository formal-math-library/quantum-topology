/-
Functors that carry labelled products to labelled products are compatible with tensor products.
-/
import Canon.Lemmas.CategoryTheory.SpanLabels
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Comparison of tensor products on labels

Let the objects and the morphisms of two braided monoidal categories carry the same labels, and let
the tensor products of labelled objects and of labelled morphisms have labels which are the same for
both. A functor that carries labels to labels then carries tensor products to tensor products, with
their symmetry and their unit.

## Main definitions and results

* `TensorCat.LabelComparison.TensorComparison`: functors that are compatible with tensor products,
  their symmetries and their units.
* `TensorCat.LabelComparison.nonempty_tensorComparison_of_labels`: functors that carry labels to
  labels.
-/

open CategoryTheory MonoidalCategory

namespace TensorCat.LabelComparison

variable {V V' : Type*} [Category V] [MonoidalCategory V] [BraidedCategory V] [Category V']
  [MonoidalCategory V'] [BraidedCategory V']

/-- Compatibility of a functor `F` between braided monoidal categories with the tensor products: a
natural isomorphism from the tensor product of the images of two objects to the image of their
tensor product, compatible with the braidings, and an isomorphism from the unit object to the image
of the unit object. Nothing is said of the associators. -/
structure TensorComparison (F : V ⥤ V') where
  /-- The isomorphism at a pair of objects. -/
  tensorIso (x y : V) : F.obj x ⊗ F.obj y ≅ F.obj (x ⊗ y)
  /-- It is natural. -/
  naturality {x x' y y' : V} (f : x ⟶ x') (g : y ⟶ y') :
    (F.map f ⊗ₘ F.map g) ≫ (tensorIso x' y').hom = (tensorIso x y).hom ≫ F.map (f ⊗ₘ g)
  /-- It is compatible with the braidings. -/
  braiding (x y : V) : (β_ (F.obj x) (F.obj y)).hom ≫ (tensorIso y x).hom =
    (tensorIso x y).hom ≫ F.map (β_ x y).hom
  /-- The image of the unit object is a unit object. -/
  unitIso : 𝟙_ V' ≅ F.obj (𝟙_ V)

/-- Let `l` and `l'` label objects of `V` and `V'` by `I`, and `m` and `m'` morphisms between them
by `H`, so that in `V` they exhaust the objects up to isomorphism and the morphisms. Let `Pr i j p`
be the presentations of `p` as a product of `i` and `j`: every two labels have a product, and `χ`
and `χ'` make the objects of `p` tensor products, such that tensor products of labelled morphisms
have the same labels in `V` and `V'`, and braidings exchange the factors of a presentation. A
functor `F : V ⥤ V'` that carries labels to labels is then compatible with the tensor products, if
the unit objects have the same label. -/
theorem nonempty_tensorComparison_of_labels {F : V ⥤ V'} {I : Type*} {H : I → I → Type*} {l : I → V}
    {l' : I → V'} {m : ∀ {i j}, H i j → (l i ⟶ l j)} {m' : ∀ {i j}, H i j → (l' i ⟶ l' j)}
    (hl : ∀ x, ∃ i, Nonempty (l i ≅ x)) (hm : ∀ {i j} (f : l i ⟶ l j), ∃ h, m h = f)
    (e : ∀ i, F.obj (l i) ≅ l' i)
    (he : ∀ {i j} (h : H i j), F.map (m h) ≫ (e j).hom = (e i).hom ≫ m' h)
    {o : I} (u : 𝟙_ V ≅ l o) (u' : 𝟙_ V' ≅ l' o) {Pr : I → I → I → Type*}
    (χ : ∀ {i j p}, Pr i j p → (l i ⊗ l j ≅ l p)) (χ' : ∀ {i j p}, Pr i j p → (l' i ⊗ l' j ≅ l' p))
    (hPr : ∀ i j, ∃ p, Nonempty (Pr i j p))
    (hχ : ∀ {i i' j j' p p'} (s : H i i') (t : H j j') (T : Pr i j p) (T' : Pr i' j' p'),
      ∃ q : H p p', (m s ⊗ₘ m t) ≫ (χ T').hom = (χ T).hom ≫ m q ∧
        (m' s ⊗ₘ m' t) ≫ (χ' T').hom = (χ' T).hom ≫ m' q)
    (hβ : ∀ {i j p} (T : Pr i j p), ∃ T' : Pr j i p,
      (β_ (l i) (l j)).hom ≫ (χ T').hom = (χ T).hom ∧
        (β_ (l' i) (l' j)).hom ≫ (χ' T').hom = (χ' T).hom) :
    Nonempty (TensorComparison F) := by
  -- the comparison at a presented product
  let g : ∀ {i j p}, Pr i j p → (F.obj (l i) ⊗ F.obj (l j) ≅ F.obj (l i ⊗ l j)) :=
    fun {i j p} T => (e i ⊗ᵢ e j) ≪≫ χ' T ≪≫ (e p).symm ≪≫ F.mapIso (χ T).symm
  have hg : ∀ {i i' j j' p p'} (s : H i i') (t : H j j') (T : Pr i j p) (T' : Pr i' j' p'),
      (F.map (m s) ⊗ₘ F.map (m t)) ≫ (g T').hom = (g T).hom ≫ F.map (m s ⊗ₘ m t) := by
    intro i i' j j' p p' s t T T'
    obtain ⟨q, hq, hq'⟩ := hχ s t T T'
    have h₁ : m' q ≫ (e p').inv = (e p).inv ≫ F.map (m q) := by
      rw [Iso.comp_inv_eq, Category.assoc, he, Iso.inv_hom_id_assoc]
    have h₂ : F.map (m q) ≫ F.map (χ T').inv = F.map (χ T).inv ≫ F.map (m s ⊗ₘ m t) := by
      rw [← F.map_comp, ← F.map_comp]
      refine congrArg F.map ?_
      rw [Iso.comp_inv_eq, Category.assoc, hq, Iso.inv_hom_id_assoc]
    have h₀ : (F.map (m s) ⊗ₘ F.map (m t)) ≫ ((e i').hom ⊗ₘ (e j').hom) =
        ((e i).hom ⊗ₘ (e j).hom) ≫ (m' s ⊗ₘ m' t) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, he, he]
    simp only [g, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% h₀, reassoc_of% hq', reassoc_of% h₁, h₂]
  -- it does not depend on the presentation of the product
  have hgg : ∀ {i j p p'} (T : Pr i j p) (T' : Pr i j p'), (g T').hom = (g T).hom := by
    intro i j p p' T T'
    obtain ⟨s, hs⟩ := hm (𝟙 (l i))
    obtain ⟨t, ht⟩ := hm (𝟙 (l j))
    simpa [hs, ht] using hg s t T T'
  choose p hp using hPr
  let T₀ : ∀ i j, Pr i j (p i j) := fun i j => (hp i j).some
  obtain ⟨θ, hθ⟩ := exists_natIso_of_labels (F := fun x : I × I => (l x.1, l x.2))
    (S := fun x y => H x.1 y.1 × H x.2 y.2) (m := fun {_ _} s => Prod.mkHom (m s.1) (m s.2))
    (fun x => by
      obtain ⟨i, ⟨a⟩⟩ := hl x.1
      obtain ⟨j, ⟨b⟩⟩ := hl x.2
      exact ⟨(i, j), ⟨a.prod b⟩⟩)
    (fun φ => by
      obtain ⟨s, hs⟩ := hm φ.1
      obtain ⟨t, ht⟩ := hm φ.2
      exact ⟨(s, t), Prod.ext hs ht⟩)
    (F.prod F ⋙ tensor V') (tensor V ⋙ F) (fun x => g (T₀ x.1 x.2)) (fun s => hg _ _ _ _)
  have nat : ∀ {x x' y y' : V} (f : x ⟶ x') (f' : y ⟶ y'),
      (F.map f ⊗ₘ F.map f') ≫ (θ.app (x', y')).hom = (θ.app (x, y)).hom ≫ F.map (f ⊗ₘ f') :=
    fun {x x' y y'} f f' => θ.hom.naturality (X := (x, y)) (Y := (x', y')) (Prod.mkHom f f')
  refine ⟨{ tensorIso := fun x y => θ.app (x, y)
            naturality := nat
            braiding := fun x y => ?_
            unitIso := u' ≪≫ (e o).symm ≪≫ F.mapIso u.symm }⟩
  obtain ⟨i, ⟨a⟩⟩ := hl x
  obtain ⟨j, ⟨b⟩⟩ := hl y
  -- the symmetry at labelled objects
  obtain ⟨T', hT, hT'⟩ := hβ (T₀ i j)
  have h₀ : (β_ (F.obj (l i)) (F.obj (l j))).hom ≫ (θ.app (l j, l i)).hom =
      (θ.app (l i, l j)).hom ≫ F.map (β_ (l i) (l j)).hom := by
    have h : F.map (χ (T₀ i j)).inv ≫ F.map (β_ (l i) (l j)).hom = F.map (χ T').inv := by
      rw [← F.map_comp]
      refine congrArg F.map ?_
      rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
      exact hT
    rw [show (θ.app (l i, l j)).hom = (g (T₀ i j)).hom from congrArg Iso.hom (hθ (i, j)),
      show (θ.app (l j, l i)).hom = (g T').hom from
        (congrArg Iso.hom (hθ (j, i))).trans (hgg _ _)]
    simp only [g, Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
    rw [h, ← BraidedCategory.braiding_naturality_assoc, reassoc_of% hT']
  rw [← cancel_epi (F.map a.hom ⊗ₘ F.map b.hom)]
  have b₁ := BraidedCategory.braiding_naturality (F.map a.hom) (F.map b.hom)
  have b₂ := BraidedCategory.braiding_naturality a.hom b.hom
  rw [reassoc_of% b₁, nat, reassoc_of% h₀, reassoc_of% (nat a.hom b.hom), ← F.map_comp,
    ← F.map_comp, b₂]

end TensorCat.LabelComparison
