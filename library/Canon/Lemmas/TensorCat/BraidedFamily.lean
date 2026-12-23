import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Families of tensor products read through a span of functors

Let `Φ₁`, `Φ₂`, `Φ₃` be functors from a category `W` to a braided monoidal category `V` and
let `σ` be a functor from `W` to itself that exchanges `Φ₁` and `Φ₂` and fixes `Φ₃` on
objects. When a natural isomorphism `τ` identifies the tensor product of `Φ₁` and `Φ₂` with
`Φ₃`, and `σ` corresponds to the braiding under `τ`, the three images of a morphism of `W`
are two morphisms of `V` and their tensor product, and the three images of a morphism from
`σ p` to `q` are two morphisms and the braiding followed by their tensor product. The lemma
of this file transports this along isomorphisms to labelled objects of `V`.

## Main statements

* `TensorCat.exists_iso_tensor_of_squares`: objects `t x` of `W` with isomorphisms from
  their three images to `F x`, `G x` and `K x`, morphisms of `W` whose images are carried to
  labelled morphisms, and morphisms from `σ (t (l β))` to `t (r β)` whose images are carried
  to labelled morphisms, give one family of isomorphisms from `F x ⊗ G x` to `K x` under
  which the third labelled morphisms are the tensor products of the first two, preceded by
  the braiding in the case of the exchanges.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {W V : Type*} [Category W] [Category V] [MonoidalCategory V] [BraidedCategory V]

/-- Labelled objects and morphisms that are the images of objects and morphisms of `W`, up
to isomorphisms of the objects, form a family of tensor products with the braiding: `τ` is a
natural isomorphism from the tensor product of `Φ₁` and `Φ₂` to `Φ₃`, and the braiding of
`Φ₁ p` and `Φ₂ p` followed by `τ` at `σ p` is `τ` at `p`, up to the equalities of
objects. -/
theorem exists_iso_tensor_of_squares {Φ₁ Φ₂ Φ₃ : W ⥤ V} {σ : W ⥤ W}
    {h₁ : ∀ p : W, Φ₁.obj (σ.obj p) = Φ₂.obj p} {h₂ : ∀ p : W, Φ₂.obj (σ.obj p) = Φ₁.obj p}
    {h₃ : ∀ p : W, Φ₃.obj (σ.obj p) = Φ₃.obj p} (τ : Φ₁.prod' Φ₂ ⋙ tensor V ≅ Φ₃)
    (hβ : ∀ p : W, (β_ (Φ₁.obj p) (Φ₂.obj p)).hom ≫
      (eqToHom (h₁ p).symm ⊗ₘ eqToHom (h₂ p).symm) ≫ τ.hom.app (σ.obj p) ≫ eqToHom (h₃ p) =
        τ.hom.app p)
    {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T} {F G K : T → V}
    {Fm : ∀ {x x' : T}, S x x' → (F x ⟶ F x')} {Gm : ∀ {x x' : T}, S x x' → (G x ⟶ G x')}
    {Km : ∀ {x x' : T}, S x x' → (K x ⟶ K x')} {Fb : ∀ β : B, G (l β) ⟶ F (r β)}
    {Gb : ∀ β : B, F (l β) ⟶ G (r β)} {Kb : ∀ β : B, K (l β) ⟶ K (r β)} (t : T → W)
    (a : ∀ x, Φ₁.obj (t x) ≅ F x) (b : ∀ x, Φ₂.obj (t x) ≅ G x) (c : ∀ x, Φ₃.obj (t x) ≅ K x)
    (hnat : ∀ {x x' : T} (s : S x x'), ∃ u : t x ⟶ t x',
      Φ₁.map u ≫ (a x').hom = (a x).hom ≫ Fm s ∧ Φ₂.map u ≫ (b x').hom = (b x).hom ≫ Gm s ∧
        Φ₃.map u ≫ (c x').hom = (c x).hom ≫ Km s)
    (hflip : ∀ β : B, ∃ e : σ.obj (t (l β)) ⟶ t (r β),
      Φ₁.map e ≫ (a (r β)).hom = eqToHom (h₁ _) ≫ (b (l β)).hom ≫ Fb β ∧
        Φ₂.map e ≫ (b (r β)).hom = eqToHom (h₂ _) ≫ (a (l β)).hom ≫ Gb β ∧
          Φ₃.map e ≫ (c (r β)).hom = eqToHom (h₃ _) ≫ (c (l β)).hom ≫ Kb β) :
    ∃ φ : ∀ x, F x ⊗ G x ≅ K x,
      (∀ {x x' : T} (s : S x x'), (Fm s ⊗ₘ Gm s) ≫ (φ x').hom = (φ x).hom ≫ Km s) ∧
        ∀ β : B, (β_ (F (l β)) (G (l β))).hom ≫ (Fb β ⊗ₘ Gb β) ≫ (φ (r β)).hom =
          (φ (l β)).hom ≫ Kb β := by
  obtain ⟨τ, hτ, hβ⟩ : ∃ τ : ∀ p : W, Φ₁.obj p ⊗ Φ₂.obj p ≅ Φ₃.obj p,
      (∀ {p q : W} (u : p ⟶ q),
        (Φ₁.map u ⊗ₘ Φ₂.map u) ≫ (τ q).hom = (τ p).hom ≫ Φ₃.map u) ∧
      ∀ p : W, (β_ (Φ₁.obj p) (Φ₂.obj p)).hom ≫
        (eqToHom (h₁ p).symm ⊗ₘ eqToHom (h₂ p).symm) ≫ (τ (σ.obj p)).hom ≫ eqToHom (h₃ p) =
          (τ p).hom :=
    ⟨fun p => τ.app p, fun u => τ.hom.naturality u, hβ⟩
  refine ⟨fun x => ((a x).symm ⊗ᵢ (b x).symm) ≪≫ τ (t x) ≪≫ c x, fun {x x'} s => ?_,
    fun β => ?_⟩
  · obtain ⟨u, k₁, k₂, k₃⟩ := hnat s
    have e₁ : Fm s ≫ (a x').inv = (a x).inv ≫ Φ₁.map u := by
      rw [Iso.comp_inv_eq, Category.assoc, k₁, Iso.inv_hom_id_assoc]
    have e₂ : Gm s ≫ (b x').inv = (b x).inv ≫ Φ₂.map u := by
      rw [Iso.comp_inv_eq, Category.assoc, k₂, Iso.inv_hom_id_assoc]
    calc (Fm s ⊗ₘ Gm s) ≫ (((a x').symm ⊗ᵢ (b x').symm) ≪≫ τ (t x') ≪≫ c x').hom
        = ((Fm s ≫ (a x').inv) ⊗ₘ (Gm s ≫ (b x').inv)) ≫ (τ (t x')).hom ≫ (c x').hom := by
          simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom]
          rw [← Category.assoc, tensorHom_comp_tensorHom]
      _ = ((a x).inv ⊗ₘ (b x).inv) ≫ ((Φ₁.map u ⊗ₘ Φ₂.map u) ≫ (τ (t x')).hom) ≫
            (c x').hom := by
          rw [e₁, e₂, ← tensorHom_comp_tensorHom]
          simp only [Category.assoc]
      _ = ((a x).inv ⊗ₘ (b x).inv) ≫ (τ (t x)).hom ≫ (c x).hom ≫ Km s := by
          rw [hτ u]
          simp only [Category.assoc, k₃]
      _ = (((a x).symm ⊗ᵢ (b x).symm) ≪≫ τ (t x) ≪≫ c x).hom ≫ Km s := by
          simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
  · obtain ⟨e, k₁, k₂, k₃⟩ := hflip β
    have e₁ : (b (l β)).inv ≫ eqToHom (h₁ (t (l β))).symm ≫ Φ₁.map e =
        Fb β ≫ (a (r β)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, Category.assoc, k₁]
      simp
    have e₂ : (a (l β)).inv ≫ eqToHom (h₂ (t (l β))).symm ≫ Φ₂.map e =
        Gb β ≫ (b (r β)).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, Category.assoc, k₂]
      simp
    symm
    calc (((a (l β)).symm ⊗ᵢ (b (l β)).symm) ≪≫ τ (t (l β)) ≪≫ c (l β)).hom ≫ Kb β
        = ((a (l β)).inv ⊗ₘ (b (l β)).inv) ≫ (τ (t (l β))).hom ≫ (c (l β)).hom ≫ Kb β := by
          simp only [Iso.trans_hom, tensorIso_hom, Iso.symm_hom, Category.assoc]
      _ = ((a (l β)).inv ⊗ₘ (b (l β)).inv) ≫ (β_ (Φ₁.obj (t (l β))) (Φ₂.obj (t (l β)))).hom ≫
            (eqToHom (h₁ (t (l β))).symm ⊗ₘ eqToHom (h₂ (t (l β))).symm) ≫
              (τ (σ.obj (t (l β)))).hom ≫ Φ₃.map e ≫ (c (r β)).hom := by
          rw [← hβ (t (l β)), k₃]
          simp only [Category.assoc]
      _ = (β_ (F (l β)) (G (l β))).hom ≫ ((b (l β)).inv ⊗ₘ (a (l β)).inv) ≫
            (eqToHom (h₁ (t (l β))).symm ⊗ₘ eqToHom (h₂ (t (l β))).symm) ≫
              ((Φ₁.map e ⊗ₘ Φ₂.map e) ≫ (τ (t (r β))).hom) ≫ (c (r β)).hom := by
          rw [← Category.assoc, BraidedCategory.braiding_naturality, hτ e]
          simp only [Category.assoc]
      _ = (β_ (F (l β)) (G (l β))).hom ≫
            (((b (l β)).inv ≫ eqToHom (h₁ (t (l β))).symm ≫ Φ₁.map e) ⊗ₘ
              ((a (l β)).inv ≫ eqToHom (h₂ (t (l β))).symm ≫ Φ₂.map e)) ≫
                (τ (t (r β))).hom ≫ (c (r β)).hom := by
          simp only [← tensorHom_comp_tensorHom, Category.assoc]
      _ = (β_ (F (l β)) (G (l β))).hom ≫ (Fb β ⊗ₘ Gb β) ≫
            (((a (r β)).symm ⊗ᵢ (b (r β)).symm) ≪≫ τ (t (r β)) ≪≫ c (r β)).hom := by
          rw [e₁, e₂]
          simp only [← tensorHom_comp_tensorHom, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
            Category.assoc]

end TensorCat
