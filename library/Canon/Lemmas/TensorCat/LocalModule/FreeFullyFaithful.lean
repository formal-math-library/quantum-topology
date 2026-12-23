import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor

/-!
# Full and faithful free module functors over an algebra `𝟙 ⊕ X`

Let `A` be a commutative algebra of a braided monoidal preadditive category whose underlying
object is a direct sum of the unit object and an object `X`, the unit of `A` being the
inclusion of the first summand.  Let `G` be a functor whose values centralize `A`.  A module
map `G d ⊗ A ⟶ G d' ⊗ A` is a morphism `G d ⟶ G d' ⊗ A`, that is a pair of morphisms
`G d ⟶ G d'` and `G d ⟶ G d' ⊗ X`.  So when no non-zero morphism goes from `G d` to
`G d' ⊗ X`, the free module functor `d ↦ G d ⊗ A` is full and faithful as soon as `G` is
(`TensorCat.LocalMod.freeFunctor_full_and_faithful_of_binaryBicone`).
-/

universe v v₁ u u₁

open CategoryTheory MonoidalCategory Limits MonObj

namespace TensorCat

namespace LocalMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [MonoidalPreadditive C] {A : C} [MonObj A] [IsCommMonObj A]
  {D : Type u₁} [Category.{v₁} D] (G : D ⥤ C) (h : ∀ d, Centralize (G.obj d) A)

/-- Let the algebra `A` be a direct sum of the unit object and an object `X`, with unit the
inclusion of the first summand, and let `G` be a full and faithful functor whose values
centralize `A`, such that no non-zero morphism goes from `G d` to `G d' ⊗ X`.  Then the free
module functor `d ↦ G d ⊗ A` is full and faithful. -/
theorem freeFunctor_full_and_faithful_of_binaryBicone [G.Full] [G.Faithful] {X : C}
    (b : BinaryBicone (𝟙_ C) X) (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl)
    (h0 : ∀ (d d' : D) (q : G.obj d ⟶ G.obj d' ⊗ X), q = 0) :
    (freeFunctor G h).Full ∧ (freeFunctor G h).Faithful := by
  have hη' : η[A] = b.inl ≫ e.inv := by
    rw [← hη, Category.assoc, e.hom_inv_id, Category.comp_id]
  -- the projection of `A` on its first summand is a retraction of the unit
  have hr : η[A] ≫ e.hom ≫ b.fst = 𝟙 (𝟙_ C) := by
    rw [reassoc_of% hη, b.inl_fst]
  have hsplit : 𝟙 A = (e.hom ≫ b.fst) ≫ η[A] + (e.hom ≫ b.snd) ≫ b.inr ≫ e.inv := by
    rw [hη', Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc b.fst,
      ← Category.assoc b.snd, ← Preadditive.add_comp, IsBilimit.binary_total hb, Category.id_comp,
      e.hom_inv_id]
  refine freeFunctor_full_and_faithful G h fun c c' g => ?_
  -- a morphism to `G c' ⊗ A` is determined by its component in `G c'`
  have hg : (g ≫ G.obj c' ◁ (e.hom ≫ b.fst) ≫ (ρ_ (G.obj c')).hom) ≫
      (ρ_ (G.obj c')).inv ≫ G.obj c' ◁ η[A] = g := by
    have h1 : g ≫ G.obj c' ◁ ((e.hom ≫ b.snd) ≫ b.inr ≫ e.inv) = 0 := by
      rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
        h0 c c' (g ≫ G.obj c' ◁ (e.hom ≫ b.snd)), zero_comp]
    calc (g ≫ G.obj c' ◁ (e.hom ≫ b.fst) ≫ (ρ_ (G.obj c')).hom) ≫
          (ρ_ (G.obj c')).inv ≫ G.obj c' ◁ η[A]
        = g ≫ G.obj c' ◁ ((e.hom ≫ b.fst) ≫ η[A]) := by
          rw [MonoidalCategory.whiskerLeft_comp (G.obj c') (e.hom ≫ b.fst) η[A]]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = g ≫ G.obj c' ◁ (𝟙 A) := by
          rw [hsplit, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add, h1, add_zero]
      _ = g := by rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]
  obtain ⟨f, hf⟩ := G.map_surjective (g ≫ G.obj c' ◁ (e.hom ≫ b.fst) ≫ (ρ_ (G.obj c')).hom)
  refine ⟨f, (congrArg (· ≫ (ρ_ (G.obj c')).inv ≫ G.obj c' ◁ η[A]) hf).trans hg,
    fun f' hf' => G.map_injective ?_⟩
  have hf'' : G.map f' ≫ (ρ_ (G.obj c')).inv ≫ G.obj c' ◁ η[A] = g := hf'
  rw [hf, ← hf'']
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hr, MonoidalCategory.whiskerLeft_id,
    Category.id_comp, Iso.inv_hom_id, Category.comp_id]

end LocalMod

end TensorCat
