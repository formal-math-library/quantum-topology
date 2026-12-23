/-
Natural transformations given on the homogeneous objects of a graded category.
-/
import Canon.TensorCat.Graded
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Graded categories covered by functors into the components

Let `γ` be a grading of `E` and `F g : M g ⥤ E` full functors onto the components, up to
isomorphism.

* `TensorCat.Grading.IsCover γ F`: the hypothesis.
* `TensorCat.Grading.IsCover.hom_ext`: a morphism out of the value of an additive functor is
  determined by the objects `F g m`.
* `TensorCat.Grading.IsCover.exists_natIso`: a natural isomorphism of additive functors can be
  given on the objects `F g m`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe t v u v' u' v'' u''

namespace Grading

variable {G : Type t} [Group G] {E : Type u} [Category.{v} E] [Preadditive E] [MonoidalCategory E]
  {M : G → Type u'} [∀ g, Category.{v'} (M g)]

/-- Full functors onto the components of a grading, up to isomorphism. -/
structure IsCover (γ : Grading G E) (F : ∀ g, M g ⥤ E) : Prop where
  /-- Each functor is full. -/
  full (g : G) : (F g).Full
  /-- Its values are homogeneous. -/
  mem (g : G) (m : M g) : γ.component g ((F g).obj m)
  /-- Every homogeneous object is a value up to isomorphism. -/
  exists_iso (g : G) (X : E) : γ.component g X → ∃ m : M g, Nonempty ((F g).obj m ≅ X)

namespace IsCover

variable {γ : Grading G E} {F : ∀ g, M g ⥤ E} (h : γ.IsCover F) {D : Type u''}
  [Category.{v''} D] [Preadditive D]

include h

/-- Every object is a finite direct sum of values of the functors. -/
theorem exists_sum_eq_id (X : E) :
    ∃ (n : ℕ) (d : Fin n → G) (m : ∀ i, M (d i)) (p : ∀ i, X ⟶ (F (d i)).obj (m i))
      (j : ∀ i, (F (d i)).obj (m i) ⟶ X), ∑ i, p i ≫ j i = 𝟙 X := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  choose m hm using fun i => h.exists_iso (d i) (Y i) (hY i)
  refine ⟨n, d, m, fun i => e.hom ≫ b.π i ≫ (hm i).some.inv,
    fun i => (hm i).some.hom ≫ b.ι i ≫ e.inv, ?_⟩
  calc _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp [Preadditive.comp_sum, Preadditive.sum_comp]
    _ = 𝟙 X := by rw [IsBilimit.total hb]; simp

/-- Morphisms out of the value of an additive functor that agree on the values of the functors
are equal. -/
theorem hom_ext (A : E ⥤ D) [A.Additive] {X : E} {Z : D} {f f' : A.obj X ⟶ Z}
    (hf : ∀ (g : G) (m : M g) (i : (F g).obj m ⟶ X), A.map i ≫ f = A.map i ≫ f') : f = f' := by
  obtain ⟨n, d, m, p, j, hs⟩ := h.exists_sum_eq_id X
  rw [← Category.id_comp f, ← Category.id_comp f', ← A.map_id, ← hs, A.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [A.map_comp, Category.assoc, Category.assoc, hf]

/-- A family natural on each component is natural for all morphisms between the values. -/
theorem natural_of_natural (A B : E ⥤ D) [A.Additive] [B.Additive]
    (τ : ∀ g (m : M g), A.obj ((F g).obj m) ⟶ B.obj ((F g).obj m))
    (hτ : ∀ g {m m' : M g} (f : m ⟶ m'),
      A.map ((F g).map f) ≫ τ g m' = τ g m ≫ B.map ((F g).map f))
    {g g' : G} {m : M g} {m' : M g'} (f : (F g).obj m ⟶ (F g').obj m') :
    A.map f ≫ τ g' m' = τ g m ≫ B.map f := by
  by_cases hg : g = g'
  · subst hg
    have := h.full g
    obtain ⟨f, rfl⟩ := (F g).map_surjective f
    exact hτ g f
  · rw [γ.eq_zero_of_ne hg (h.mem g m) (h.mem g' m') f, A.map_zero, B.map_zero, zero_comp,
      comp_zero]

/-- A natural transformation with given values on the values of the functors. -/
theorem exists_natTrans (A B : E ⥤ D) [A.Additive] [B.Additive]
    (τ : ∀ g (m : M g), A.obj ((F g).obj m) ⟶ B.obj ((F g).obj m))
    (hτ : ∀ g {m m' : M g} (f : m ⟶ m'),
      A.map ((F g).map f) ≫ τ g m' = τ g m ≫ B.map ((F g).map f)) :
    ∃ T : A ⟶ B, ∀ g (m : M g), T.app ((F g).obj m) = τ g m := by
  choose n d m p j hs using h.exists_sum_eq_id
  let T : ∀ X, A.obj X ⟶ B.obj X := fun X =>
    ∑ i, A.map (p X i) ≫ τ (d X i) (m X i) ≫ B.map (j X i)
  have key : ∀ {g : G} {x : M g} {X : E} (f : (F g).obj x ⟶ X),
      A.map f ≫ T X = τ g x ≫ B.map f := by
    intro g x X f
    calc A.map f ≫ T X = ∑ i, τ g x ≫ B.map (f ≫ p X i ≫ j X i) := by
          simp only [T, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Category.assoc, ← A.map_comp, ← Category.assoc,
            h.natural_of_natural A B τ hτ, Category.assoc, ← B.map_comp, Category.assoc]
      _ = τ g x ≫ B.map f := by
          rw [← Preadditive.comp_sum, ← B.map_sum, ← Preadditive.comp_sum, hs, Category.comp_id]
  refine ⟨⟨T, fun {X Y} f => h.hom_ext A fun g x i => ?_⟩, fun g x => ?_⟩
  · rw [← Category.assoc, ← A.map_comp, key, ← Category.assoc, key, Category.assoc,
      ← B.map_comp]
  · simpa using key (𝟙 ((F g).obj x))

/-- A natural isomorphism with given values on the values of the functors. -/
theorem exists_natIso (A B : E ⥤ D) [A.Additive] [B.Additive]
    (τ : ∀ g (m : M g), A.obj ((F g).obj m) ≅ B.obj ((F g).obj m))
    (hτ : ∀ g {m m' : M g} (f : m ⟶ m'),
      A.map ((F g).map f) ≫ (τ g m').hom = (τ g m).hom ≫ B.map ((F g).map f)) :
    ∃ T : A ≅ B, ∀ g (m : M g), T.hom.app ((F g).obj m) = (τ g m).hom := by
  obtain ⟨T, hT⟩ := h.exists_natTrans A B (fun g m => (τ g m).hom) hτ
  obtain ⟨S, hS⟩ := h.exists_natTrans B A (fun g m => (τ g m).inv) fun g {m m'} f => by
    rw [Iso.comp_inv_eq, Category.assoc, hτ, Iso.inv_hom_id_assoc]
  refine ⟨⟨T, S, ?_, ?_⟩, hT⟩
  · ext X
    refine h.hom_ext A fun g m i => ?_
    rw [NatTrans.comp_app, NatTrans.id_app, T.naturality_assoc, S.naturality, hT, hS,
      Iso.hom_inv_id_assoc, Category.comp_id]
  · ext X
    refine h.hom_ext B fun g m i => ?_
    rw [NatTrans.comp_app, NatTrans.id_app, S.naturality_assoc, T.naturality, hT, hS,
      Iso.inv_hom_id_assoc, Category.comp_id]

end IsCover

end Grading

end TensorCat

end
