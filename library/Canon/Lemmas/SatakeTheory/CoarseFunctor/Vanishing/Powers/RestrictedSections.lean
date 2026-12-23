import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Powers.Sections

/-!
# Objects with sections, after a restriction

Let `φ` be a map from the unit of a monoidal category, and let functors with right adjoints jointly
see zero objects.  If they turn all products with `φ` into split monomorphisms, then the coordinate
given by `φ` has sections on the values of the right adjoints, and the objects with sections detect
zero.

## Main results

* `SatakeTheory.CoarseFunctor.HasSection.of_adjunction`: the sections.
* `SatakeTheory.CoarseFunctor.isZero_of_isSplitMono`: they detect zero.
-/

universe v u

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory.CoarseFunctor

variable {D : Type u} [Category.{v} D] [MonoidalCategory D] {T : Type*} [Category* T] {J : D ⥤ T}

/-- **Sections on the values of a right adjoint.** -/
theorem HasSection.of_adjunction {G : T ⥤ D} (adj : J ⊣ G) {C : D} {φ : 𝟙_ D ⟶ C} (Z : T)
    [IsSplitMono (J.map (φ ▷ G.obj Z))] : HasSection φ (G.obj Z) := by
  refine ⟨adj.homEquiv _ _ (retraction (J.map (φ ▷ G.obj Z)) ≫ J.map (λ_ (G.obj Z)).hom ≫
    adj.counit.app Z), (adj.homEquiv _ _).symm.injective ?_⟩
  rw [← Category.assoc, ← adj.homEquiv_naturality_left, Equiv.symm_apply_apply, Functor.map_comp,
    Category.assoc, IsSplitMono.id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, adj.homEquiv_counit,
    CategoryTheory.Functor.map_id, Category.id_comp]

section Detection

variable [HasZeroMorphisms D] {A : Type*} {T : A → Type*} [∀ a, Category (T a)]
  [∀ a, HasZeroMorphisms (T a)] (J : ∀ a, D ⥤ T a) [∀ a, (J a).PreservesZeroMorphisms]
  [∀ a, (J a).IsLeftAdjoint] (hJ : ∀ K, (∀ a, IsZero ((J a).obj K)) → IsZero K) {C : D}
  {φ : 𝟙_ D ⟶ C} (hφ : ∀ a Y, IsSplitMono ((J a).map (φ ▷ Y)))

include hJ hφ

/-- **The objects with sections detect zero** if the products with `φ` split after functors that
have right adjoints and jointly see zero objects. -/
theorem isZero_of_isSplitMono {K : D} (hK : ∀ Y, HasSection φ Y → ∀ f : K ⟶ Y, f = 0) :
    IsZero K := by
  refine hJ K fun a => (IsZero.iff_id_eq_zero _).2 ?_
  let adj := Adjunction.ofIsLeftAdjoint (J a)
  have := hφ a ((J a).rightAdjoint.obj ((J a).obj K))
  rw [← adj.left_triangle_components K, hK _ (.of_adjunction adj ((J a).obj K)) (adj.unit.app K),
    (J a).map_zero, zero_comp]

end Detection

end SatakeTheory.CoarseFunctor
