import Canon.Lemmas.MainEquivalence.Covectors.AffineDiagonal

/-!
# Isomorphisms of functors of points

An isomorphism of functors on algebras carries points to points.  So conditions on fibre products
and on liftings of points do not depend on the choice of the functor.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasAffineDiagonal.of_iso`: fibre products.
* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.of_iso`: liftings.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {F F' : CommAlgCat.{u} k ⥤ Type u} (e : F ≅ F')

theorem exists_map_obj_eq (a : F'.Elements) : ∃ b, (CategoryOfElements.map e.hom).obj b = a :=
  ⟨⟨a.1, e.inv.app _ a.2⟩, Sigma.ext rfl (heq_of_eq (by simp [CategoryOfElements.map]))⟩

theorem exists_map_map_eq {a b : F.Elements}
    (f : (CategoryOfElements.map e.hom).obj a ⟶ (CategoryOfElements.map e.hom).obj b) :
    ∃ g, (CategoryOfElements.map e.hom).map g = f :=
  ⟨CategoryOfElements.homMk _ _ f.val ((e.app b.1).toEquiv.injective
    ((NatTrans.naturality_apply e.hom f.val a.2).trans f.2)), rfl⟩

include e in
/-- **Fibre products** along isomorphisms of functors. -/
theorem HasAffineDiagonal.of_iso (h : (ofFunctor F).HasAffineDiagonal) :
    (ofFunctor F').HasAffineDiagonal := by
  intro a b
  change F'.Elements at a b
  obtain ⟨a, rfl⟩ := exists_map_obj_eq e a
  obtain ⟨b, rfl⟩ := exists_map_obj_eq e b
  obtain ⟨c, m, n, hc, hf⟩ := h a b
  refine ⟨(CategoryOfElements.map e.hom).obj c, (CategoryOfElements.map e.hom).map m,
    (CategoryOfElements.map e.hom).map n, fun {y} f g => ?_, hf⟩
  obtain ⟨y, rfl⟩ := exists_map_obj_eq e y
  obtain ⟨f, rfl⟩ := exists_map_map_eq e f
  obtain ⟨g, rfl⟩ := exists_map_map_eq e g
  obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := hc f g
  refine ⟨(CategoryOfElements.map e.hom).map t, ⟨?_, ?_⟩, fun s ⟨h₁, h₂⟩ => ?_⟩
  · rw [← ht]
    rfl
  · rw [← ht']
    rfl
  · obtain ⟨s, rfl⟩ := exists_map_map_eq e s
    exact congrArg _ (hu s ⟨CategoryOfElements.ext _ _ _ (congrArg Subtype.val h₁ :),
      CategoryOfElements.ext _ _ _ (congrArg Subtype.val h₂ :)⟩)

/-- **Liftings** along isomorphisms of functors. -/
theorem HasInfinitesimalLifting.of_iso {a : F.Elements}
    (h : (ofFunctor F).HasInfinitesimalLifting a) :
    (ofFunctor F').HasInfinitesimalLifting ((CategoryOfElements.map e.hom).obj a) := by
  intro t t₀ p hs hz f
  obtain ⟨t, rfl⟩ := exists_map_obj_eq e t
  obtain ⟨t₀, rfl⟩ := exists_map_obj_eq e t₀
  obtain ⟨p, rfl⟩ := exists_map_map_eq e p
  obtain ⟨f, rfl⟩ := exists_map_map_eq e f
  obtain ⟨g, hg⟩ := h p hs hz f
  refine ⟨(CategoryOfElements.map e.hom).map g, ?_⟩
  rw [← hg]
  rfl

end DerivedGeometry.ClassicalPrestack
