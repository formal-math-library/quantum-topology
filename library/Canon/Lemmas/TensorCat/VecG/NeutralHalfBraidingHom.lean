import Canon.Lemmas.TensorCat.GCentre.RelativeHalfBraiding
import Canon.Lemmas.TensorCat.VecG.DirectSum

/-!
# Morphisms commute with half-braidings at the objects of degree one of graded vector spaces

The objects of degree `1` of the vector spaces graded by a group are sums of copies of the unit
object, so every morphism commutes with any two half-braidings relative to them
(`TensorCat.VecG.comm_relativeHalfBraiding`). Hence the centre relative to these objects is the
category itself.
-/

universe u v

noncomputable section

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {D : ObjectProperty (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))}

variable [D.IsMonoidal]

/-- Every morphism commutes with any two half-braidings relative to objects of degree `1`. -/
theorem comm_relativeHalfBraiding (hD : ∀ V, D V → ∀ i : V.ι, V.deg i = 1)
    {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (σ : RelativeHalfBraiding D X)
    (τ : RelativeHalfBraiding D Y) (f : X ⟶ Y) (V : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))
    (hV : D V) : f ▷ V ≫ (τ.β V hV).hom = (σ.β V hV).hom ≫ V ◁ f := by
  have h1 : D (𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ))) := D.prop_unit
  have key : ∀ u : 𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ⟶ V,
      X ◁ u ≫ f ▷ V ≫ (τ.β V hV).hom = X ◁ u ≫ (σ.β V hV).hom ≫ V ◁ f := fun u => by
    rw [whisker_exchange_assoc, τ.naturality h1 hV u, reassoc_of% σ.naturality h1 hV u,
      τ.β_unit h1, σ.β_unit h1, ← whisker_exchange u f]
    simp
  have hsum : 𝟙 (X ⊗ V) = ∑ i, X ◁ (proj V i ≫ incl V i) := by
    rw [← MonoidalCategory.whiskerLeft_id, ← proj_incl_total V, whiskerLeft_sum]
  have hi : ∀ i : V.ι, X ◁ incl V i ≫ f ▷ V ≫ (τ.β V hV).hom =
      X ◁ incl V i ≫ (σ.β V hV).hom ≫ V ◁ f := fun i => by
    let e : 𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)) ≅ single k 1 (V.deg i) :=
      monoIso (X := 𝟙_ (VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)))
        (Y := single k 1 (V.deg i)) (Equiv.refl PUnit) (fun _ => hD V hV i) fun _ : PUnit => 1
    have h := key (e.hom ≫ incl V i)
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc] at h
    exact (cancel_epi (X ◁ e.hom)).1 h
  rw [← Category.id_comp (f ▷ V ≫ _), ← Category.id_comp ((σ.β V hV).hom ≫ _), hsum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hi i, Category.assoc]

end TensorCat.VecG
