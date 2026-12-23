import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Fibration.Trivial
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products

/-!
# Products of diagrams of simplicial sets

Products of injectively fibrant diagrams are injectively fibrant, products of levelwise weak
equivalences of diagrams of Kan complexes are levelwise weak equivalences, and a map into a product
of injectively fibrant diagrams along which the mapping spaces into its source and into every
factor are invariant is a levelwise weak equivalence.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits

universe u

namespace Canon

variable {J : Type} [SmallCategory J] {ι : Type} {F F' : ι → J ⥤ SSet.{u}}

/-- A product of injectively fibrant diagrams is injectively fibrant. -/
theorem isInjectivelyFibrant_pi (hF : ∀ β, IsInjectivelyFibrant (F β)) :
    IsInjectivelyFibrant (∏ᶜ F) := by
  intro A B i hi hw u
  choose v hv using fun β ↦ hF β i hi hw (u ≫ Pi.π F β)
  exact ⟨Pi.lift v, Pi.hom_ext _ _ fun β ↦ by rw [Category.assoc, Pi.lift_π, hv]⟩

/-- Maps into a product of diagrams of Kan complexes are homotopic at an index when their
components are. -/
theorem isHomotopic_pi {j : J} (hK : ∀ β, SSet.KanComplex ((F β).obj j)) {T : SSet.{u}}
    {u v : T ⟶ (∏ᶜ F).obj j}
    (h : ∀ β, IsHomotopic (u ≫ (Pi.π F β).app j) (v ≫ (Pi.π F β).app j)) : IsHomotopic u v := by
  choose H h₀ h₁ using fun β ↦ (have := hK β; (h β).exists_homotopy)
  refine IsHomotopic.of_homotopy (Pi.lift H ≫ (piObjIso F j).inv) ?_ ?_ <;>
    rw [← cancel_mono (piObjIso F j).hom] <;>
    refine Pi.hom_ext _ _ fun β ↦ ?_ <;>
    simp only [Category.assoc, piObjIso_hom_comp_π, piObjIso_inv_comp_π, Pi.lift_π, h₀, h₁]

/-- A product of levelwise weak equivalences of diagrams of Kan complexes is a levelwise weak
equivalence. -/
theorem isLevelwiseWeakEquivalence_piMap (hF : ∀ β j, SSet.KanComplex ((F β).obj j))
    (hF' : ∀ β j, SSet.KanComplex ((F' β).obj j)) {η : ∀ β, F β ⟶ F' β}
    (hη : ∀ β, IsLevelwiseWeakEquivalence (η β)) : IsLevelwiseWeakEquivalence (Limits.Pi.map η) :=
  fun j ↦ by
  choose g hg hg' using fun β ↦
    (have := hF β j; have := hF' β j; (hη β j).exists_homotopy_inverse)
  let r : (∏ᶜ F').obj j ⟶ (∏ᶜ F).obj j :=
    Pi.lift (fun β ↦ (Pi.π F' β).app j ≫ g β) ≫ (piObjIso F j).inv
  have hr : ∀ β, r ≫ (Pi.π F β).app j = (Pi.π F' β).app j ≫ g β := fun β ↦ by
    rw [← piObjIso_hom_comp_π F j β, Category.assoc, Iso.inv_hom_id_assoc, Pi.lift_π]
  have hm : ∀ β, (Limits.Pi.map η).app j ≫ (Pi.π F' β).app j =
      (Pi.π F β).app j ≫ (η β).app j := fun β ↦ by
    rw [← NatTrans.comp_app, Limits.Pi.map_π, NatTrans.comp_app]
  refine IsWeakEquivalence.of_isHomotopic (g := r)
    (isHomotopic_pi (fun β ↦ hF β j) fun β ↦ ?_) (isHomotopic_pi (fun β ↦ hF' β j) fun β ↦ ?_)
  · rw [Category.assoc, hr, ← Category.assoc, hm, Category.assoc, Category.id_comp]
    exact ((hg β).precomp _).trans (IsHomotopic.of_eq (Category.comp_id _))
  · rw [Category.assoc, hm, ← Category.assoc, hr, Category.assoc, Category.id_comp]
    exact ((hg' β).precomp _).trans (IsHomotopic.of_eq (Category.comp_id _))

namespace mapSpace

/-- A map into a product of injectively fibrant diagrams along which the mapping spaces into its
source and into each factor are invariant is a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_of_precomp_pi {X : J ⥤ SSet.{u}} (f : X ⟶ ∏ᶜ F)
    (hX : IsInjectivelyFibrant X) (hF : ∀ β, IsInjectivelyFibrant (F β))
    (hfX : IsWeakEquivalence (precomp f X)) (hfF : ∀ β, IsWeakEquivalence (precomp f (F β))) :
    IsLevelwiseWeakEquivalence f := by
  obtain ⟨c, hc⟩ := hfX.bijective_mapπ₀.2 (SSet.π₀.mk (ofHom (𝟙 X)))
  obtain ⟨φ, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := ofHom_surjective φ
  rw [SSet.mapπ₀_mk, precomp_ofHom] at hc
  have hg : ∀ β, SSet.π₀.mk (ofHom (g ≫ f ≫ Pi.π F β)) = SSet.π₀.mk (ofHom (Pi.π F β)) := fun β ↦
    (hfF β).bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, precomp_ofHom, precomp_ofHom]
      have hp : ∀ u : X ⟶ X, (postcomp X (f ≫ Pi.π F β)).app _ (ofHom u) =
          ofHom (u ≫ f ≫ Pi.π F β) := fun u ↦
        NatTrans.ext (funext fun j ↦ Category.assoc _ _ _)
      have := congrArg (SSet.mapπ₀ (postcomp X (f ≫ Pi.π F β))) hc
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hp, hp, Category.id_comp] at this
      simpa only [Category.assoc] using this)
  refine fun j ↦ IsWeakEquivalence.of_isHomotopic (g := g.app j)
    (isHomotopic_app_of_π₀_eq hX hc j) (isHomotopic_pi (fun β ↦ (hF β).kanComplex_obj j) fun β ↦ ?_)
  have := isHomotopic_app_of_π₀_eq (hF β) (hg β) j
  simpa using this

end mapSpace

end Canon
