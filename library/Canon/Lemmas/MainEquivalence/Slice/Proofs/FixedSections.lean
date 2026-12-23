import Canon.Lemmas.MainEquivalence.DirectImage.Proofs.FunctionMaps
import Canon.Lemmas.MainEquivalence.DirectImage.UnitSections
import Canon.Lemmas.MainEquivalence.Slice.ConeSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections

/-!
# Sections of the cone of an automorphism

An affine `W` over `V` and a map `h` from `W` to itself over `V` give an endomorphism of the direct
image of the functions on `W`. Suppose that the functions that `h` does not change come from a ring
of functions on `V`, and all functions up to differences `h^* z - z`. Then the sections of the cone
of `h^* - 1` on the direct image are finite over this ring.

## Main results

* `SatakeTheory.MainEquivalence.finite_sections_of_fixedFunctions`
-/

universe u

open CategoryTheory Pretriangulated Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap

variable {V W : Prestack k} {π : W ⟶ V} {x : W.points _⦋0⦌} (hx : IsStronglyInitial x)
  {A : CommAlgCat.{u} k} (hA : W.proj.app _ x = discreteVertex A)
  {G : ColoursQCoh hm W ⥤ ColoursQCoh hm V} (adj : pullbackColourMap hm π ⊣ G)

include hx hA in
/-- **Sections of the cone of `h^* - 1`** on the direct image of functions. -/
theorem finite_sections_of_fixedFunctions {h : W ⟶ W} (w : h ≫ π = π) {R : Type u} [CommRing R]
    (ρ : R →+* End (𝟙_ (ColoursQCoh hm V)))
    (hρ : ∀ c, mapUnit (pullbackColourMap hm h) c = c →
      ∃ r, mapUnit (pullbackColourMap hm π) (ρ r) = c)
    (hρ' : ∀ c, ∃ r z, mapUnit (pullbackColourMap hm π) (ρ r) +
      (mapUnit (pullbackColourMap hm h) z - z) = c)
    {N : ColoursQCoh hm V} {p : G.obj (𝟙_ _) ⟶ N} {d : N ⟶ (G.obj (𝟙_ _))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (directImageMap adj adj h w - 𝟙 _) p d ∈ distTriang _) (i : ℤ) :
    letI := linearOfUnit ρ
    Module.Finite R (𝟙_ (ColoursQCoh hm V) ⟶ N⟦i⟧) := by
  have : G.Additive := adj.right_adjoint_additive
  let Φ : End (𝟙_ (ColoursQCoh hm W)) →+ (𝟙_ _ ⟶ G.obj (𝟙_ _)) :=
    AddMonoidHom.mk' adj.unitSections fun a b ↦ by
      simp only [adj.unitSections_apply, adj.homEquiv_unit]
      refine (congrArg (fun f ↦ _ ≫ G.map f) (Preadditive.comp_add _ _ _ _ _ _)).trans ?_
      rw [G.map_add, Preadditive.comp_add]
  have hh (c) : adj.unitSections c ≫ (directImageMap adj adj h w - 𝟙 _) =
      adj.unitSections (mapUnit (pullbackColourMap hm h) c) - adj.unitSections c := by
    rw [Preadditive.comp_sub, Category.comp_id]
    exact congrArg (· - _) (adj.unitSections_comp_unitImageMap adj _ c)
  have hr (r) : ρ r ≫ adj.unitSections 1 =
      adj.unitSections (mapUnit (pullbackColourMap hm π) (ρ r)) := by
    rw [adj.comp_unitSections]
    exact congrArg adj.unitSections (Category.comp_id _)
  have h₁ (t : 𝟙_ _ ⟶ G.obj (𝟙_ _)) (ht : t ≫ (directImageMap adj adj h w - 𝟙 _) = 0) :
      ∃ r, ρ r ≫ adj.unitSections 1 = t := by
    obtain ⟨c, rfl⟩ := adj.unitSections.surjective t
    rw [hh, sub_eq_zero, adj.unitSections.apply_eq_iff_eq] at ht
    obtain ⟨r, hr'⟩ := hρ c ht
    exact ⟨r, by rw [hr, hr']⟩
  have h₂ (t : 𝟙_ _ ⟶ G.obj (𝟙_ _)) : ∃ (r : R) (z : 𝟙_ _ ⟶ G.obj (𝟙_ _)),
      ρ r ≫ adj.unitSections 1 + z ≫ (directImageMap adj adj h w - 𝟙 _) = t := by
    obtain ⟨c, rfl⟩ := adj.unitSections.surjective t
    obtain ⟨r, z, rfl⟩ := hρ' c
    refine ⟨r, adj.unitSections z, ?_⟩
    rw [hr, hh]
    exact ((map_add Φ _ _).trans (congrArg (_ + ·) (map_sub Φ _ _))).symm
  obtain ⟨g, hg⟩ := exists_shift_comp_eq hN
    (fun n hn ↦ subsingleton_unit_shift_hom_pushforward (hq := hm) hx hA adj hn)
    (by rw [hh, map_one, sub_self]) h₁ h₂ (-i)
  let a := (shiftEquiv' (ColoursQCoh hm V) (-i) i (neg_add_cancel i)).toAdjunction
  let := linearOfUnit ρ
  refine Module.Finite.of_surjective (LinearMap.toSpanSingleton R _ (a.homEquiv _ _ g)) fun f ↦ ?_
  obtain ⟨r, hr'⟩ := hg ((a.homEquiv _ _).symm f)
  refine ⟨r, ?_⟩
  change unitScalar (ρ r) (𝟙_ _) ≫ a.homEquiv _ _ g = f
  rw [unitScalar_of_iso (Iso.refl _), Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id]
  exact (a.homEquiv_naturality_left (ρ r) g).symm.trans
    ((congrArg (a.homEquiv _ _) hr').trans (Equiv.apply_symm_apply _ _))

end SatakeTheory.MainEquivalence

end
