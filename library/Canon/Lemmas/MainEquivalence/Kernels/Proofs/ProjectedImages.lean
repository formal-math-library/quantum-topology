import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImageArrows
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.Proofs.ColocalTensor

/-!
# The projection formula for direct images

The direct image of a tensor product with the pullback of a sheaf is the tensor product of the
direct image with this sheaf.

## Main results

* `CategoryTheory.Adjunction.bijective_whiskerRight`: the same for an adjunction.
* `SatakeTheory.MainEquivalence.IsDirectImage.whiskerRight`
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
open Functor.OplaxMonoidal (δ)

/-- The tensor product of a couniversal arrow to `A` with the value at `B` is couniversal if the
projection formula holds for `A` and `B`. -/
theorem CategoryTheory.Adjunction.bijective_whiskerRight {C D : Type*} [Category* C]
    [MonoidalCategory C] [Category* D] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C}
    (adj : F ⊣ G) {A : D} {B R : C} {c : F.obj R ⟶ A}
    (hc : ∀ V, Function.Bijective fun x : V ⟶ R => F.map x ≫ c)
    [IsIso (adj.projectionMapRight A B)] (V : C) :
    Function.Bijective fun x : V ⟶ R ⊗ B => F.map x ≫ δ F R B ≫ c ▷ F.obj B := by
  obtain ⟨φ, hφ⟩ := exists_iso_of_universal_counit adj c hc
  have h (x : V ⟶ R ⊗ B) : F.map x ≫ δ F R B ≫ c ▷ F.obj B =
      (adj.homEquiv _ _).symm (x ≫ φ.hom ▷ B ≫ adj.projectionMapRight A B) := by
    rw [projectionMapRight, adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm,
      Equiv.symm_apply_apply, ← Functor.OplaxMonoidal.δ_natural_left_assoc, ← comp_whiskerRight, hφ]
  simp_rw [h]
  exact (adj.homEquiv _ _).symm.bijective.comp
    (asIso (φ.hom ▷ B ≫ adj.projectionMapRight A B)).homToEquiv.bijective

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]

/-- **The projection formula** for direct images. -/
theorem IsDirectImage.whiskerRight {U V : Prestack k} {p : U ⟶ V}
    (hp : SSet.leftFibrations (dgPointsMap p))
    (h : HasCompactUnits (isModuleFamily_moduleFamilyProj k) (dgPoints.algebra V) (dgPointsMap p))
    {M : sheafColours V} {R : sheafColours U} {a : (colourPullback p).obj M ⟶ R}
    (ha : IsDirectImage p a) (K : sheafColours V) :
    IsDirectImage p (δ (colourPullback p) M K ≫ a ▷ (colourPullback p).obj K) := by
  obtain ⟨G, adj, hG⟩ := exists_projection_of_hasCompactUnits hp h
  have := hG R K
  exact adj.bijective_whiskerRight ha

end SatakeTheory.MainEquivalence
