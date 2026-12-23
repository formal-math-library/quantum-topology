import Canon.Lemmas.MainEquivalence.DirectImage.FixedCone
import Canon.Lemmas.MainEquivalence.DirectImage.UnitSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.LinearFunctors
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# Cones of pullbacks of functions

Let `P ⊣ S` be an adjunction of monoidal categories with `P` monoidal, as for sheaves along a map.
Sections of the image of the unit under `S` are endomorphisms of the unit, as sections of the direct
image of the structure sheaf are functions. If an endomorphism of the direct image fixes finitely
many functions, its cone is built from the structure sheaf.

## Main results

* `CategoryTheory.Adjunction.prop_of_fixedSections`: cones of pullbacks of functions.
-/

universe v u

open CategoryTheory MonoidalCategory Category Limits Pretriangulated
open Functor.LaxMonoidal Functor.OplaxMonoidal SatakeTheory.CoarseFunctor

namespace CategoryTheory.Adjunction

variable {A : Type*} [Category.{v} A] [MonoidalCategory A] [Preadditive A] {B : Type*} [Category* B]
  [MonoidalCategory B] [Preadditive B] {P : A ⥤ B} [P.Monoidal] [P.Additive] {S : B ⥤ A}
  (adj : P ⊣ S) {H : B ⥤ B} [H.Monoidal] [H.Additive] (α : P ⟶ P ⋙ H) [NatTrans.IsMonoidal α]
  {R : Type u} [CommRing R] [IsNoetherianRing R] [Small.{v} R] {Q : Type*} [CommRing Q]
  [Algebra R Q] {ρ : R ≃+* End (𝟙_ A)} {σ : End (𝟙_ B) ≃+* Q} {θ : Q →ₐ[R] Q}
  [MonoidalPreadditive A] [HasZeroObject A] [HasShift A ℤ]
  [∀ n : ℤ, (shiftFunctor A n).Additive] [Pretriangulated A] (T : ObjectProperty A)
  [T.IsTriangulated] [T.IsStableUnderRetracts]

/-- **Cones of pullbacks of functions** are built from the unit if finitely many functions are
fixed. -/
theorem prop_of_fixedSections (hP : ∀ r, σ (mapUnit P (ρ r)) = algebraMap R Q r)
    (hH : ∀ b, σ (mapUnit H b) = θ (σ b))
    [Module.Finite R (AlgHom.equalizer θ (AlgHom.id R Q))]
    (hθ : ∀ y, ∃ z z', θ z = z ∧ y = z + (θ z' - z'))
    (hU : ∀ m : ℤ, m ≠ 0 → ∀ f : 𝟙_ A ⟶ (𝟙_ A)⟦m⟧, f = 0)
    (hE : ∀ m : ℤ, m ≠ 0 → ∀ f : 𝟙_ A ⟶ (S.obj (𝟙_ B))⟦m⟧, f = 0)
    (hgen : ∀ X : A, (∀ (m : ℤ) (f : 𝟙_ A ⟶ X⟦m⟧), f = 0) → IsZero X) (hT : T (𝟙_ A))
    (hpd : ∀ M : ModuleCat.{v} R, Module.Finite R M → ∃ d, HasProjectiveDimensionLT M d) {N : A}
    {p : S.obj (𝟙_ B) ⟶ N} {d : N ⟶ (S.obj (𝟙_ B))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (adj.unitImageMap adj α - 𝟙 _) p d ∈ distTriang A) : T N := by
  let := linearOfUnit (D := A) (ρ : R →+* End (𝟙_ A))
  let w : End (𝟙_ B) ≃+ (𝟙_ A ⟶ S.obj (𝟙_ B)) :=
    { adj.unitSections with
      map_add' a b := by
        change adj.unitSections (a + b) = adj.unitSections a + adj.unitSections b
        rw [unitSections_apply, unitSections_apply, unitSections_apply]
        exact (congrArg (adj.homEquiv _ _) (Preadditive.comp_add _ _ _ (η P) a b)).trans
          ((adj.homAddEquiv _ _).map_add (η P ≫ a) (η P ≫ b)) }
  let v : (𝟙_ A ⟶ S.obj (𝟙_ B)) ≃+ Q := w.symm.trans σ.toAddEquiv
  have hw (b) : v (w b) = σ b := congrArg σ (w.symm_apply_apply b)
  have hv (m) : v (m ≫ (adj.unitImageMap adj α - 𝟙 _)) = θ (v m) - v m := by
    obtain ⟨b, rfl⟩ := w.surjective m
    rw [Preadditive.comp_sub, comp_id, map_sub, hw b, ← hH]
    exact congrArg (· - σ b) ((congrArg v (adj.unitSections_comp_unitImageMap adj α b)).trans
      (hw (mapUnit H b)))
  have hr (r : R) {X : A} (m : 𝟙_ A ⟶ X) : r • m = ρ r ≫ m :=
    congrArg (· ≫ m) ((unitScalar_of_iso (Iso.refl _) _).trans (by simp))
  have hv' (r : R) (m) : v (r • m) = r • v m := by
    obtain ⟨b, rfl⟩ := w.surjective m
    rw [hr, hw b, Algebra.smul_def, ← hP, mul_comm, ← map_mul]
    exact (congrArg v (adj.comp_unitSections (ρ r) b)).trans (hw _)
  refine PerfectGeneration.prop_of_fixed hN hE T ?_ hU hgen hT hpd ?_ fun y => ?_
  · exact (funext fun r => (hr r _).trans (comp_id _) :
      (fun r : R => r • 𝟙 (𝟙_ A)) = ρ) ▸ ρ.bijective
  · let f : LinearMap.ker (Linear.rightComp R (𝟙_ A) (adj.unitImageMap adj α - 𝟙 _)) →ₗ[R]
        AlgHom.equalizer θ (AlgHom.id R Q) :=
      { toFun m := ⟨v m, sub_eq_zero.1 ((hv m).symm.trans ((congrArg v m.2).trans (map_zero v)))⟩
        map_add' m m' := Subtype.ext (map_add v _ _)
        map_smul' r m := Subtype.ext (hv' r _) }
    exact Module.Finite.of_injective f fun m m' h =>
      Subtype.ext (v.injective (congrArg Subtype.val h))
  · obtain ⟨z, z', hz, h⟩ := hθ (v y)
    obtain ⟨z, rfl⟩ := v.surjective z
    obtain ⟨z', rfl⟩ := v.surjective z'
    refine ⟨z, z', v.injective ?_, v.injective ?_⟩
    · rw [hv, hz, sub_self, map_zero]
    · rw [h, map_add, hv]

end CategoryTheory.Adjunction
