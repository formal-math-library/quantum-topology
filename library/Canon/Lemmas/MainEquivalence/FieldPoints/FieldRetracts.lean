/-
Over a field an object is a direct summand of what a faithful change of the field makes of it.
-/
import Canon.Lemmas.LanglandsTheory.PushAmplitude.LinearLift
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Direct summands over a field

Let `O` be a compact object of a triangulated category with coproducts which detects zero objects,
has no arrows between different shifts of itself and has a field as endomorphisms.  An arrow that is
injective on the arrows from the shifts of `O` has a retraction.  So the unit of an adjunction has a
retraction at each object if the left adjoint does not kill `O`.

## Main results

* `SatakeTheory.MainEquivalence.exists_retraction_of_injective`
* `SatakeTheory.MainEquivalence.exists_retraction_of_ne_zero`
* `SatakeTheory.MainEquivalence.exists_retraction_unit`
-/

universe w

open CategoryTheory Category Limits Pretriangulated LanglandsTheory
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] {O : C} {K : Type*} [Field K] {ρ : K →+* End O}
  (hρ : Function.Bijective ρ) (hc : ∀ n : ℤ, factorsFiniteSums.{w} C (O⟦n⟧))
  (hgen : ∀ X : C, (∀ (n : ℤ) (f : O⟦n⟧ ⟶ X), f = 0) → IsZero X)
  (hO : ∀ a b : ℤ, a ≠ b → ∀ f : O⟦a⟧ ⟶ O⟦b⟧, f = 0)

include hρ hc hgen hO

/-- **An arrow that is injective on the arrows from the shifts of the generator has a
retraction.** -/
theorem exists_retraction_of_injective {M N : C} (u : M ⟶ N)
    (hu : ∀ (n : ℤ) (f : O⟦n⟧ ⟶ M), f ≫ u = 0 → f = 0) : ∃ r, u ≫ r = 𝟙 M := by
  let : ∀ (n : ℤ) (X : C), Module K (O⟦n⟧ ⟶ X) := fun n X => scalarModule ρ n X
  let v (n : ℤ) : (O⟦n⟧ ⟶ M) →ₗ[K] (O⟦n⟧ ⟶ N) :=
    { toFun := fun f => f ≫ u
      map_add' := fun _ _ => Preadditive.add_comp _ _ _ _ _ _
      map_smul' := fun _ _ => assoc _ _ _ }
  have hv (n : ℤ) : ∃ s, s ∘ₗ v n = LinearMap.id :=
    (v n).exists_leftInverse_of_injective ((LinearMap.ker_eq_bot').2 (hu n))
  choose s hs using hv
  obtain ⟨g, hg⟩ := exists_forall_comp_eq_of_linear ρ hρ hc hgen hO
    (fun n => (s n).toAddMonoidHom) fun n a x => (s n).map_smul a x
  have h (n : ℤ) (f : O⟦n⟧ ⟶ M) : f ≫ u ≫ g = f :=
    ((assoc _ _ _).symm.trans (hg n _)).trans (LinearMap.congr_fun (hs n) f)
  have : IsIso (u ≫ g) := isIso_of_bijective_of_detects (fun n : ℤ => O⟦n⟧)
    (fun a m => ⟨a + m, ⟨(shiftFunctorAdd C a m).app O⟩⟩) hgen _ fun n =>
      (congrArg Function.Bijective (funext (h n))).mpr Function.bijective_id
  exact ⟨g ≫ inv (u ≫ g), by rw [← assoc, IsIso.hom_inv_id]⟩

/-- **An arrow from a shift of the generator** has a retraction if it is not zero. -/
theorem exists_retraction_of_ne_zero {n : ℤ} {M : C} {f : O⟦n⟧ ⟶ M} (hf : f ≠ 0) :
    ∃ r, f ≫ r = 𝟙 _ := by
  refine exists_retraction_of_injective hρ hc hgen hO f fun m g hg => ?_
  rcases eq_or_ne m n with rfl | hmn
  · obtain ⟨a, rfl⟩ := (shiftScalar_bijective ρ hρ m).2 g
    by_contra ha
    have ha₀ : a ≠ 0 := fun h => ha (h ▸ map_zero (shiftScalar ρ m))
    refine hf ?_
    have h₁ : (shiftScalar ρ m (a * a⁻¹) : O⟦m⟧ ⟶ O⟦m⟧) ≫ f = f := by
      rw [mul_inv_cancel₀ ha₀, map_one]
      exact id_comp f
    have h₂ : (shiftScalar ρ m (a * a⁻¹) : O⟦m⟧ ⟶ O⟦m⟧) =
        (shiftScalar ρ m a⁻¹ : O⟦m⟧ ⟶ O⟦m⟧) ≫ (shiftScalar ρ m a : O⟦m⟧ ⟶ O⟦m⟧) :=
      map_mul (shiftScalar ρ m) _ _
    rw [← h₁, h₂, assoc, hg, comp_zero]
  · exact hO m n hmn g

omit hc in
/-- An arrow from the generator has a retraction if it is not zero. -/
theorem exists_retraction_of_generator (hc : factorsFiniteSums.{w} C O) {M : C} {f : O ⟶ M}
    (hf : f ≠ 0) : ∃ r, f ≫ r = 𝟙 O := by
  let σ := (shiftFunctorZero C ℤ).app O
  obtain ⟨r, hr⟩ := exists_retraction_of_ne_zero hρ
    (fun n => (factorsFiniteSums.{w} C).le_shift n _ hc) hgen hO
    (f := σ.hom ≫ f) fun h => hf ((cancel_epi σ.hom).1 (h.trans comp_zero.symm))
  refine ⟨r ≫ σ.hom, (cancel_epi σ.hom).1 ?_⟩
  rw [← assoc, ← assoc, hr, id_comp]
  exact (comp_id _).symm

/-- **The unit of an adjunction has a retraction** if the left adjoint does not kill the
generator. -/
theorem exists_retraction_unit {D : Type*} [Category* D] [HasZeroMorphisms D] {F : C ⥤ D}
    [F.PreservesZeroMorphisms] {G : D ⥤ C} (adj : F ⊣ G) (hF : ∀ n : ℤ, ¬ IsZero (F.obj (O⟦n⟧)))
    (M : C) : ∃ r, adj.unit.app M ≫ r = 𝟙 M := by
  refine exists_retraction_of_injective hρ hc hgen hO _ fun n f hf => by_contra fun hf₀ => ?_
  obtain ⟨r, hr⟩ := exists_retraction_of_ne_zero hρ hc hgen hO hf₀
  refine hF n ((IsZero.iff_id_eq_zero _).2 ?_)
  have h : F.map f = 0 := by
    rw [← comp_id (F.map f), ← adj.left_triangle_components M, ← assoc, ← F.map_comp, hf,
      F.map_zero, zero_comp]
  rw [← F.map_id, ← hr, F.map_comp, h, zero_comp]

end SatakeTheory.MainEquivalence
