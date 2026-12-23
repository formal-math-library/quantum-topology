/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CategoryTheory.Linear.Semisimple
import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.LanglandsStatement.Satake.IntersectionCohomologySystemSimple
import Canon.Lemmas.LanglandsStatement.Satake.LevelExtensions
import Canon.Lemmas.SatakeTheory.CohomologyNotions.StableColimit

/-!
# The levels of a semisimple Satake category are semisimple

An object of the Satake category at a level is the member there of an object of the category, and
maps of such objects come from the level. So an extension of one intersection cohomology module by
another splits at the level when the Satake category is semisimple.

## Main results

* `SatakeTheory.isSumOfIntersectionCohomologyAtLevels`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
  MatrixRealisation Opposite

namespace SatakeTheory

/-- A non-zero map from a simple object in a semisimple category has a retraction. -/
theorem exists_retraction_of_isSemisimpleObject {C : Type*} [Category* C] [Preadditive C] {A M : C}
    (hM : IsSemisimpleObject M) {i : A ⟶ M} (hi : i ≠ 0)
    (h : ∀ S : C, Simple S → ∀ f : A ⟶ S, f ≠ 0 → IsIso f) : ∃ r, i ≫ r = 𝟙 A := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hM
  obtain ⟨j, hj⟩ : ∃ j, i ≫ e.inv ≫ b.π j ≠ 0 := by
    by_contra! h0
    refine hi ?_
    rw [← cancel_mono e.inv, zero_comp, ← Category.comp_id (i ≫ e.inv),
      ← CategoryTheory.Limits.IsBilimit.total hb, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← Category.assoc, Category.assoc i, h0, zero_comp]
  have := h (S j) (hS j) _ hj
  exact ⟨e.inv ≫ b.π j ≫ inv (i ≫ e.inv ≫ b.π j), by
    simpa only [Category.assoc] using IsIso.hom_inv_id (i ≫ e.inv ≫ b.π j)⟩

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- **The levels are semisimple when the Satake category is.** -/
theorem isSumOfIntersectionCohomologyAtLevels (hss : IsSemisimpleCategory (ρ.SatakeCategory P)) :
    ρ.IsSumOfIntersectionCohomologyAtLevels P := by
  have hfaith : ∀ n, (pushforwardDModule (ρ.ambientInclusion n k)).Faithful := fun n =>
    ⟨fun {M M'} _ _ h => by
      have := ρ.isClosedImmersion_ambientInclusion n k
      exact (bijective_map_pushforwardDModule _ M M').1 h⟩
  have hfull : ∀ n, (pushforwardDModule (ρ.ambientInclusion n k)).Full := fun n =>
    ⟨fun {M M'} => by
      have := ρ.isClosedImmersion_ambientInclusion n k
      exact (bijective_map_pushforwardDModule _ M M').2⟩
  refine isSumOfIntersectionCohomologyAtLevels_of_extensions hG P ρ
    fun {N l m} hl hm {A M B i q w} hS hM hA hB => ?_
  obtain ⟨A', hsA, hA'⟩ := ρ.exists_isIntersectionCohomology_stableFrom hG P hl hA.1
  obtain ⟨M', ⟨e⟩, hsM, hM'⟩ := LanglandsSatake.exists_satakeCategory_of_module ρ hG hM
  obtain ⟨a⟩ := IsIntersectionCohomology.nonempty_iso hG P ρ hl (hA' N le_rfl) hA
  let j : A' ⟶ M' := ObjectProperty.homMk
    (StableSystemCat.extendHom hsA hsM (a.hom ≫ i ≫ e.inv))
  have := hS.mono_f
  have hj : j ≠ 0 := fun h => by
    have h0 : a.hom ≫ i ≫ e.inv = 0 := StableSystemCat.extendHom_injective hsA hsM
      ((congrArg (fun f => f.hom) h).trans (map_zero _).symm)
    obtain ⟨hq, _⟩ := IsIntersectionCohomology.isSimpleDModule hG P ρ hl hA
    refine Simple.not_isZero (⟨A, hq⟩ : DModule _)
      ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _ ?_))
    exact (cancel_mono i).1 (by simpa using h0)
  obtain ⟨r, hr⟩ := exists_retraction_of_isSemisimpleObject (hss.isSemisimpleObject M') hj
    fun S _ f hf => by
      obtain ⟨ν, hν, hS⟩ := exists_isIntersectionCohomologySystem_of_simple hG P ρ S
      exact isIso_of_ne_zero_intersectionCohomologySystem hG P ρ hl hν ⟨N, hA'⟩ hS hf
  obtain ⟨r', hr'⟩ := StableSystemCat.extendHom_surjective (R := k) hsM hsA r.hom
  have h1 : (a.hom ≫ i ≫ e.inv) ≫ r' = 𝟙 _ := StableSystemCat.extendHom_injective hsA hsA <| by
    rw [StableSystemCat.extendHom_id, ← StableSystemCat.extendHom_comp hsA hsM hsA, hr']
    exact congrArg (fun f => f.hom) hr
  exact ⟨e.inv ≫ r' ≫ a.hom, by
    rw [← cancel_epi a.hom, ← cancel_mono a.inv]
    simpa using h1⟩

end SatakeTheory
