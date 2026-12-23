import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeChartSystem
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.RestrictedField
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

/-!
# Fields generate dg modules

Let `R` be a semifree dg algebra with bounded homology and noetherian `H₀(R)`.  The dg modules that
come from semifree models of fields by restriction of scalars generate all dg modules.

## Main results

* `SatakeTheory.MainEquivalence.forall_of_fields`
-/

universe u

open CategoryTheory Opposite Simplicial Limits Pretriangulated SSet InfinityCat InfinityFoundations

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DGModule CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **Fields generate** the modules over a bounded algebra with noetherian homology in degree
zero. -/
theorem forall_of_fields [IsNoetherianRing (zeroHomology R.1)] (N : ℕ)
    (hN : ∀ n : ℤ, N ≤ n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    (Q : ObjectProperty (StableHomotopy (isStableCategory_moduleCategory R)))
    [Q.IsLocalizing.{u}]
    (h : ∀ (S : {R : CommDGAlgCat.{u} k // IsSemifree R}) (f : R.1 ⟶ S.1),
      (∀ i : ℤ, i ≠ 0 → (DGModule.self S.1.obj).HomologyVanishes i) → IsField (zeroHomology S.1) →
        ∃ H : StableHomotopy (isStableCategory_moduleCategory S) ⥤
            StableHomotopy (isStableCategory_moduleCategory R),
          Nonempty (StableHomotopy.map _ _ (moduleCategoryBaseChange f) ⊣ H) ∧
            ∀ X, Q (H.obj X)) (X) : Q X := by
  have hR := isStableCategory_moduleCategory R
  have := hR.quasicategory
  let := hoPreadditive hR
  let := suspensionHasShift hR
  have := hasZeroObject_hoFunctor hR.exists_zero
  have := additive_shiftFunctor_hoFunctor hR
  let := cofiberPretriangulated hR (suspensionShiftIso hR)
  have := isTriangulated_of_isCofiberTriangle (suspensionShiftIso hR) hR fun _ => Iff.rfl
  let Q' : ObjectProperty (hoFunctor.obj (moduleCategory R)) := Q
  have : Q'.IsTriangulated := (inferInstance : Q.IsTriangulated)
  have : Q'.IsClosedUnderIsomorphisms := (inferInstance : Q.IsClosedUnderIsomorphisms)
  have : ∀ J : Type u, Q'.IsClosedUnderColimitsOfShape (Discrete J) :=
    fun J => (inferInstance : Q.IsClosedUnderColimitsOfShape (Discrete J))
  refine forall_of_prime_modules (suspensionShiftIso hR)
    (fun _ => Iff.rfl) Q' N hN (fun p hp => ?_) X
  obtain ⟨S, f, e, hS, he⟩ := exists_discrete_algebraMap R p.ResidueField
    (IsScalarTower.toAlgHom k (zeroHomology R.1) p.ResidueField)
  have hK : IsField (zeroHomology S.1) := e.toMulEquiv.isField (Field.toIsField p.ResidueField)
  have hp : ∀ a, zeroHomologyMap f a = 0 ↔ a ∈ p := fun a => by
    rw [← Ideal.algebraMap_residueField_eq_zero (I := p), ← e.map_eq_zero_iff, he]
    rfl
  obtain ⟨H, ⟨adj⟩, hH⟩ := h S f hS hK
  let := hoPreadditive (isStableCategory_moduleCategory S)
  have : HasBinaryBiproducts (hoFunctor.obj (moduleCategory S)) :=
    inferInstanceAs (HasBinaryBiproducts (StableHomotopy (isStableCategory_moduleCategory S)))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := exists_prime_module
    (suspensionShiftIso hR) adj (fun n hn => (SemifreeModule.homologyVanishes_unit_iff n).2
      fun a ha hda => hS n hn ⟨ha, hda⟩) hK
  exact ⟨_, hH _, h₁, h₂, fun a ha => h₃ a ((hp a).2 ha), fun a ha => h₄ a (mt (hp a).1 ha)⟩

end SatakeTheory.MainEquivalence
