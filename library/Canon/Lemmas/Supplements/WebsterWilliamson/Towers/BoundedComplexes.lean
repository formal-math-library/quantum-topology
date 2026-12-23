import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-!
# Bounded complexes of objects in a class

## Main definition

* `Supplements.Towers.boundedComplex Φ`: the complexes that are quasi-isomorphic to a bounded
  complex of objects in the class `Φ`.
-/

open CategoryTheory Limits DerivedCategory

noncomputable section

namespace Supplements.Towers

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] {Φ : ObjectProperty A} {Ψ : ObjectProperty B}

variable (Φ) in
/-- The complexes that are quasi-isomorphic to a bounded complex of objects in a class. -/
def boundedComplex : ObjectProperty (DerivedCategory A) := fun K ↦
  ∃ (P : CochainComplex A ℤ) (a b : ℤ), P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧ (∀ i, Φ (P.X i)) ∧
    Nonempty (Q.obj P ≅ K)

instance : (boundedComplex Φ).IsClosedUnderIsomorphisms where
  of_iso e := fun ⟨P, a, b, ha, hb, hP, ⟨e'⟩⟩ ↦ ⟨P, a, b, ha, hb, hP, ⟨e' ≪≫ e⟩⟩

theorem exists_isGE_isLE_of_boundedComplex {K : DerivedCategory A} (hK : boundedComplex Φ K) :
    ∃ a b, K.IsGE a ∧ K.IsLE b :=
  let ⟨_, a, b, _, _, _, ⟨e⟩⟩ := hK
  ⟨a, b, TStructure.t.isGE_of_iso e a, TStructure.t.isLE_of_iso e b⟩

theorem boundedComplex_mapDerivedCategory (M : A ⥤ B) [M.Additive] [PreservesFiniteLimits M]
    [PreservesFiniteColimits M] (hM : ∀ V, Φ V → Ψ (M.obj V)) {K : DerivedCategory A}
    (hK : boundedComplex Φ K) : boundedComplex Ψ (M.mapDerivedCategory.obj K) :=
  let ⟨P, a, b, _, _, hP, ⟨e⟩⟩ := hK
  ⟨(M.mapHomologicalComplex _).obj P, a, b, inferInstance, inferInstance, fun i ↦ hM _ (hP i),
    ⟨(M.mapDerivedCategoryFactors.app P).symm ≪≫ M.mapDerivedCategory.mapIso e⟩⟩

end Supplements.Towers
