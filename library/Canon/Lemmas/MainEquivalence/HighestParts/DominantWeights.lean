import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.Lemmas.SatakeCategory.DualGroup.HighestWeightTensor

/-!
# Representations with negative weights only

The highest weights of the irreducible representations of a connected reductive group are dominant.
So a non-zero representation has a dominant weight. If a one-parameter group of the torus is not
negative at dominant weights, each non-zero representation has a weight that is at least zero.

## Main result

* `MainEquivalence.subsingleton_of_weightSpace_eq_bot`
-/

universe u

open HopfAlgebra

namespace MainEquivalence

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X] {l : X →+ ℤ}
  [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [Module.Free ℤ X] [Module.Finite ℤ X] {T : BorelTorus k H X} (hH : IsReductive k H)

include hH in
/-- A representation with negative weights only is zero. -/
theorem subsingleton_of_weightSpace_eq_bot (hl : ∀ μ, T.IsDominantWeight μ → 0 ≤ l μ)
    (V : FDComod.{u, u} k H) (hV : ∀ n, 0 ≤ n → FDComod.weightSpace
      ((AddMonoidAlgebra.mapDomainBialgHom k l).comp T.torus) V n = ⊥) : Subsingleton V := by
  have : Algebra.Smooth k H := hH.1
  obtain ⟨ι, _, R, -, _, ⟨G⟩⟩ := hH.exists_rootDecomposition T.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero T.torus_surjective T.isMaximalTorus
      hH hξ
  obtain ⟨b, F, -, -, hF⟩ := G.exists_triangularFrame_borelLie
  have key (χ : X) : FDComod.weightSpace T.torus V χ = ⊥ := by
    by_contra h
    obtain ⟨Z, s, _, hs, -⟩ :=
      SatakeCategory.exists_simple_hom_of_weight T.torus hH.isActSemisimple V h
    obtain ⟨μ, hμ, -⟩ := BorelTorus.existsUnique_isHighestWeight hF Z
    obtain ⟨x, hx, hx0⟩ := (BorelTorus.isHighestWeight_iff hF).1 hμ
    have h0 := mem_weightSpace_comp (l := l) (SatakeCategory.map_mem_weightSpace T.torus s hx.mem)
    rw [hV _ (hl _ (BorelTorus.isDominantWeight_of_isHighestWeight G hμ)), Submodule.mem_bot] at h0
    exact hx0 (hs (h0.trans (map_zero _).symm))
  have h := FDComod.iSup_weightSpace T.torus V
  simp only [key, iSup_bot] at h
  exact (Submodule.subsingleton_iff k).1 (subsingleton_of_bot_eq_top h)

end MainEquivalence
