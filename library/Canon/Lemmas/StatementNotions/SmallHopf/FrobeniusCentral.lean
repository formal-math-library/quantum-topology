/-
The quantum Frobenius map of a surface with boundary has central values.
-/
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.MapExists
import Canon.Lemmas.ShortProofs.CharacterVariety.Model.Injective

/-!
# The values of the quantum Frobenius map

The quantum Frobenius map of a surface with boundary is determined by its values on the
coefficients of representations, and a map with these values and with central image exists.

* `StatementNotions.SmallHopf.range_le_center`: the image of the quantum Frobenius map is central.
-/

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs.CharacterVariety.Model

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

/-- There is only one quantum Frobenius map of a surface with boundary. -/
theorem eq_of_isFrobeniusMap {Fr Fr' : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hFr : IsFrobeniusMap D g Fr) (hFr' : IsFrobeniusMap D g Fr') : Fr = Fr' := by
  have h : Fr.comp (invertSecond G g) = Fr'.comp (invertSecond G g) := by
    refine PiTensorProduct.algHom_ext fun s => ?_
    obtain ⟨κ, b, hb⟩ := exists_basis_coeff G
    refine AlgHom.toLinearMap_injective (b.ext fun i => ?_)
    obtain ⟨V, hV, v, φ, h⟩ := hb i
    rw [h]
    exact (map_invertSecond_coeff hFr.1 hFr V v φ s).trans
      (map_invertSecond_coeff hFr.1 hFr' V v φ s).symm
  refine AlgHom.ext fun f => ?_
  have h1 := DFunLike.congr_fun h (invertSecond G g f)
  have h2 : invertSecond G g (invertSecond G g f) = f :=
    DFunLike.congr_fun invertSecond_invertSecond f
  simpa only [AlgHom.comp_apply, h2] using h1

/-- The quantum Frobenius map of a surface with boundary has central values. -/
theorem range_le_center (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1)
    {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}
    (hFr : IsFrobeniusMap D g Fr) : Fr.range ≤ Subalgebra.center ℂ (moduliAlgebra D g) := by
  obtain ⟨Fr', hFr', hZ⟩ :=
    exists_isFrobeniusMap_range_le_center_of_bicharacter (g := g) hFr.1 hD
  exact eq_of_isFrobeniusMap hFr hFr' ▸ hZ

end StatementNotions.SmallHopf

end
