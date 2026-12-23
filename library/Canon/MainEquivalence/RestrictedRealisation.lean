import Canon.LanglandsStatement.Satake.LatticeAmbient
import Canon.Lemmas.Hopf.BialgHomAntipode

/-!
# Restriction of matrix realisations

A faithful matrix realisation of an affine group restricts to each closed subgroup, with the same
sizes, so with the same varieties of lattices.

## Main definition

* `LanglandsStatement.MatrixRealisation.restrict σ hφ`: the restriction.
-/

universe u

noncomputable section

namespace LanglandsStatement.MatrixRealisation

variable {k H L : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  (σ : MatrixRealisation k H) {φ : H →ₐc[k] L} (hφ : Function.Surjective φ)

/-- The restriction of a matrix realisation to the closed subgroup given by a surjective
homomorphism of the functions. -/
def restrict : MatrixRealisation k L where
  count := σ.count
  size := σ.size
  coeff j a b := φ (σ.coeff j a b)
  isComatrix j := by
    obtain ⟨h₁, h₂⟩ := σ.isComatrix j
    refine ⟨fun a b => ?_, fun a b => ?_⟩
    · rw [← CoalgHomClass.map_comp_comul_apply φ, h₁, map_sum]
      rfl
    · exact (CoalgHomClass.counit_comp_apply φ _).trans (h₂ a b)
  generates := by
    rw [← top_le_iff]
    rintro x -
    obtain ⟨y, rfl⟩ := hφ x
    have hy : y ∈ Algebra.adjoin k (⋃ j, ⋃ a, ⋃ b,
        ({σ.coeff j a b, HopfAlgebra.antipode k (σ.coeff j a b)} : Set H)) :=
      σ.generates ▸ Algebra.mem_top
    have h : φ y ∈ (Algebra.adjoin k _).map (φ : H →ₐ[k] L) := Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
    rw [AlgHom.map_adjoin (φ : H →ₐ[k] L)] at h
    refine Algebra.adjoin_mono ?_ h
    rintro _ ⟨z, hz, rfl⟩
    simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hz ⊢
    obtain ⟨j, a, b, rfl | rfl⟩ := hz
    · exact ⟨j, a, b, .inl rfl⟩
    · exact ⟨j, a, b, .inr (Hopf.bialgHom_antipode φ _)⟩

/-- A realisation and its restriction have the same varieties of lattices. -/
theorem latticeAmbient_restrict (N : ℕ) (K : Type u) [CommRing K] :
    (σ.restrict hφ).latticeAmbient N K = σ.latticeAmbient N K :=
  rfl

end LanglandsStatement.MatrixRealisation

end
