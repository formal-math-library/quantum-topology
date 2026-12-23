import Canon.MicrolocalSheaf.HamiltonianIsotopy
import Canon.MicrolocalSheaf.SheafQuantization
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Sheaf quantisation of homogeneous Hamiltonian isotopies
-/

universe w w' u

open CategoryTheory TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

namespace MicrolocalSheaf

/-- Sheaf quantisation (Guillermou, Kashiwara and Schapira): a homogeneous Hamiltonian isotopy
`Φ` of `Ṫ*M` over an open interval of times around `0` has a locally bounded kernel on
`M × M × J` with micro-support in `Λ_Φ` and the zero section and with restriction `k_Δ` to time
zero. Two kernels with chosen identifications at time zero are isomorphic by exactly one
isomorphism that respects the identifications.

Catalogue: qt-thm-w-step-sheaves-and-legendrian-isotopy -/
theorem existsUnique_sheafQuantization {n : ℕ} {M : Type u} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : Type u) [Field k] (J : Opens ℝ) (hJ : (J : Set ℝ).OrdConnected)
    (h0 : (0 : ℝ) ∈ J)
    (Φ : ℝ → Manifold.CotangentBundle (𝓡 n) M → Manifold.CotangentBundle (𝓡 n) M)
    (hΦ : IsHomogeneousHamiltonianIsotopy (𝓡 n) (J : Set ℝ) Φ)
    [HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J)))]
    [HasDerivedCategory.{w'} (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M)))] :
    (∃ K : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J))),
      IsLocallyBounded K ∧
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} ∧
        Nonempty ((derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅
          diagonalConstantSheaf k M)) ∧
      ∀ (K K' : DerivedCategory (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (M × M × J))))
        (α : (derivedInverseImage k (timeZeroSlice M J h0)).obj K ≅ diagonalConstantSheaf k M)
        (α' : (derivedInverseImage k (timeZeroSlice M J h0)).obj K' ≅ diagonalConstantSheaf k M),
        IsLocallyBounded K → IsLocallyBounded K' →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        microSupport ((𝓡 n).prod ((𝓡 n).prod 𝓘(ℝ, ℝ))) K' ⊆
          isotopyLagrangian (𝓡 n) J Φ ∪ {P | P.2 = 0} →
        ∃! e : K ≅ K',
          (derivedInverseImage k (timeZeroSlice M J h0)).map e.hom ≫ α'.hom = α.hom := sorry

end MicrolocalSheaf
