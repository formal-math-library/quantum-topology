import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Unique
import Canon.Lemmas.Subfactor.Transport.Image
import Canon.Lemmas.Subfactor.Transport.Index
import Canon.Lemmas.Subfactor.PrincipalGraphTransport

/-!
# A subfactor of one hyperfinite factor of type II₁ is found in every one

Let `N₁ ≤ M₁` be factors of type II₁ with `M₁` hyperfinite. By the uniqueness of the hyperfinite
factor of type II₁ there is a star-isomorphism of `M₁` onto any other hyperfinite factor `M₂` of
type II₁; the image of `N₁` is a von Neumann subalgebra `N₂ ≤ M₂`, again a factor of type II₁,
and the index and the two principal graphs of the pair are carried over.

## Main statements

* `Subfactor.exists_le_of_isHyperfinite`: a subfactor of a hyperfinite factor of type II₁ with
  given index, principal graph and dual principal graph exists in every hyperfinite factor of
  type II₁.
-/

namespace Subfactor

open VonNeumannAlgebra

universe u₁ u₂ v v'

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Transport of a subfactor to every hyperfinite factor of type II₁.** Let `N₁ ≤ M₁` be
factors of type II₁ with `M₁` hyperfinite, with principal graph `Γ` and dual principal graph
`Γ'`. Then every hyperfinite factor `M₂` of type II₁ has a subfactor `N₂ ≤ M₂` of type II₁ with
the same index, principal graph `Γ` and dual principal graph `Γ'`. -/
theorem exists_le_of_isHyperfinite {N₁ M₁ : VonNeumannAlgebra H₁} (hle : N₁ ≤ M₁)
    (hM₁ : M₁.IsIIOneFactor) (hyp₁ : M₁.IsHyperfiniteB) (hN₁ : N₁.IsIIOneFactor)
    {V : Type v} (Γ : PointedGraph V) {V' : Type v'} (Γ' : PointedGraph V')
    (hΓ : IsPrincipalGraph (Subalgebra.comap M₁.toSubalgebra.val N₁.toSubalgebra) Γ)
    (hΓ' : IsDualPrincipalGraph (Subalgebra.comap M₁.toSubalgebra.val N₁.toSubalgebra) Γ')
    (M₂ : VonNeumannAlgebra H₂) (hM₂ : M₂.IsIIOneFactor) (hyp₂ : M₂.IsHyperfiniteB) :
    ∃ N₂ : VonNeumannAlgebra H₂, N₂ ≤ M₂ ∧ N₂.IsIIOneFactor ∧
      jonesIndex N₂ M₂ = jonesIndex N₁ M₁ ∧
      IsPrincipalGraph (Subalgebra.comap M₂.toSubalgebra.val N₂.toSubalgebra) Γ ∧
      IsDualPrincipalGraph (Subalgebra.comap M₂.toSubalgebra.val N₂.toSubalgebra) Γ' := by
  obtain ⟨φ⟩ := nonempty_starAlgEquiv_of_isHyperfinite hM₁ hyp₁ hM₂ hyp₂
  obtain ⟨N₂, hN₂, hφ⟩ := exists_vonNeumannAlgebra_map hM₁ hM₂ φ hle
  exact ⟨N₂, hN₂, isIIOneFactor_of_starAlgEquiv hM₂ φ hle hN₂ hφ hN₁,
    jonesIndex_eq_of_starAlgEquiv hM₁ hM₂ φ hle hN₂ hφ hN₁,
    (isPrincipalGraph_comap_iff_of_starAlgEquiv φ hφ Γ).mpr hΓ,
    (isDualPrincipalGraph_comap_iff_of_starAlgEquiv φ hφ Γ').mpr hΓ'⟩

end Subfactor
