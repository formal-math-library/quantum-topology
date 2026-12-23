/-
The graph algebra is a tensor power of the coend of the entries with a crossed product.
-/
import Canon.Lemmas.Supplements.FockRosly.TurnedPower

/-!
# The graph algebra as a crossed power of the coend

The algebra given by the entries of the holonomies and their relations is the space that the source
starts from, the tensor power of the coend `F` of all `W* ⊗ W` with one factor for each edge, with
the product in which the two factors of an edge are multiplied in `F` and those of different edges
pass each other as their half-edges do at the vertices.

## Main results

* `Combinatorics.CiliatedGraph.GraphAlgebra.exists_equiv_tensorPow`: for a given braided structure.
* `FurtherNotions.exists_graphAlgebra_equiv_tensorPow`: for the braided structure of the R-matrix.
-/

open PowerSeries CategoryTheory MonoidalCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory FurtherTheory.FockRosly GluingPattern Supplements.FockRosly

noncomputable section

variable {𝔥 : Type} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  {V H : Type} [Finite V] [Finite H] {Γ : CiliatedGraph V H} {S : Set H}

open Classical in
/-- **The graph algebra is the tensor power of the coend** `F` of the entries, one factor for each
edge in a numbering `e` of the edges, with the crossed product: as an algebra, and as a
representation of the quantum group of the gauge group on the spaces `W* ⊗ W` at the ends of the
edges. The factor of an edge maps to its entries, their legs turned by a twist `θ`. -/
theorem Combinatorics.CiliatedGraph.GraphAlgebra.exists_equiv_tensorPow
    [BraidedCategory (HadicWeightRep Λ B α)] (hS : Γ.IsOrientation S)
    (hβ : ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (β_ M N).hom)
    {θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)} (hθ : TensorCat.IsTwist θ)
    {n : ℕ} (σ : Fin n ≃ S) {e : ℕ → H} (he : ∀ i : Fin n, e i = σ i) :
    ∃ Ψ : (tensorPow (coendModule Λ B α) n : ModuleCat ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧] Γ.GraphAlgebra hS hβ,
      (∀ x y, Ψ ((tensorPowMul (fun i => ModuleCat.ofHom (edgeMul Γ (e i)))
        (fun i j => ModuleCat.ofHom (edgeSwap Γ (e j) (e i))) n).hom (x ⊗ₜ[ℂ⟦X⟧] y)) = Ψ x * Ψ y) ∧
      (∀ W : ℕ → HadicWeightRep Λ B α, IsEquivariant (Γ.GraphAlgebra hS hβ).op
        (entryPower Γ e W n) (Ψ.toLinearMap ∘ₗ entryPowerIncl Γ e W n)) ∧
      ∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Ψ ((AGS.factorIncl (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ⟦X⟧ _ coendOne)) n i).hom
          (EntryCoend.incl W z)) = turnedEntry Γ θ S (σ i) W z :=
  exists_equivariantEquiv_tensorPow hS hβ hθ σ he

namespace FurtherNotions

attribute [local instance] rMatrixBraided

open Classical in
/-- **The graph algebra of the R-matrix is the tensor power of the coend** `F` of the entries, one
factor for each edge in a numbering `e` of the edges, with the crossed product, as an algebra and as
a representation. -/
theorem exists_graphAlgebra_equiv_tensorPow (hS : Γ.IsOrientation S)
    {θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)} (hθ : TensorCat.IsTwist θ)
    {n : ℕ} (σ : Fin n ≃ S) {e : ℕ → H} (he : ∀ i : Fin n, e i = σ i) :
    ∃ Ψ : (tensorPow (coendModule Λ B α) n : ModuleCat ℂ⟦X⟧) ≃ₗ[ℂ⟦X⟧] graphAlgebra Γ hS Λ B α,
      (∀ x y, Ψ ((tensorPowMul (fun i => ModuleCat.ofHom (edgeMul Γ (e i)))
        (fun i j => ModuleCat.ofHom (edgeSwap Γ (e j) (e i))) n).hom (x ⊗ₜ[ℂ⟦X⟧] y)) = Ψ x * Ψ y) ∧
      (∀ W : ℕ → HadicWeightRep Λ B α, IsEquivariant (graphAlgebra Γ hS Λ B α).op
        (entryPower Γ e W n) (Ψ.toLinearMap ∘ₗ entryPowerIncl Γ e W n)) ∧
      ∀ (i : Fin n) (W : HadicWeightRep Λ B α) (z : EntrySpace W),
        Ψ ((AGS.factorIncl (ModuleCat.ofHom (LinearMap.toSpanSingleton ℂ⟦X⟧ _ coendOne)) n i).hom
          (EntryCoend.incl W z)) = turnedEntry Γ θ S (σ i) W z :=
  exists_equivariantEquiv_tensorPow hS (isRMatrixBraiding_braiding Λ B α) hθ σ he

end FurtherNotions

end
