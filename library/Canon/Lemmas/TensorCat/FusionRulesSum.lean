/-
Fusion rules as decompositions of tensor products.
-/
import Canon.Lemmas.TensorCat.HasFusionRules

/-!
# Fusion rules and direct sums

`TensorCat.HasFusionRules` asks of the fusion rules `N` of a fusion category that the morphisms from
`L l` to `L i ⊗ L j` have dimension `N i j l`.  This says that `L i ⊗ L j` is the direct sum of the
objects `L l`, each taken `N i j l` times.

## Main results

* `TensorCat.hasFusionRules_iff_nonempty_iso_biproduct`: the fusion rules by direct sums.
-/

open CategoryTheory Limits MonoidalCategory

namespace TensorCat

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι] [Finite ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- **Fusion rules by direct sums**: the representatives `L` of the simple objects, with `L 0` the
unit object, have the fusion rules `N` exactly when every product `L i ⊗ L j` is the direct sum of
the objects `L l`, each taken `N i j l` times. -/
theorem hasFusionRules_iff_nonempty_iso_biproduct [HasFiniteBiproducts C] :
    HasFusionRules k N L ↔ Nonempty (L 0 ≅ 𝟙_ C) ∧ (∀ i, Simple (L i)) ∧
      (∀ i j, Nonempty (L i ≅ L j) → i = j) ∧ (∀ X : C, Simple X → ∃ i, Nonempty (X ≅ L i)) ∧
      ∀ i j, Nonempty (L i ⊗ L j ≅ ⨁ fun l => ⨁ fun _ : Fin (N i j l) => L l) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i j => ?_⟩,
    fun ⟨h0, hs, hi, hex, h⟩ => .of_bicone h0 hs hi hex fun i j => ?_⟩
  · obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hc⟩ := RealisesFusionRules.exists_bicone h i j
    let σ : Fin n ≃ Σ l, Fin (N i j l) := (Equiv.sigmaFiberEquiv c).symm.trans
      (Equiv.sigmaCongrRight fun l => Finite.equivFinOfCardEq (hc l))
    exact ⟨e ≪≫ biproduct.uniqueUpToIso _ hb ≪≫
      biproduct.whiskerEquiv (g := fun p : Σ l, Fin (N i j l) => L p.1) σ (fun a => Iso.refl _) ≪≫
      (biproductBiproductIso (fun l => Fin (N i j l)) fun l _ => L l).symm⟩
  · obtain ⟨e⟩ := h i j
    let σ := (Finite.equivFin (Σ l, Fin (N i j l))).symm
    refine ⟨_, fun a => (σ a).1, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
      ⟨e ≪≫ biproductBiproductIso (fun l => Fin (N i j l)) (fun l _ => L l) ≪≫
        (biproduct.whiskerEquiv (g := fun p : Σ l, Fin (N i j l) => L p.1) σ
          fun a => Iso.refl _).symm⟩, fun l => ?_⟩
    rw [Nat.card_congr ((σ.subtypeEquiv fun a => Iff.rfl).trans
      (Equiv.sigmaSubtype l : {p : Σ l, Fin (N i j l) // p.1 = l} ≃ Fin (N i j l))), Nat.card_fin]

end TensorCat
