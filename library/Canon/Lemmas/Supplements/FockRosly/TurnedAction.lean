/-
The action of the quantum group on the entries of a ciliated graph with their legs turned.
-/
import Canon.Lemmas.Supplements.FockRosly.TurnedProduct

/-!
# The action on the entries with turned legs

The quantum group of the gauge group acts on the entries of an edge, with their legs in the order
`W* ⊗ W`, on `W*` at the target of the edge and on `W` at its source, for a loop through the
coproduct.

## Main definitions

* `Supplements.FockRosly.edgeRep Γ e W`: the representation `W* ⊗ W` at the ends of the edge `e`.

## Main results

* `Supplements.FockRosly.isEquivariant_turnedEntry`: the entries are a map of representations.
-/

open PowerSeries CategoryTheory MonoidalCategory BraidedCategory TensorProduct QuantumGroup
  QuantumGroup.HadicWeightRep Combinatorics Combinatorics.CiliatedGraph DefectTQFT.FockRosly
  FurtherTheory FurtherTheory.FockRosly

noncomputable section

namespace Supplements.FockRosly

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]
  [BraidedCategory (HadicWeightRep Λ B α)] {V H : Type*} [Finite V] [Finite H]
  {Γ : CiliatedGraph V H} (θ : 𝟭 (HadicWeightRep Λ B α) ≅ 𝟭 (HadicWeightRep Λ B α)) {S : Set H}

open Classical in
/-- The legs of an entry may be turned before or after a generator acts at a vertex. -/
theorem intertwines_unturn (u : V) (g : 𝔥 ⊕ ι ⊕ ι) (e : H) (W : HadicWeightRep Λ B α) :
    Intertwines (unturn Γ θ e W)
      ((if Γ.vert (Γ.edgeEnd e true) = u then legMatrix (dual W) W g true else 1) *
        if Γ.vert (Γ.edgeEnd e false) = u then legMatrix (dual W) W g false else 1)
      (entryMatrix Γ u e W g) := by
  by_cases h : Γ.Before (Γ.edgeEnd e false) (Γ.edgeEnd e true)
  · rw [entryMatrix, endsAt, endOrder, if_pos h, unturn, show firstSide Γ e = false from if_pos h]
    by_cases hu : Γ.vert (Γ.edgeEnd e true) = u
    · have h₁ := (intertwines_comm_legMatrix W (dual W) g true).mul
        (intertwines_comm_legMatrix W (dual W) g false)
      rw [legMatrix_true_mul_false] at h₁
      have h₂ : Intertwines (edgePair false W ∘ₗ (turnEquiv θ false W).symm.toLinearMap)
          (generatorMatrix (dual W ⊗ W) g) (legMatrix (dual W) W g false *
            legMatrix (dual W) W g true) := h₁.comp (intertwines_hom (turnLegs θ false W).inv g)
      simpa [hu, h.1.trans hu, legMatrix_true_mul_false] using h₂
    · simpa [hu, h.1] using Intertwines.one
  · have he : entryMatrix Γ u e W g =
        (if Γ.vert (Γ.edgeEnd e true) = u then legMatrix (dual W) W g true else 1) *
          if Γ.vert (Γ.edgeEnd e false) = u then legMatrix (dual W) W g false else 1 := by
      rw [entryMatrix, endsAt, endOrder, if_neg h]
      by_cases ht : Γ.vert (Γ.edgeEnd e true) = u <;>
        by_cases hs : Γ.vert (Γ.edgeEnd e false) = u <;> simp [ht, hs]
    rw [← he, entryMatrix, unturn, show firstSide Γ e = true from if_neg h]
    exact intertwines_lTensor_legMatrix (dual W) (θ.inv.app W) (endsAt Γ u e)

open Classical in
variable (Γ) in
/-- The representation `W* ⊗ W` of the quantum group of the gauge group in which `W*` stands at the
target of the edge `e` and `W` at its source. -/
def edgeRep (e : H) (W : HadicWeightRep Λ B α) :
    HadicWeightRep (powerLattice V Λ) (powerForm V B) (powerRoot V α) :=
  (inflate (Γ.vert (Γ.edgeEnd e true)) (dual W)).tensorObj
    (inflate (Γ.vert (Γ.edgeEnd e false)) W)

open Classical in
/-- The quantum group at each vertex acts on the entries of an edge as on `W* ⊗ W`. -/
theorem isMatrixEquivariant_turnedEntry (hS : Γ.IsOrientation S) (u : V) (e : S)
    (W : HadicWeightRep Λ B α) :
    IsMatrixEquivariant (gaugeMatrix hS u) (restrict u (edgeRep Γ e.1 W))
      (turnedEntry Γ θ S e W) := by
  intro g i j z
  have hid (z : EntrySpace W) : TensorProduct.map (restrictInflate u (Γ.vert (Γ.edgeEnd e.1 true))
      (dual W)) (restrictInflate u (Γ.vert (Γ.edgeEnd e.1 false)) W) z = z :=
    LinearMap.congr_fun (TensorProduct.map_id (R := ℂ⟦X⟧) (M := (dual W).M) (N := W.M)) z
  let P := (if Γ.vert (Γ.edgeEnd e.1 true) = u then legMatrix (dual W) W g true else 1) *
    if Γ.vert (Γ.edgeEnd e.1 false) = u then legMatrix (dual W) W g false else 1
  have h₁ := (gaugeMatrix_entry hS u g e (unturn Γ θ e.1 W z)).trans
    (matrixMap_comp (intertwines_unturn θ u g e.1 W) _ z)
  have h₂ := (LinearMap.congr_fun (intertwines_restrict_tensorObj u (Γ.vert (Γ.edgeEnd e.1 true))
    (Γ.vert (Γ.edgeEnd e.1 false)) (dual W) W g i j) z).trans (congrArg (P i j) (hid z))
  have h₃ := generatorMatrix_pullback_tensorObj (factorHom u)
    (inflate (Γ.vert (Γ.edgeEnd e.1 true)) (dual W))
    (inflate (Γ.vert (Γ.edgeEnd e.1 false)) W) g
  exact (congrFun₂ h₁ i j).trans (congrArg (turnedEntry Γ θ S e W) ((h₂.symm.trans (hid _)).trans
    (LinearMap.congr_fun (congrFun₂ h₃ i j) z).symm))

open Classical in
/-- **The entries of an edge are a map of representations** from `W* ⊗ W`, with `W*` at its target
and `W` at its source. -/
theorem isEquivariant_turnedEntry (hS : Γ.IsOrientation S) (e : S) (W : HadicWeightRep Λ B α) :
    IsEquivariant (Γ.gaugeAlgebra (Λ := Λ) (B := B) (α := α) hS).op (edgeRep Γ e.1 W)
      (turnedEntry Γ θ S e W) :=
  isEquivariant_powerOp fun u => (isMatrixEquivariant_turnedEntry θ hS u e W).isEquivariant

end Supplements.FockRosly
