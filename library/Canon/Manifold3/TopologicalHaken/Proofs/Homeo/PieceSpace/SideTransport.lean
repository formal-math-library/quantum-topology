/-
Transports of the boundary of a piece through the values on its straight steps.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.MirrorClasses
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.PairingClasses
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.BoundarySign.PieceSurface
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.ListedGroup.Peripheral
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PieceSpace.Basic

/-!
# Transports of the sides

An integral transport of the sides takes on a path between labels the sum of its values on the
steps of a walk of the same value, and every cocycle of the sides gives one.  As the boundary is
injective, closed boundary walks with one element in the group of the piece have the same sums.

## Main results

* `LowDimensionalTopology.PieceInput.toFun_eq_walkSum`, `LowDimensionalTopology.PieceInput.exists_transport`.
* `LowDimensionalTopology.IsPiece.walkSum_eq_of_walkElt_eq`.
-/

open Set Topology
open LowDimensionalTopology.ListedGroup
open Manifold3 (tetrahedraSpace)
open NormalSurfaces.Conjugacy (walkVal)

noncomputable section

namespace LowDimensionalTopology

namespace PieceInput

variable (x : PieceInput) (σ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ))

/-- The value of a step. -/
theorem ofAdd_edgeValue {a b : ℕ} (h : SameMember x.sides a b) :
    Multiplicative.ofAdd (x.edgeValue σ a b) = σ.toFun (stepPath h) := by
  rw [edgeValue, dif_pos h, ofAdd_toAdd]

/-- The values of the steps are a cocycle. -/
theorem isMemberCocycle_edgeValue : IsMemberCocycle x.sides (x.edgeValue σ) :=
  fun m hm a ha b hb e he h1 h2 h3 => by
  have hab : SameMember x.sides a b := ⟨h1, h2, m, hm, ha, hb⟩
  have hbe : SameMember x.sides b e := ⟨h2, h3, m, hm, hb, he⟩
  have hae : SameMember x.sides a e := ⟨h1, h3, m, hm, ha, he⟩
  apply Multiplicative.ofAdd.injective
  rw [ofAdd_add, x.ofAdd_edgeValue σ hab, x.ofAdd_edgeValue σ hbe, x.ofAdd_edgeValue σ hae,
    ← σ.map_trans]
  refine σ.map_homotopic (homotopic_iff_labelTransport.2 ?_)
  rw [(labelTransport x.sides).map_trans, labelTransport_stepPath, labelTransport_stepPath,
    labelTransport_stepPath]
  exact stepVal_mul hm ha hb he h1 h2 h3

/-- **The value on a path is the sum along a walk of its value.** -/
theorem toFun_eq_walkSum {a b : ℕ} {ha : SameMember x.sides a a} {hb : SameMember x.sides b b}
    {l : List ℕ} (hl : isWalk x.sides a b l) (γ : Path (labelVertex ha) (labelVertex hb))
    (hγ : (labelTransport x.sides).toFun γ = walkVal (stepVal x.sides) l) :
    σ.toFun γ = Multiplicative.ofAdd (walkSum (x.edgeValue σ) l) := by
  obtain ⟨δ, hδ⟩ := exists_walkPath hl
  have hδl := hδ (labelTransport x.sides) _ fun _ _ h => labelTransport_stepPath h
  rw [σ.map_homotopic (homotopic_iff_labelTransport.2 (hγ.trans hδl.symm)),
    hδ σ (fun p q => Multiplicative.ofAdd (x.edgeValue σ p q))
      fun _ _ h => (x.ofAdd_edgeValue σ h).symm, ofAdd_walkSum]

/-- **A cocycle of the sides is given by a transport.** -/
theorem exists_transport {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle x.sides c) :
    ∃ σ : PathTransport (tetrahedraSpace x.sides) (Multiplicative ℤ),
      ∀ a b, SameMember x.sides a b → x.edgeValue σ a b = c a b := by
  obtain ⟨F, hF⟩ := exists_wordHom hc
  refine ⟨(labelTransport x.sides).map F, fun a b h => ?_⟩
  apply Multiplicative.ofAdd.injective
  rw [x.ofAdd_edgeValue _ h]
  exact (congrArg F (labelTransport_stepPath h)).trans (hF a b)

end PieceInput

namespace IsPiece

variable {x : PieceInput} (hx : IsPiece x)

include hx

/-- The shape of the sides. -/
theorem sides_shape : ∀ u ∈ sideList x.1, u.length = 3 ∧ ∀ w ∈ u, w ≤ x.1.1 := fun u hu =>
  (hx.isSignedSurface.sorted u hu).2

/-- **Closed boundary walks with one element have one sum.** -/
theorem walkSum_eq_of_walkElt_eq {a w : ℕ} {P : List (List ℕ)} (h : treeTest x.1 a P = true)
    {c : ℕ → ℕ → ℤ} (hc : IsMemberCocycle x.sides c) {l l' : List ℕ}
    (hl : isWalk x.sides w w l) (hl' : isWalk x.sides w w l')
    (he : walkElt x.1 P l = walkElt x.1 P l') : walkSum c l = walkSum c l' := by
  have hw := sameMember_left hl
  have hL : ∀ m ∈ sideList x.1, ∃ M ∈ x.1.2, m ⊆ M := fun m hm =>
    exists_superset_of_mem_sideList hm
  have ha := (treeTest_iff.1 h).2.1
  obtain ⟨γ, hγ⟩ := exists_path_toListed_eq_one h hL hw ha
  obtain ⟨δ, hδ⟩ := exists_path_of_walk hl hw hw
  obtain ⟨δ', hδ'⟩ := exists_path_of_walk hl' hw hw
  have hval : ∀ (δ : Path (labelVertex hw) (labelVertex hw)) (l : List ℕ),
      (labelTransport x.sides).toFun δ = walkVal (stepVal x.sides) l →
      toListed x.1 P ((labelTransport x.1).toFun
        (δ.map (continuous_inclusion (tetrahedraSpace_subset hL)))) = walkElt x.1 P l :=
    fun δ l hδ => by
      rw [labelTransport_inclusion hL δ, show (labelTransport (x.1.1, sideList x.1)).toFun δ =
        walkVal (stepVal x.sides) l from hδ, subHom_walkVal]
      rfl
  have hconj : ∀ δ : Path (labelVertex hw) (labelVertex hw),
      loopEquiv h ha (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (δ.map (continuous_inclusion (tetrahedraSpace_subset hL)))))) =
        (toListed x.1 P ((labelTransport x.1).toFun
          (δ.map (continuous_inclusion (tetrahedraSpace_subset hL)))))⁻¹ :=
    fun δ => loopEquiv_conjPath h ha γ hγ _
  have hX := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).injective
    ((loopEquiv h ha).injective (((hconj δ).trans (by rw [hval δ l hδ, he, hval δ' l' hδ'])).trans
      (hconj δ').symm))
  let b : Canon.manifoldBoundary 3 x.space := hx.boundaryEquiv.symm (labelVertex hw)
  have hB : (δ.map hx.boundaryEquiv.symm.continuous).Homotopic
      (δ'.map hx.boundaryEquiv.symm.continuous) :=
    Path.Homotopic.Quotient.eq.1 (hx.isPi1Injective b
      (a₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ.map hx.boundaryEquiv.symm.continuous)))
      (a₂ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (δ'.map hx.boundaryEquiv.symm.continuous))) hX)
  have hS : δ.Homotopic δ' := hB.map ⟨hx.boundaryEquiv, hx.boundaryEquiv.continuous⟩
  rw [homotopic_iff_labelTransport, hδ, hδ'] at hS
  obtain ⟨F, hF⟩ := exists_wordHom hc
  exact Multiplicative.ofAdd.injective (by
    rw [← map_walkVal_eq_walkSum hF, ← map_walkVal_eq_walkSum hF, hS])

end IsPiece

end LowDimensionalTopology

end
