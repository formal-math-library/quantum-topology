import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.Image
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SplittingArcs
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# A splitting that a sheet meets in arcs

The discs of a splitting of the three-sphere's piece are moved off all cores into general position
with a sheet, and the sheet is swapped for one that meets them in arcs.

## Main results

* `Canon.Sutured.Frame.exists_splitting_arcs`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- A sheet that meets the edge with each component is swapped, keeping the edge and the class and
not losing Euler characteristic, for one without spheres that meets some splitting of the frame
transversally and in arcs. -/
theorem Frame.exists_splitting_arcs (F : Frame O P) (hφ : P.IsSheet φ) (hm : P.MeetsEdge φ) :
    ∃ ψ φ', P.IsDiscSystem ψ ∧ F.Splits ψ ∧ P.IsSheet φ' ∧ P.MeetsEdge φ' ∧ EqOn φ' φ P.edge ∧
      (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) ∧
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ') ∧
      Piece.IsDiscSystem.IsTransversal P ψ φ' := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨ψ, hψ, hsplit⟩ := F.exists_splitting
  set U : Set SphereThree := ⋂ i, {x | 0 ≤ P.height x ∧ 0 ≤ F.core i x}ᶜ
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    ((isClosed_le continuous_const P.continuous_height).inter
      (isClosed_le continuous_const (F.continuous_core i))).isOpen_compl
  obtain ⟨ψ', φ', hψ', hs, hm', he, hθ, hfree, hχ, ⟨G, H, hG, hsign, hfix, hH, hHm, hH01⟩, hpos⟩ :=
    hψ.exists_swap_arcs (isOrientableManifold_of_manifoldOrientation (ManifoldOrientation.sphere 3))
      hφ hm hU fun x hx => mem_iInter.2 fun i h => hsplit.1 i x h.1 h.2 hx.2
  exact ⟨ψ', φ', hψ', hsplit.image G hsign
    (fun i x hx hi => hfix x fun h => mem_iInter.1 h i ⟨hx, hi⟩) hG hH hHm hH01,
    hs, hm', he, hθ, hfree, hχ, hpos⟩

end Canon.Sutured

end
