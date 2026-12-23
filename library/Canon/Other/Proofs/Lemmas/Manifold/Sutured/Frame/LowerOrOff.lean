import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.LowerLabels
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Sorting.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Splitting.Arcs
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity
import Canon.Other.Proofs.Manifold.EulerCharacteristic

/-!
# A good sheet that lowers the children or misses the cores

The sheet is swapped for one that meets the discs of a splitting of the frame in arcs, and then
either so that the cut sorts the parts, when the children are lower by their labels, or so that it
is off all cores above a given height.

## Main results

* `Canon.Sutured.Frame.exists_lower_or_off`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {O : Set SphereThree} {P : Piece SphereThree} {φ ψ : SphereThree → ℂ}

/-- A good sheet can be swapped so that the children are lower in the measure or so that it is off
all cores above a given height. -/
theorem Frame.exists_lower_or_off {G : (SphereThree → ℂ) → Prop}
    (hswap : ∀ φ φ', G φ → P.IsSheet φ' → P.MeetsEdge φ' → EqOn φ' φ P.edge →
      (∃ θ : SphereThree → ℝ, ContinuousOn θ P.side ∧
        ∀ x ∈ P.side, Complex.exp (θ x * Complex.I) * φ x = φ' x) →
      (∀ x ∈ P.sheet φ', IsEmpty (connectedComponentIn (P.sheet φ') x ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      eulerCharacteristic (P.sheet φ) ≤ eulerCharacteristic (P.sheet φ') → G φ')
    (hG : ∀ χ, G χ → P.IsSheet χ ∧ P.MeetsEdge χ ∧ (∀ Q, P.IsChild χ Q → Q.IsTaut) ∧
      (∀ Q, P.IsChild χ Q → Q.sutures.Nonempty) ∧
      ∀ a : {y | 0 < P.height y ∧ χ y = 1}, Injective (FundamentalGroup.map
        (⟨Set.inclusion fun _ h => h.1, continuous_inclusion _⟩ :
          C({y | 0 < P.height y ∧ χ y = 1}, {y | 0 < P.height y})) a))
    (hE : IsConnected P.edge) (F : Frame O P) (hφ : G φ) {η : ℝ} (hη : 0 < η) :
    ∃ φ', G φ' ∧
      ((∃ ε, P.IsAdmissibleWidth φ' ε ∧ ∀ P', P.IsChildOfWidth φ' ε P' →
          ∃ F' : Frame O P', Frame.MeasureLT O F'.measure F.measure) ∨
        ∀ i x, η ≤ P.height x → 0 ≤ F.core i x → φ' x ≠ 1) := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  obtain ⟨hs, hm, -⟩ := hG φ hφ
  obtain ⟨ψ, φ₁, hψ, hsplit, hs₁, hm₁, he₁, hθ₁, hfree₁, hchi₁, hpos⟩ :=
    F.exists_splitting_arcs hs hm
  obtain ⟨φ', hφ', hpos', h⟩ := F.exists_sorts_or_off hswap
    (fun χ hχ => ⟨(hG χ hχ).1, (hG χ hχ).2.1, (hG χ hχ).2.2.2.2⟩) hψ hsplit
    (hswap φ φ₁ hφ hs₁ hm₁ he₁ hθ₁ hfree₁ hchi₁) hpos hη
  refine ⟨φ', hφ', h.imp_left fun hsort => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG φ' hφ'
  exact F.exists_lower_of_sorts (ManifoldOrientation.sphere 3) h1 h2 hE hψ hpos' h3 h4 h5 hsort

end Canon.Sutured

end
