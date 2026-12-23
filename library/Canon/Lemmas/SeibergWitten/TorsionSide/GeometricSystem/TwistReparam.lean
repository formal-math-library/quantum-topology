/-
Twisted tubes and the pieces of link complements.
-/
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SurgeryDrilling

/-!
# Twisting a tube reparametrises the ends

The complement of a link with a twisted tube is that with the tube, the coordinates of each end
torus changed by a shear fixing the meridian.

* `SeibergWitten.TorsionSide.linkPiece_twist`: the equation.
-/

open scoped Manifold ContDiff Topology
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [SecondCountableTopology M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- **Twisting a tube reparametrises the piece**: the end tori are sheared, the meridians fixed. -/
theorem linkPiece_twist (T : Tube L) (o : Manifold.Orientation (𝓡 3) M) (k : Fin n → ℤ) :
    linkPiece (T.twist k) o =
      (linkPiece T o).reparam fun i => slopeDiffeomorph 1 0 (k i) 1 (by simp) := by
  have h : ∀ (i : Fin n) (x : Torus × ℝ), punctMap (T.twist k) i x =
      punctMap T i (slopeDiffeomorph 1 0 (k i) 1 (by simp) x.1, x.2) := by
    rintro i ⟨⟨z, z'⟩, s⟩
    obtain ⟨t, rfl⟩ := (⟨Complex.arg z, Circle.exp_arg z⟩ : ∃ t, Circle.exp t = z)
    obtain ⟨θ, rfl⟩ := (⟨Complex.arg z', Circle.exp_arg z'⟩ : ∃ θ, Circle.exp θ = z')
    rw [slopeDiffeomorph_exp, punctMap_exp, punctMap_exp, Tube.twist_apply, ← Complex.exp_add]
    push_cast
    ring_nf
  simp only [linkPiece, TorusManifold.reparam]
  congr 1
  funext i
  exact ContinuousMap.ext fun x => Subtype.ext (h i x)

end SeibergWitten.TorsionSide

end
