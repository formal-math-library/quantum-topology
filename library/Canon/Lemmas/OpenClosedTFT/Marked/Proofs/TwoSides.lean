/-
Collars of the two sides of the seams of a marked surface.
-/
import Canon.Lemmas.Checks.AbstractCobordism.Realisation
import Canon.Lemmas.Links2.Proofs.OpenClosed.MarkedSurface

/-!
# The two sides of seams

Let some of the marks of a marked surface come in pairs, the two sides of seams.  The collars of the
sides of all seams are two disjoint collars of one curve.

## Main result

* `OpenClosedTFT.MarkedSurface.exists_sideCollars`.
-/

open Set Function Manifold Sum
open scoped Manifold ContDiff

namespace OpenClosedTFT.MarkedSurface

/-- **The two sides of seams** have disjoint collars of one curve, whose circles and intervals are
the seams. -/
theorem exists_sideCollars {γ δ α : Type} [Finite γ] [Finite α]
    (W : MarkedSurface (γ × Bool ⊕ δ) (α × Bool)) :
    ∃ (X : CompactOrientedCurve) (Q : CurvePieces X.orientation γ α)
      (c : Bool → EuclideanHalfSpace 1 × X.carrier → W.carrier),
      (∀ b, IsLocalDiffeomorph quarterPlane quarterPlane ∞ (c b)) ∧ (∀ b, Injective (c b)) ∧
      (∀ b, (BordismB.halfLine.prod X.orientation).Preserves W.orientation (c b)) ∧
      Disjoint (range (c false)) (range (c true)) ∧
      (∀ b t l z, c b (t, Q.circle l z) = W.circleCollar (inl (l, b)) (t, z)) ∧
      ∀ b t a s, c b (t, Q.interval a s) = W.intervalCollar (a, b) (t, s) := by
  obtain ⟨X, ⟨Q⟩⟩ := Published2.Links.OpenClosed.exists_curvePieces γ α
  choose c hcd hci hco hcc hca using fun b : Bool =>
    Checks.AbstractCobordism.exists_endCollar W Q (f := fun l => inl (l, b))
      (g := fun a => (a, b)) (fun l l' h => congrArg Prod.fst (inl_injective h))
      fun a a' h => congrArg Prod.fst h
  refine ⟨X, Q, c, hcd, hci, hco, disjoint_left.2 ?_, hcc, hca⟩
  rintro _ ⟨⟨t, y⟩, rfl⟩ ⟨⟨t', y'⟩, h⟩
  rcases Q.cover y with ⟨l, z, rfl⟩ | ⟨a, s, rfl⟩ <;>
    rcases Q.cover y' with ⟨l', z', rfl⟩ | ⟨a', s', rfl⟩ <;> simp only [hcc, hca] at h
  · exact disjoint_left.1 (W.disjoint_circle (inl_injective.ne (by simp))) ⟨_, h⟩ ⟨_, rfl⟩
  · exact disjoint_left.1 (W.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h⟩
  · exact disjoint_left.1 (W.disjoint_circle_interval _ _) ⟨_, h⟩ ⟨_, rfl⟩
  · exact disjoint_left.1 (W.disjoint_interval (by simp)) ⟨_, h⟩ ⟨_, rfl⟩

end OpenClosedTFT.MarkedSurface
