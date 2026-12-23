/-
Centres of degrees are found backwards along fillings.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricFillPath
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.SlopeFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.FillCentre

/-!
# Decorations by centres of degrees along fillings

A filling along a slope takes some centre, with the class of the core, to a centre, so where
centres differ by even classes it takes every centre to one.  Then centres of the two sides of
such a filling always compare, and as connected pieces have centres, every centre of a filled
manifold is reached from a centre of the piece that is filled.

## Main results

* `SeibergWitten.TorsionSide.TorusFilling.IsStandard.isSlopeStandard`
* `SeibergWitten.TorsionSide.Comparison.exists_isFillComparison`
* `SeibergWitten.TorsionSide.Comparison.ofDegree_restricts`
-/

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A standard filling is along the slope of the meridian. -/
theorem TorusFilling.IsStandard.isSlopeStandard {E M : TorusManifold} {f : TorusFilling E M}
    (hf : f.IsStandard) : f.IsSlopeStandard := by
  refine ⟨1, 0, 0, 1, by ring, fun x => ?_⟩
  have hx : slopeDiffeomorph 1 0 0 1 (by ring) x.1 = x.1 := by
    rw [← Prod.mk.eta (p := x.1), ← Circle.exp_arg x.1.1, ← Circle.exp_arg x.1.2,
      slopeDiffeomorph_exp]
    simp
  rw [hx]
  exact hf x

namespace Comparison

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}

/-- Centres of the two sides of a filling along a slope compare, by a shift and a sign. -/
theorem exists_isFillComparison
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ)
    {E M : TorusManifold} (f : TorusFilling E M) (hf : f.IsSlopeStandard)
    (b : (ofDegree fillSign glueSign).Base E) (b' : (ofDegree fillSign glueSign).Base M) :
    ∃ (s : M.H) (σ : ℤˣ), (ofDegree fillSign glueSign).IsFillComparison b b' f s σ := by
  have := b.2.1
  obtain ⟨s, hs⟩ := heven M _ b'.1 b'.2.1 (f.isCentre_inclH_add_core hf b.2.2
    fun m' hm' => heven E m' b.1 b.2.1 hm' b.2.2) b'.2.2
  obtain ⟨σ, hσ⟩ := hsign f hf
  exact ⟨s, σ, by rw [hs]; abel, hσ⟩

/-- With centres that differ by even classes and signs for all fillings, decorations are found
backwards along fillings. -/
theorem ofDegree_restricts
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hsign : ∀ {E M : TorusManifold} (f : TorusFilling E M), f.IsSlopeStandard →
      ∃ σ : ℤˣ, fillSign f σ) :
    (ofDegree fillSign glueSign).Restricts := by
  intro E E' hE f hf b
  obtain ⟨m, hm⟩ := E.exists_isCentre
  exact ⟨⟨m, inferInstance, hm⟩,
    exists_isFillComparison heven hsign f hf.isSlopeStandard ⟨m, inferInstance, hm⟩ b⟩

end Comparison

end SeibergWitten.TorsionSide

end
