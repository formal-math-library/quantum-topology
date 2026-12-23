/-
For integral homology spheres the corrected count is Walker's invariant.
-/
import Canon.Casson.Walker
import Canon.Lemmas.Links2.Proofs.Casson.Invariant
import Canon.Lemmas.Walker.Assembly.HasWords
import Canon.Lemmas.Walker.Assembly.SurfaceGenerates
import Canon.Lemmas.Walker.BaseCase.Proofs.Casson
import Canon.Lemmas.Walker.Proofs.Assembly.WordModel
import Canon.Lemmas.Walker.Turning.Handlebody

/-!
# The corrected count of an integral homology sphere

The only abelian representation of an integral homology sphere is the trivial one, and its
correction term vanishes.  So the corrected count is minus the intersection number of the
irreducible representations, which is twice the Casson invariant, as is Walker's invariant.

## Main result

* `ComparisonTheorems.Walker.WordPair.IsValue.eq_of_isIntegralHomologySphere`
-/

open SU2Rep Function
open Casson.IsCassonOrientation (IsMarking puncturedSurface evenTerms oddTerms)
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- **The base case.**  For a splitting of an integral homology sphere every corrected intersection
number of the words of a marking is Walker's invariant. -/
theorem WordPair.IsValue.eq_of_isIntegralHomologySphere
    {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ℚ}
    (h : Casson.IsWalkerInvariant lam)
    (M : BordismB.ClosedOrientedManifold 3) {W₁ W₂ : Set M.carrier}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    (hM' : Manifold3.IsIntegralHomologySphere (𝓡 3) M.carrier)
    (hs : Manifold3.IsHeegaardSplitting g W₁ W₂) {W : WordPair g}
    (hW : HasWords M.orientation W₁ W₂ W.u W.v) {w : ℝ} (hw : W.IsValue w) : w = lam M hM := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, hm, hu, hv⟩ := hW
  have hp := Bridge.isStandardGenerators_of_isMarking hs hm
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  obtain ⟨Φ, hΦ, hw⟩ := (WordPair.isValue_iff hp (j₁ := inclusionHom Set.inter_subset_left hx₀)
    (j₂ := inclusionHom Set.inter_subset_right hx₀)
    (fun k => (congrArg x₁.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hu k))
    fun k => (congrArg x₂.repr (inclusionHom_inclusionHom _ _ hψ _)).trans (hv k)).1 hw
  obtain ⟨f, hf, -⟩ := Canon.existsUnique_isCassonInvariant
  have hlam := Published2.Links.CassonInvariant.isCassonInvariant_iff.1 hf
  obtain ⟨r, hr, rfl⟩ := exists_eq_two_mul_add hM' hs hm hlam hΦ hw
  have h0 : r = 0 := hr.eq_zero_of_sq_eq_one hΦ (surjective_inclusionHom_of_isMarking hs hm)
    (by rw [map_commutatorProd]; exact hp.commutatorProd_eq_one)
    (surjective_map_inter_left hs ⟨x₀, hx₀⟩) (surjective_map_inter_right hs ⟨x₀, hx₀⟩) x₁ x₂
    (one_pow 2)
  rw [h.2.2.2 _ hlam M hM hM', h0]
  push_cast
  ring

end ComparisonTheorems.Walker
