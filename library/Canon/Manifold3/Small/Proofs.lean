/-
Skein modules of small 3-manifolds at `A = -1` are finite-dimensional.
-/
import Canon.Bridge.Proofs.Skein.InwardSurjection
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Manifold3.Small.Proofs.Surface
import Canon.Manifold3.Small.Proofs.Transfer
import Canon.Manifold3.Small.Statements
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SmallManifold

/-!
# Proof: skein modules of small 3-manifolds at `A = -1`
-/

open scoped Manifold ContDiff

namespace Manifold3

/-- **Bullock, Theorem 11.**  A small compact oriented 3-manifold has a skein module at `A = -1`
of finite dimension.

Route: the splitting of Culler and Shalen along a curve of characters is
`subvarietyDim_lt_one_of_isSmall`, and Bullock's Theorem 10, from finitely many characters to a
finite-dimensional module, is `Canon.SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt`.
Departures: the argument with a power of the radical is replaced in that lemma by the isomorphism
with the ring of invariants; the reduced surface is also freed of discs in the boundary that meet
it in their rims, so that no irreducibility is needed; the module is reached from that of links
which may touch the boundary (`Skein.OtherBridge.exists_surjective_of_inward`). -/
theorem finite_skeinModule_of_isSmall_proved {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] (o : Manifold.Orientation (𝓡∂ 3) M)
    (hM : IsSmall M) :
    Module.Finite ℂ (Skein.SkeinModule o ℂ (-1)) := by
  obtain ⟨N, _, _, _, _, _, o', Φ, hΦ⟩ := exists_carrier_halfSpace o
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hN : IsSmall N := hM.of_homeomorph Φ.toHomeomorph
  have hor : Canon.IsOrientableManifold 3 N :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o'⟩
  have := Canon.SkeinModule.finite_neg_one_of_forall_subvarietyDim_lt (by simp) o'.toOther
    fun x₀ P hP => subvarietyDim_lt_one_of_isSmall hor hN x₀ P hP
  obtain ⟨F, hF⟩ := Skein.OtherBridge.exists_surjective_of_inward o' ℂ (-1)
  have := Module.Finite.of_surjective F hF
  exact Module.Finite.equiv (Skein.SkeinModule.mapEquiv (R := ℂ) (A := -1) Φ hΦ).symm

end Manifold3
