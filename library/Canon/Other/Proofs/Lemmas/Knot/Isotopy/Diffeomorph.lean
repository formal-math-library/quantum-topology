import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Compact
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Ambient isotopies of space as diffeomorphisms of the sphere

Near a compact set the last map of an ambient isotopy of space is an orientation-preserving
diffeomorphism of the three-sphere.

## Main results

* `Canon.AmbientIsotopy.isOrientationPreserving_of_toSphereThree`
* `Canon.AmbientIsotopy.exists_preserving_sphereDiffeomorph`
-/

noncomputable section

open Set Filter Module
open scoped Manifold ContDiff Topology

namespace Canon

/-- A diffeomorphism of the sphere that extends the last map of an ambient isotopy of space
preserves the orientation. -/
theorem AmbientIsotopy.isOrientationPreserving_of_toSphereThree (φ : AmbientIsotopy)
    (g : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (hg : ∀ x, g (toSphereThree x) = toSphereThree (φ.toFun 1 x)) :
    IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g := by
  refine isOrientationPreserving_of_dense (s := range toSphereThree) ?_
    (g.contMDiff.of_le (by simp))
    (fun y => bijective_differential (g.isLocalDiffeomorph y) (by simp)) ?_
  · refine Dense.mono (s₁ := ({SphereThree.northPole}ᶜ : Set SphereThree))
      (fun q hq => ⟨_, toSphereThree_ofSphereThree hq⟩)
      (dense_compl_singleton_iff_not_open.2 fun ho => ?_)
    have : ConnectedSpace SphereThree := Subtype.connectedSpace
      (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
    have h := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty _)
    exact toSphereThree_ne_northPole 0 ((Set.ext_iff.1 h (toSphereThree 0)).2 (mem_univ _))
  rintro _ ⟨x, rfl⟩
  refine (preservesOrientationAt_toSphereThree x).of_comp_right ?_
    (g.mdifferentiable (by simp) _) (contMDiff_toSphereThree.mdifferentiableAt (by simp))
  refine ((preservesOrientationAt_toSphereThree _).comp (φ.preservesOrientationAt_toFun 1 x)
    (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    (((φ.smooth_at 1).contMDiff x).mdifferentiableAt (by simp))).congr ?_
  exact Eventually.of_forall fun y => hg y

/-- Near a compact set the end of an ambient isotopy of space is an orientation-preserving
diffeomorphism of the sphere. -/
theorem AmbientIsotopy.exists_preserving_sphereDiffeomorph (ψ : AmbientIsotopy)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) :
    ∃ g : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) g ∧
        ∀ x ∈ C, g (toSphereThree x) = toSphereThree (ψ.toFun 1 x) := by
  obtain ⟨φ, hφc, hφ⟩ := ψ.exists_compactEnd_eqOn hC
  obtain ⟨g, hg, -⟩ := AmbientIsotopy.exists_sphereDiffeomorph hφc
  exact ⟨g, φ.isOrientationPreserving_of_toSphereThree g hg,
    fun x hx => by rw [hg, hφ.self_of_nhdsSet hx]⟩

end Canon

end
