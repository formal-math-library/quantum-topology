import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture

/-!
# A closed surface without a point has free fundamental groups

A closed connected surface without one of its points is pushed into a compact set away from the
point, so its fundamental groups are free.

## Main results

* `Canon.isFreeGroup_compl_point`, `Canon.isFreeGroup_diff_point`
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Canon

/-- A closed connected surface without a point has free fundamental groups. -/
theorem isFreeGroup_compl_point {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    (hX : IsTopologicalManifoldWithBoundary 2 X) (hb : manifoldBoundary 2 X = ∅) (p : X)
    (x : ({p}ᶜ : Set X)) : IsFreeGroup (FundamentalGroup ({p}ᶜ : Set X) x) := by
  have := hX.t2Space
  have := hX.locallyPathConnectedSpace
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hint := manifoldBoundary_eq_empty_iff.1 hb
  obtain ⟨cs, hM⟩ := exists_chartedSpace_isManifold_of_surface hint
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have hc := (isPathConnected_compl_point_and_surjective (hint.ge (mem_univ p))).1
  have : ConnectedSpace ({p}ᶜ : Set X) := isConnected_iff_connectedSpace.1 hc.isConnected
  have : NoncompactSpace ({p}ᶜ : Set X) := by
    refine not_compactSpace_iff.1 fun h => ?_
    have hclopen : IsClopen ({p} : Set X) :=
      ⟨isClosed_singleton, by simpa using (isCompact_iff_compactSpace.2 h).isClosed.isOpen_compl⟩
    exact x.2 ((hclopen.eq_univ (singleton_nonempty p)).ge (mem_univ (x : X)))
  let U : TopologicalSpace.Opens X := ⟨{p}ᶜ, isOpen_compl_singleton⟩
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ({p}ᶜ : Set X) :=
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) U)
  have : IsManifold (𝓡 2) ∞ ({p}ᶜ : Set X) := (inferInstance : IsManifold (𝓡 2) ∞ U)
  obtain ⟨r, C, hC, hrC, hr⟩ :=
    exists_homotopic_isCompact_of_finite (EuclideanSpace ℝ (Fin 2)) (S := X) (finite_singleton p)
  exact isFreeGroup_of_homotopic_isCompact hC hrC hr x

/-- A closed connected surface in a space without a point has free fundamental groups. -/
theorem isFreeGroup_diff_point {M : Type*} [TopologicalSpace M] {E : Set M} (hE : IsCompact E)
    (hc : IsConnected E) (hX : IsTopologicalManifoldWithBoundary 2 E)
    (hb : manifoldBoundary 2 E = ∅) {p : M} (hp : p ∈ E) (x : (E \ {p} : Set M)) :
    IsFreeGroup (FundamentalGroup (E \ {p} : Set M) x) := by
  have := isCompact_iff_compactSpace.1 hE
  have := isConnected_iff_connectedSpace.1 hc
  let q : E := ⟨p, hp⟩
  have himg : Subtype.val '' ({q}ᶜ : Set E) = E \ {p} := by
    rw [image_compl_eq_range_sdiff_image Subtype.val_injective, image_singleton,
      Subtype.range_coe]
  let e : (E \ {p} : Set M) ≃ₜ ({q}ᶜ : Set E) :=
    ((IsEmbedding.subtypeVal.homeomorphImage ({q}ᶜ : Set E)).trans
      (Homeomorph.setCongr himg)).symm
  obtain ⟨c⟩ := e.toHomotopyEquiv.nonempty_fundamentalGroup_mulEquiv x
  have := isFreeGroup_compl_point hX hb q (e.toHomotopyEquiv.toFun x)
  exact IsFreeGroup.ofMulEquiv c.symm

end Canon

end
