/-
Isotopies of the sphere that keep at most one marked point with a direction.
-/
import Canon.Lemmas.Bordism.SphereDiffeomorphisms
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Surface.MarkedIsotopy.Proofs.Directions

/-!
# The sphere with at most one marked point

An orientation-preserving diffeomorphism of the sphere that keeps one marked point with a direction
there is isotopic to the identity through such diffeomorphisms.

## Main results

* `Surface.exists_isotopy_sphere_keeping_directions`.
-/

open BordismB Filter Function Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface

/-- A diffeomorphism of the sphere that is the identity near a point is isotopic to the identity by
an isotopy that rests near this point. -/
theorem isIsotopicToIdIn_of_eventually_eq {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hφ : ∀ᶠ y in 𝓝 x, φ y = y) :
    Port.IsIsotopicToIdIn (𝓡 2) {x}ᶜ φ := by
  -- the chart around the opposite point covers the plane and misses only `x`
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have ht : (extChartAt (𝓡 2) (-x)).target = univ := by
    rw [extChartAt_target, show (chartAt _ (-x)).target = univ from stereographic'_target _]
    simp
  let e := (extChartAt (𝓡 2) (-x)).symm
  have hs (y) : y ∈ e.source := ht.ge (mem_univ y)
  have he : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ e := fun y =>
    Manifold.isLocalDiffeomorphAt_extChartAt_symm (-x) (by rw [ht, interior_univ]; trivial)
  have hinj : Injective e := fun y z => e.injOn (hs y) (hs z)
  have hr : range e = {x}ᶜ := by
    have := (extChartAt (𝓡 2) (-x)).symm_image_target_eq_source
    rw [ht, image_univ, extChartAt_source] at this
    exact this.trans ((stereographic'_source _).trans (by rw [neg_neg]))
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 hφ
  have hC : IsCompact (e ⁻¹' Wᶜ) := by
    refine (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap he.contMDiff.continuous hinj
      he.isOpenMap).isInducing.isCompact_preimage' hWo.isClosed_compl.isCompact ?_
    rw [hr]
    exact fun y hy h => hy (mem_singleton_iff.1 h ▸ hxW)
  rw [← hr]
  refine Port.isIsotopicToIdIn_of_supported_plane he hinj hC φ fun y hy =>
    hW y (not_not.1 fun hn => hy ?_)
  obtain ⟨q, rfl⟩ : y ∈ range e := by
    rw [hr]
    exact fun h => hn (mem_singleton_iff.1 h ▸ hxW)
  exact ⟨q, hn, rfl⟩

/-- **The sphere with at most one marked point.**  Its orientation-preserving diffeomorphisms that
keep the marked point with a direction are isotopic to the identity through such diffeomorphisms. -/
theorem exists_isotopy_sphere_keeping_directions {P : Set (ClosedOrientedManifold.sphere 2).carrier}
    (hP : P.Subsingleton) {v : (ClosedOrientedManifold.sphere 2).carrier → EuclideanSpace ℝ (Fin 2)}
    (hv : ∀ p ∈ P, v p ≠ 0) {φ : (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (ClosedOrientedManifold.sphere 2).carrier}
    (ho : (ClosedOrientedManifold.sphere 2).orientation.Preserves
      (ClosedOrientedManifold.sphere 2).orientation φ) (hφ : KeepsDirections P v φ) :
    ∃ Ψ : ℝ → (ClosedOrientedManifold.sphere 2).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ClosedOrientedManifold.sphere 2).carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun z : ℝ × (ClosedOrientedManifold.sphere 2).carrier => Ψ z.1 z.2) ∧
      Ψ 0 = Diffeomorph.refl (𝓡 2) (ClosedOrientedManifold.sphere 2).carrier ∞ ∧ Ψ 1 = φ ∧
        ∀ t, KeepsDirections P v (Ψ t) := by
  rcases hP.eq_empty_or_singleton with rfl | ⟨p, rfl⟩
  · obtain ⟨ψ, hψ, h0, h1⟩ := ClosedOrientedManifold.exists_isotopy_sphere ho
    exact ⟨ψ, hψ, h0, h1, fun t p hp => hp.elim⟩
  · obtain ⟨ψ, hψ, h0, hk, h1⟩ := exists_isotopy_eq_near_points _ (finite_singleton p) hv ho hφ
    obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, hK, hKp, hΦK⟩ := isIsotopicToIdIn_of_eventually_eq
      (φ := φ.trans (ψ 1).symm) ((h1 p rfl).mono fun x hx =>
        (congrArg (ψ 1).symm hx.symm).trans ((ψ 1).symm_apply_apply x))
    refine ⟨fun t => (Φ t).trans (ψ t), hψ.comp (contMDiff_fst.prodMk hΦ),
      Diffeomorph.ext fun x => ?_, Diffeomorph.ext fun x => ?_, fun t => KeepsDirections.trans
        (keepsDirections_of_eventuallyEq_id fun q hq => ?_) (hk t)⟩
    · show ψ 0 (Φ 0 x) = x
      rw [hΦ0, h0]
      rfl
    · exact (congrArg (ψ 1) (congrFun hΦ1 x)).trans ((ψ 1).apply_symm_apply (φ x))
    · obtain rfl := mem_singleton_iff.1 hq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hKp h rfl] with x hx
      exact hΦK t x hx

end Surface

end
