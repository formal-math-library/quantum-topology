/-
An orientation of the interior on chains is an orientation of the manifold.
-/
import Canon.Lemmas.Duality.OrientationGenerator
import Canon.Lemmas.TopManifold.OrientationCriterion
import Canon.Lemmas.TopManifold.OrientationTransport

/-!
# Orientations on chains and orientations

The classes of the chains which represent an orientation of the interior on chains are locally
consistent generators of the local homology, so they orient the manifold.

## Main results

* `FarTopology.CG.nonempty_orientation_of_isOrientation`: the orientation.
-/

open Set Topology Filter AlgebraicTopology TopManifold

noncomputable section

namespace FarTopology.CG

/-- **An orientation of the interior on chains orients the manifold.** -/
theorem nonempty_orientation_of_isOrientation {X : Type} [TopologicalSpace X] {d : ℕ}
    (hX : IsTopologicalManifold (d + 1) X)
    {O : singularChain ↥(manifoldInterior (d + 1) X) (d + 1) →
      ↥(manifoldInterior (d + 1) X) → Prop}
    (hO : IsOrientation O) : Nonempty (Orientation (d + 1) X) := by
  have := hX.2.1
  choose N hN z hz hzN using hO.exists_nhds
  have hb : ∀ x, ∀ y ∈ N x, singularChainBoundary _ (d + 1) (z x) ∈
      singularChainsIn _ ({y}ᶜ : Set ↥(manifoldInterior (d + 1) X)) d := fun x y hy =>
    singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ (hz x)
  let μ : ∀ x : ↥(manifoldInterior (d + 1) X),
      homologyAlong ℤ ({x} : Set ↥(manifoldInterior (d + 1) X)) (d + 1) :=
    fun x => relChainClass ({x}ᶜ : Set ↥(manifoldInterior (d + 1) X)) (d + 1) (z x)
  have hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤ := fun x => by
    have hxN := mem_of_mem_nhds (hN x)
    rw [eq_top_iff]
    rintro κ -
    obtain ⟨c, hc, rfl⟩ := exists_relChainClass_eq
      ({x}ᶜ : Set ↥(manifoldInterior (d + 1) X)) d κ
    obtain ⟨k, hk⟩ :=
      hO.exists_homologousRel_zsmul (Nat.succ_ne_zero d) (hzN x x hxN) c hc
    rw [relChainClass_eq_of_homologousRel (n := d + 1) hc hk,
      relChainClass_zsmul (n := d + 1) (hb x x hxN)]
    exact zsmul_mem (Submodule.mem_span_singleton_self _) k
  have hμ : IsLocallyConsistent ℤ (d + 1) μ := fun x => by
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hN x)
    have hzV : singularChainBoundary _ (d + 1) (z x) ∈
        singularChainsIn _ (Vᶜ : Set ↥(manifoldInterior (d + 1) X)) d :=
      singularChainsIn_mono (compl_subset_compl.2 hV) _ (hz x)
    refine ⟨V, hVo, hxV, relChainClass (Vᶜ : Set ↥(manifoldInterior (d + 1) X)) (d + 1) (z x),
      fun y hy => ?_⟩
    rw [restrict_relChainClass (n := d + 1) (singleton_subset_iff.2 hy) hzV]
    exact relChainClass_eq_of_homologousRel (n := d + 1) (hb x y (hV y hy))
      (hO.homologousRel (hzN x y (hV y hy)) (hzN y y (mem_of_mem_nhds (hN y))))
  refine ⟨⟨fun x => ⟨μ x, hgen x⟩, fun x => ?_⟩⟩
  obtain ⟨Φ₀, hΦ₀⟩ := hX.exists_chart_manifoldInterior x
  obtain ⟨Φ, hx, het⟩ := exists_chart_target_eq_univ Φ₀ hΦ₀
  obtain ⟨r, hr, μB, hB, hμB⟩ :=
    homologyAlong.exists_ball_of_isLocallyConsistent ℤ hμ hgen Φ hx
  exact ⟨Φ, hx, het, r, hr, μB, hB, hμB⟩

end FarTopology.CG

end
