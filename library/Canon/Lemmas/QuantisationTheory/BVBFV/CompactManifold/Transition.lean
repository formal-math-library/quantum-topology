/-
The compactified configuration space does not depend on the embedding.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CompactManifold.Space
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# The compactified configuration space and the embedding

The compactified configuration space of a closed manifold is defined by an embedding of the manifold
in a Euclidean space.  Such an embedding exists, and two of them give the same space: there is
exactly one diffeomorphism that keeps the points of the configurations.

## Main results

* `QuantisationTheory.BVBFV.nonempty_euclideanEmbedding`: the manifold has an embedding.
* `QuantisationTheory.BVBFV.CompactifiedConfigurations.existsUnique_diffeomorph`: the choice of the
  embedding does not matter.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV Jacobi.Compactification

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] [CompactSpace N] [T2Space N] {e e' : EuclideanEmbedding n N}

variable (n N) in
/-- A closed manifold has an embedding in a Euclidean space. -/
theorem nonempty_euclideanEmbedding : Nonempty (EuclideanEmbedding n N) := by
  obtain ⟨D, ε, h₁, h₂, h₃⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  exact ⟨⟨D, ε, h₁, h₂.isEmbedding, h₃⟩⟩

namespace CompactifiedConfigurations

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- The configurations of distinct points are dense. -/
theorem dense_setOf_injective_points :
    Dense {z : CompactifiedConfigurations e m | Injective (points z)} := fun z => by
  have hval : Topology.IsInducing fun z : CompactifiedConfigurations e m => z.1 :=
    Topology.IsInducing.subtypeVal
  rw [hval.closure_eq_preimage_closure_image]
  refine closure_mono ?_ z.2
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, rfl, -⟩ := existsUnique_points_eq (e := e) hy
  exact ⟨z, hy, (blowupMap_points hy).symm⟩

omit [IsManifold (𝓡 n) ∞ N] [T2Space N] in
/-- Continuous maps that keep distinct points are equal. -/
theorem eq_of_points_eq {f g : CompactifiedConfigurations e m → CompactifiedConfigurations e' m}
    (hf : Continuous f) (hg : Continuous g)
    (hfp : ∀ z, Injective (points z) → points (f z) = points z)
    (hgp : ∀ z, Injective (points z) → points (g z) = points z) : f = g :=
  hf.ext_on dense_setOf_injective_points hg fun z hz =>
    (existsUnique_points_eq hz).unique (hfp z hz) (hgp z hz)

/-- A map to the compactified configuration space is smooth if it is so as a map to the space of
blown-up configurations. -/
theorem contMDiff_of_val {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → CompactifiedConfigurations e m}
    (hf : ContMDiff J 𝓘(ℝ, BlowupSpace e.dim m) ∞ fun x => (f x).1) :
    ContMDiff J (modelWithCornersEuclideanQuadrant (m * n)) ∞ f := fun x => by
  have hval : Topology.IsInducing fun z : CompactifiedConfigurations e m => z.1 :=
    Topology.IsInducing.subtypeVal
  have hfc : Continuous f := hval.continuous_iff.2 hf.continuous
  let S := slice (f x)
  have hO : (f x).1 ∈ S.O := S.mem_O
  refine contMDiffAt_iff_target.2 ⟨hfc.continuousAt, ?_⟩
  refine ((S.contDiffOn_g.contDiffAt (S.isOpen_O.mem_nhds hO)).contMDiffAt.comp x
    (hf x)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds (S.isOpen_O.mem_nhds hO)] with x' hx'
  exact extChartAt_corner_apply (fun z : compactified e.toFun m => slice z) (f x) hx'

/-- **The change of the embedding** is smooth and keeps distinct points. -/
theorem exists_transition (e e' : EuclideanEmbedding n N) (m : ℕ) :
    ∃ Φ : CompactifiedConfigurations e m → CompactifiedConfigurations e' m,
      ContMDiff (modelWithCornersEuclideanQuadrant (m * n))
        (modelWithCornersEuclideanQuadrant (m * n)) ∞ Φ ∧
          ∀ z, Injective (points z) → points (Φ z) = points z := by
  choose O B hO hz hB hBe using fun z : CompactifiedConfigurations e m =>
    exists_blowupTransition e'.contMDiff e'.isEmbedding.injective e'.injective_mfderiv e.contMDiff
      e.isEmbedding.injective e.injective_mfderiv z.2
  have hmem (z : CompactifiedConfigurations e m) : B z z.1 ∈ compactified e'.toFun m := by
    refine closure_mono ?_ (((hB z).continuousOn.continuousAt
      ((hO z).mem_nhds (hz z))).continuousWithinAt.mem_closure_image
        ((hO z).inter_closure ⟨hz z, z.2⟩))
    rintro _ ⟨_, ⟨hyO, y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, (hBe z y hy hyO).symm⟩
  refine ⟨fun z => ⟨B z z.1, hmem z⟩, contMDiff_of_val fun z => ?_, fun z hi => ?_⟩
  · refine (((hB z).contDiffAt ((hO z).mem_nhds (hz z))).contMDiffAt.comp z
      (contMDiff_val z)).congr_of_eventuallyEq ?_
    filter_upwards [contMDiff_val.continuous.continuousAt.preimage_mem_nhds
      ((hO z).mem_nhds (hz z))] with z' hz'
    exact eq_of_mem_closure_image z'.2 ((hO z').inter (hO z)) ⟨hz z', hz'⟩
      ((hB z').continuousOn.mono inter_subset_left) ((hB z).continuousOn.mono inter_subset_right)
      fun y hy hyO => (hBe z' y hy hyO.1).trans (hBe z y hy hyO.2).symm
  · refine points_eq_of_val ?_
    have h := hBe z (points z) hi (by rw [blowupMap_points hi]; exact hz z)
    rw [blowupMap_points hi] at h
    exact h.symm

/-- **The compactified configuration space does not depend on the embedding**: two embeddings give
diffeomorphic spaces, by exactly one diffeomorphism that keeps the points. -/
theorem existsUnique_diffeomorph (e e' : EuclideanEmbedding n N) (m : ℕ) :
    ∃! Φ : CompactifiedConfigurations e m ≃ₘ^∞⟮modelWithCornersEuclideanQuadrant (m * n),
        modelWithCornersEuclideanQuadrant (m * n)⟯ CompactifiedConfigurations e' m,
      ∀ z, points (Φ z) = points z := by
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_transition e e' m
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_transition e' e m
  have hcont {e : EuclideanEmbedding n N} :
      Continuous fun z : CompactifiedConfigurations e m => points z :=
    continuous_pi fun i => (contMDiff_points i).continuous
  refine ⟨⟨⟨Φ, Ψ, congrFun (eq_of_points_eq (hΨ.continuous.comp hΦ.continuous) continuous_id
    (fun z hz => (hΨp _ ((hΦp z hz).symm ▸ hz)).trans (hΦp z hz)) fun _ _ => rfl),
    congrFun (eq_of_points_eq (hΦ.continuous.comp hΨ.continuous) continuous_id
      (fun z hz => (hΦp _ ((hΨp z hz).symm ▸ hz)).trans (hΨp z hz)) fun _ _ => rfl)⟩, hΦ, hΨ⟩,
    congrFun ((hcont.comp hΦ.continuous).ext_on dense_setOf_injective_points hcont hΦp),
    fun Φ' h => Diffeomorph.ext fun z => congrFun (eq_of_points_eq Φ'.continuous hΦ.continuous
      (fun z _ => h z) hΦp) z⟩

end CompactifiedConfigurations

end QuantisationTheory.BVBFV

end
