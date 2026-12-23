/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.HeightTangle
import Canon.Lemmas.Skein.Wall.Moves

/-!
# Changes of heights which fix the wall are wall isotopies

A change of heights over the surface (`Skein.KRel.IsFibreHeightChange`) moves every point of the
thickened surface along its fibre.  When it fixes the fibres over a wall pointwise, a stated
tangle transverse to the wall and its image under the change of heights are joined by a wall
isotopy: along the straight line from the heights to the new heights the tangle stays transverse
to the wall, and its points over the wall do not move.

## Main results

* `Skein.StatedTangle.IsWallTransverse.exists_isWallIsotopic_heightMap`: the image of a transverse
  stated tangle under a change of heights fixing the heights over the wall is a stated tangle,
  wall isotopic to the given one.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A change of heights which fixes the heights over the wall is a wall isotopy.**  Let the
stated tangle `T` be transverse to the wall over `c`, and let `φ` be a change of heights over
the surface which does not change the heights over the points of `c`.  Then the image of `T`
under `(x, z) ↦ (x, φ x z)`, with the same states, is a stated tangle, joined to `T` by a wall
isotopy: the straight line from the heights to the new heights. -/
theorem StatedTangle.IsWallTransverse.exists_isWallIsotopic_heightMap {c : Set S}
    {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse c) {φ : S → ℝ → ℝ}
    (hφ : KRel.IsFibreHeightChange I φ) (hc : ∀ x ∈ c, ∀ z, φ x z = z) :
    ∃ T₁ : StatedSurfaceTangle I S, StatedTangle.IsWallIsotopic c T T₁ ∧
      T₁.1.1 = KRel.heightMap φ '' T.1.1 ∧ T₁.1.2 = T.1.2 := by
  obtain ⟨n, m, cl, a, σ, hp, hTe, h₁, h₂, h₃⟩ := hT
  have hT1 : T.1.1 = bandSystemSet cl a := congrArg Prod.fst hTe
  have hT2 : T.1.2 = bandEnds a σ := congrArg Prod.snd hTe
  -- the straight line from the heights to the new heights
  set Φ : ℝ → S × ℝ → S × ℝ := fun u => KRel.heightMap fun x z => (1 - u) * z + u * φ x z
    with hΦ
  have hdiff := hφ.isInteriorDiffeotopy
  have hu : ∀ u ∈ Icc (0 : ℝ) 1,
      KRel.IsFibreHeightChange I fun (x : S) (z : ℝ) => (1 - u) * z + u * φ x z := fun u hu =>
    KRel.isFibreHeightChange_id.convexCombination hφ hu.1 hu.2
  have hΦ1 : Φ 1 = KRel.heightMap φ := by
    funext p
    simp [hΦ, KRel.heightMap]
  have hΦc : ∀ u, ∀ p : S × ℝ, p.1 ∈ c → Φ u p = p := by
    intro u p hpc
    refine Prod.ext rfl ?_
    change (1 - u) * p.2 + u * φ p.1 p.2 = p.2
    rw [hc p.1 hpc]
    ring
  have hpu : ∀ u ∈ Icc (0 : ℝ) 1, IsTangleParam I (I.boundary S) (fun i q => Φ u (cl i q))
      (fun j q => Φ u (a j q)) := fun u hu' => hp.heightMap (hu u hu')
  refine ⟨StatedTangle.ofParam (hpu 1 (right_mem_Icc.2 zero_le_one)) σ, ⟨n, m,
    fun u i q => Φ u (cl i q), fun u j q => Φ u (a j q), σ, ⟨fun i => ?_, fun j => ?_⟩,
    fun u hu' => ⟨hpu u hu', fun i p hp2 hpc => (h₁ i p hp2 hpc).heightMap (hu u hu'),
      fun j p hpr hpc => (h₂ j p hpr hpc).heightMap (hu u hu'), ?_⟩, ?_, rfl⟩, ?_, ?_⟩
  · exact hdiff.contMDiff.comp
      (contDiff_fst.contMDiff.prodMk ((hp.1.1.1 i).comp contDiff_snd.contMDiff))
  · exact hdiff.contMDiff.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hp.1.2.1 j).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · have hset : bandSystemSet (fun i q => Φ u (cl i q)) (fun j q => Φ u (a j q)) =
        Φ u '' bandSystemSet cl a := KRel.bandSystemSet_heightMap cl a _
    rw [hset]
    rintro _ ⟨p, hp', rfl⟩ _ ⟨q, hq', rfl⟩ hpc hqc hcomp hheq
    have hpc' : p.1 ∈ c := hpc
    have hqc' : q.1 ∈ c := hqc
    rw [hΦc u p hpc', hΦc u q hqc'] at hcomp hheq ⊢
    exact h₃ p (hT1 ▸ hp') q (hT1 ▸ hq') hpc' hqc' hcomp hheq
  · rw [hTe]
    have h0 : Φ 0 = id := by
      funext p
      simp [hΦ, KRel.heightMap]
    simp only [h0, id]
  · rw [StatedTangle.ofParam_val, hT1]
    change bandSystemSet (fun i q => Φ 1 (cl i q)) (fun j q => Φ 1 (a j q)) = _
    rw [hΦ1, KRel.bandSystemSet_heightMap]
  · rw [StatedTangle.ofParam_val, hT2]
    exact hp.bandEnds_heightMap (hu 1 (right_mem_Icc.2 zero_le_one)) σ

end Skein
