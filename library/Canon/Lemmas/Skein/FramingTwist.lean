import Canon.Lemmas.Skein.Curl.Crossing
import Canon.Lemmas.Skein.Curl.WalkIsotopy

/-!
# The framing relation in every oriented 3-manifold

In the Kauffman bracket skein module of an oriented `3`-manifold, one positive twist of the
framing of a framed link multiplies its class by `-A³`.

The twist takes place in an oriented coordinate ball, where a flat strip of a band of the link
is replaced by the twisted strip (`Skein.IsFramingTwist`).  By
`Skein.StripSurgery.mk_eq_of_isFramingTwist` and
`Skein.StripSurgery.mk_surgeryLink_twistedStrip` the relation follows from a curl in the standard
cube of `ℝ³`: the strips `Skein.Curl.curl`, `Skein.Curl.bump` and `Skein.Curl.detour` along three
walks on the square grid, which are a crossing and its two smoothings in the cube of the crossing
(`Canon.Lemmas.Skein.Curl.Crossing`), the rounded square loop `Skein.Curl.curlLoop` of the
`0`-smoothing, which is joined to a round loop (`Canon.Lemmas.Skein.Curl.Loop`), and the families
of germs of strips which join the curl to the twisted strip and the two other strips to the flat
strip (`Canon.Lemmas.Skein.Curl.WalkIsotopy`).

## Main statement

* `Skein.SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist`: the framing relation
  `[L'] = -A³ [L]` for a positive twist of the framing.
-/

open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- **The framing relation.**  In the Kauffman bracket skein module of an oriented `3`-manifold,
the class of the framed link `L'` obtained from the framed link `L` by one positive twist of the
framing is `-A³` times the class of `L`. -/
theorem SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist [T2Space M]
    (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (A : Rˣ) {L L' : FramedLink I M}
    (h : IsFramingTwist o L L') :
    SkeinModule.mk o R A L' = -((A : R) ^ 3 • SkeinModule.mk o R A L) := by
  have hdia : ∀ p ∈ StripSurgery.stripSet Curl.bump
      (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)),
      1 / 2 ≤ |p 0 + 1 / 4| + |p 1 + 1 / 4| :=
    fun _ hp => Curl.le_of_mem_stripSet_bump _ hp
  have hZ := Curl.isStripOn_bump (Fin.elim0 : Fin 0 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
  exact StripSurgery.mk_eq_of_isFramingTwist R A Fin.elim0 (fun hw =>
    StripSurgery.mk_surgeryLink_twistedStrip hw R A Fin.elim0
      (Curl.isStripOn_curl _) hZ (Curl.isStripOn_detour _)
      (Curl.isStripOn_curlLoop hZ hdia ⟨le_rfl, zero_le_one⟩)
      (Curl.isStripOn_curlLoop hZ hdia ⟨zero_le_one, le_rfl⟩)
      (Curl.stripIsotopic_curl _) (Curl.stripIsotopic_bump _) (Curl.stripIsotopic_detour _)
      (Curl.stripIsotopic_curlLoop hZ hdia)
      Curl.isOrientedBall_crossChart Curl.crossChart_image_subset
      Curl.isOrientedBall_curlLoopChart Curl.curlLoopChart_image_subset
      ⟨-(4 / 5), 1 / 80, 1, by norm_num, by norm_num, Curl.curl_over⟩
      ⟨0, 1 / 80, -1, by norm_num, by norm_num, Curl.curl_under⟩
      (Curl.curl_inter _) Curl.bump_inter (Curl.detour_inter _)
      (Curl.curl_diff_eq_bump_diff _) (Curl.curl_diff_eq_detour_diff _)
      (Curl.disjoint_curlLoopChart hdia) (Curl.stripSet_curlLoop_one _ _)) h

end Skein
