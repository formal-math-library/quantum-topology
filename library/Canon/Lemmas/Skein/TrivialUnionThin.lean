/-
A trivial component next to thin bands: the standard flat annulus of a coordinate ball which
misses the cores of a family of bands.
-/
import Canon.Lemmas.Skein.TrivialKnot
import Canon.Lemmas.Skein.Stack
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.SqrtSign

/-!
# A trivial component next to thin bands

A coordinate ball which misses the cores of a family of bands misses the bands themselves once
they are made thin enough, so the image of the standard flat annulus can be added to the thin
bands as one more band: the new framed link is the union of the old one and a trivial framed
knot.

## Main results

* `Skein.exists_pos_forall_notMem_of_core`: a closed set which misses the core of a band misses
  the band near its core.
* `Skein.exists_isTrivialUnion_thinBand`: a trivial component next to thin bands.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [IsManifold I ∞ M] [ChartedSpace H M] in
/-- A closed set which misses the core of a band misses the band near its core: the band is
continuous with period `1` in the first variable, so the tube lemma applies over `[0, 1]`. -/
theorem exists_pos_forall_notMem_of_core {f : ℝ × ℝ → M} (hf : Continuous f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {K : Set M} (hK : IsClosed K)
    (hmiss : ∀ s, f (s, 0) ∉ K) : ∃ w : ℝ, 0 < w ∧ ∀ s t, |t| ≤ w → f (s, t) ∉ K := by
  have hU : IsOpen (f ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hf
  have hsub : Icc (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) ⊆ f ⁻¹' Kᶜ := by
    rintro ⟨s, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    subst ht
    exact hmiss s
  obtain ⟨V, W, -, hW, hV, hW0, hVW⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hU hsub
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hW 0 (hW0 rfl)
  refine ⟨ε / 2, by positivity, fun s t ht => ?_⟩
  have htW : t ∈ W := hεW (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    linarith)
  have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have h1 : f (Int.fract s, t) ∉ K := hVW (mk_mem_prod (hV hfr) htW)
  have h2 := apply_add_int_of_periodic hper ⌊s⌋ (Int.fract s) t
  rw [Int.fract_add_floor] at h2
  rw [h2]
  exact h1

/-- **A trivial component next to thin bands.**  Let `b` be a family of bands of the
oriented three-manifold `M` and `φ` an oriented coordinate ball such that the image of the
standard ball misses the cores of the bands.  Then for a small width `w` the thinner bands
`(s, t) ↦ b j (s, w * t)`, together with the image of the standard flat annulus (the band
`φ ∘ tiltedBand 0`), form a family of bands, and the framed link `L'` swept out by all of them
is the union of the framed link `L₀` swept out by the thinner bands and a trivial framed knot. -/
theorem exists_isTrivialUnion_thinBand [T2Space M] {o : Manifold.Orientation I M} {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : IsOrientedBall o φ) (hmiss : ∀ j s, b j (s, 0) ∉ φ '' standardBall) :
    ∃ (w : ℝ) (L₀ L' : FramedLink I M), 0 < w ∧ w ≤ 1 ∧ IsBandFamily I (thinBand w b) ∧
      (L₀ : Set M) = bandSet (thinBand w b) ∧
      IsBandFamily I (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) (thinBand w b)) ∧
      (L' : Set M) =
        bandSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) (thinBand w b)) ∧
      IsTrivialUnion o L₀ L' := by
  have hK : IsClosed (φ '' standardBall) :=
    (isCompact_standardBall.image hφ.1.continuous).isClosed
  -- a width below which all the bands miss the ball
  obtain ⟨w, hw, hw1, hwK⟩ : ∃ w : ℝ, 0 < w ∧ w ≤ 1 ∧
      ∀ j s t, |t| ≤ w → b j (s, t) ∉ φ '' standardBall := by
    choose wj hwj using fun j =>
      exists_pos_forall_notMem_of_core (hb.1 j).continuous (hb.2.1 j) hK (hmiss j)
    rcases isEmpty_or_nonempty (Fin n) with hn | hn
    · exact ⟨1, one_pos, le_rfl, fun j => isEmptyElim j⟩
    · obtain ⟨j₀, hj₀⟩ := Finite.exists_min wj
      exact ⟨min 1 (wj j₀), lt_min one_pos (hwj j₀).1, min_le_left _ _, fun j s t ht =>
        (hwj j).2 s t (ht.trans ((min_le_right _ _).trans (hj₀ j)))⟩
  have hthin : IsBandFamily I (thinBand w b) := hb.thinBand hw hw1
  have hone := SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hset : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hdisj : Disjoint (φ '' standardBall) (bandSet (thinBand w b)) := by
    rw [Set.disjoint_right]
    rintro x ⟨j, s, t, ht, rfl⟩
    rw [thinBand_apply]
    refine hwK j s (w * t) ?_
    rw [abs_mul, abs_of_pos hw]
    exact mul_le_of_le_one_right hw.le ht
  have hsub : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) ⊆ φ '' standardBall := by
    rintro x ⟨-, s, t, ht, rfl⟩
    exact mem_image_of_mem φ (tiltedBand_mem_standardBall 0 ht)
  have happ := hone.append hthin (hdisj.mono_left hsub)
  refine ⟨w, ⟨bandSet (thinBand w b), n, _, hthin, rfl⟩, ⟨_, 1 + n, _, happ, rfl⟩, hw, hw1,
    hthin, rfl, happ, rfl, φ, hφ, hdisj, ?_⟩
  show bandSet (Fin.append (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) (thinBand w b)) =
    bandSet (thinBand w b) ∪ φ '' standardAnnulus
  rw [bandSet_append, hset, union_comm]

end Skein
