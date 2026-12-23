/-
A trivial union in standard position over a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.BallPosition
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.Stack

/-!
# A trivial union in standard position

If the framed link `L'` is the union of the framed link `L` and a trivial framed knot, then a
smooth family of diffeomorphisms of the fibred manifold moves the coordinate ball of the trivial
knot into a fibre chart, in which the knot is the standard flat annulus and no core of `L` lies
over the square of the chart.

## Main results

* `Skein.abs_apply_le_two_of_mem_standardAnnulus`: the standard flat annulus lies in the cube of
  half side `2`.
* `Skein.Fibred.exists_isLoopGerm_of_isTrivialUnion`: a trivial union in standard position.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein

/-- The coordinates of a point of the standard flat annulus are at most `2` in absolute
value. -/
theorem abs_apply_le_two_of_mem_standardAnnulus {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ standardAnnulus) (k : Fin 3) : |x k| ≤ 2 := by
  obtain ⟨h2, -, h4⟩ := hx
  fin_cases k
  · show |x 0| ≤ 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 0 + 2), mul_self_nonneg (x 1)],
      by nlinarith [sq_nonneg (x 0 - 2), mul_self_nonneg (x 1)]⟩
  · show |x 1| ≤ 2
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x 1 + 2), mul_self_nonneg (x 0)],
      by nlinarith [sq_nonneg (x 1 - 2), mul_self_nonneg (x 0)]⟩
  · show |x 2| ≤ 2
    rw [h2, abs_zero]
    norm_num

namespace Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- **A trivial union in standard position.**  If `L'` is the union of `L` and a trivial framed
knot, then `L` is swept out by a family of bands `b` and `L'` by `b` together with one more band
`a`, which one smooth family of diffeomorphisms of `M`, starting at the identity, carries to a
standard loop beside the bands of `L` over the open square of half side `27/10` of a fibre
chart. -/
theorem exists_isLoopGerm_of_isTrivialUnion [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (a : ℝ × ℝ → M),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      IsBandFamily I b ∧ (L : Set M) = bandSet b ∧
      IsBandFamily I (Fin.append b fun _ : Fin 1 => a) ∧
      (L' : Set M) = bandSet (Fin.append b fun _ : Fin 1 => a) ∧
      IsLoopGerm o p e ψ (27 / 10) (fun i q => Ξ 1 (b i q)) (fun q => Ξ 1 (a q)) := by
  obtain ⟨φ, hφ, hdisj, hL'⟩ := h
  obtain ⟨n, b, hb, hLb⟩ := L.exists_bands
  have hLb' : (L : Set M) = bandSet b := hLb
  -- the band of the trivial knot: the standard flat annulus seen in the ball
  have ha : IsBandFamily I fun _ : Fin 1 => fun q => φ (tiltedBand 0 q) :=
    SkeinModule.isBandFamily_comp_tiltedBand hφ 0
  have hSa : bandSet (fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) = φ '' standardAnnulus := by
    rw [bandSet_comp φ fun _ : Fin 1 => tiltedBand 0, bandSet_tiltedBand_zero]
  have hd : Disjoint (bandSet b) (bandSet fun _ : Fin 1 => fun q => φ (tiltedBand 0 q)) := by
    rw [hSa, ← hLb']
    exact (hdisj.mono_left (image_mono standardAnnulus_subset_standardBall)).symm
  -- the cores of the bands of `L` miss the ball
  have hcore : ∀ i s, b i (s, 0) ∈ (L : Set M) := fun i s => by
    rw [hLb']
    exact mem_bandSet b i (by simp)
  have hc : ∀ i : Fin n, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => b i (s, 0) := fun i =>
    (hb.1 i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  obtain ⟨Ξ, e, ψ, hΞ, hΞ0, hψ, hF1, hF2⟩ := exists_diffeomorph_family_ball_position hp hφ hc
    (fun i s => hb.2.1 i s 0) (fun i s => hb.2.2.2.2 i s 0 (by simp))
    (fun i s x hx hcx =>
      (Set.disjoint_left.mp hdisj (mem_image_of_mem φ hx) (hcx ▸ hcore i s)).elim)
  refine ⟨Ξ, e, ψ, n, b, fun q => φ (tiltedBand 0 q), hΞ, hΞ0, hb, hLb', hb.append ha hd, ?_,
    hψ, fun s => ?_, fun i s q h0 h1 hq => ?_⟩
  · rw [bandSet_append, hSa, ← hLb']
    exact hL'
  · -- the loop: the annulus lies in the cube on which the chart is the ball
    have hev : ∀ᶠ r : ℝ × ℝ in 𝓝 ((s, 0) : ℝ × ℝ), |r.2| < 1 :=
      (continuous_snd.abs.continuousAt (x := ((s, 0) : ℝ × ℝ))).eventually_lt continuousAt_const
        (by simp)
    filter_upwards [hev] with r hr
    refine hF1 _ fun k => (abs_apply_le_two_of_mem_standardAnnulus ?_ k).trans (by norm_num)
    rw [← bandSet_tiltedBand_zero]
    exact mem_bandSet (fun _ : Fin 1 => tiltedBand 0) 0 hr.le
  · -- the square is free: a core point over it would come from the ball
    obtain ⟨x, hx, hcx⟩ := hF2 i s q hq h0 h1
    exact Set.disjoint_left.mp hdisj
      (mem_image_of_mem φ fun k => (hx k).trans (by norm_num)) (hcx ▸ hcore i s)

end Fibred

end Skein
