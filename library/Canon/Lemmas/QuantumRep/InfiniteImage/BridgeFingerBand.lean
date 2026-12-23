/-
Helper lemmas for the infinite image of the quantum representations: the third band across the
bridge alone, and the bands of the picture with both pairs of turn-backs.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFar
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFingerCores
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.TripleTwistCapsCyl
import Canon.Lemmas.Skein.TwoStrand.Cores

/-!
# The band `far` across the bridge

In the picture of the full twist of three strands across the bridge with both pairs of
turn-backs, the three strands form one band: the band of the strand `far` with a thin finger
round the hole `0`.  The finger is retracted onto the band of `far`.  This file provides the two
ends of that argument: the picture has a band at all, because the middle of the strand `far`
belongs to none of the turn-backs, and the third band of the bridge triple alone is a framed
link with the class of the round annulus about the hole `1`.

## Main statements

* `Surface.StandardModel.nonempty_fin_of_cores_picAB`: the picture with both pairs of
  turn-backs has a band.
* `Surface.StandardModel.exists_framedLink_far_band`: the third band alone is a band family,
  and its framed link has the class of the lift of the round annulus about the hole `1`.
-/

open Set Function Filter QuantumRep.InfiniteImage
open Complex (I exp)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}

/-- **The picture with both pairs of turn-backs has a band.**  In a setting of the full twist of
three strands across the bridge, let `β₄` be bands whose core points are the core points of the
three bands outside the images of the two tubes of the turn-backs, together with the images of
the centre lines of the turn-backs.  Then `β₄` has at least one band: the point of the line
`far` at the height `0` is a core point of the third band and lies in neither tube. -/
theorem nonempty_fin_of_cores_picAB (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {s a w δ : ℝ} (hs : s = 1 / (20 * (g : ℝ))) (ha : 0 < a) (hδ : a < δ)
    (hδ' : δ ≤ 1 / (10 * g))
    {c : EuclideanSpace ℝ (Fin 3) → U} {c' : U → EuclideanSpace ℝ (Fin 3)} {O : Set U}
    {β : Fin 3 → ℝ × ℝ → U}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β s w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hplane : ∀ i, Subtype.val '' Skein.band β i = tripleBand g w i)
    {n₄ : ℕ} {β₄ : Fin n₄ → ℝ × ℝ → U}
    (hcores : ∀ x : U, (∃ i t, β₄ i (t, 0) = x) ↔
        ((∃ i t, β i (t, 0) = x) ∧ x ∉ c '' (tubeA s a ∪ tubeB s a)) ∨
          x ∈ c '' (aff (-(a / 2)) (midA s) (exp (tilt * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8)) ∨
          x ∈ c '' (aff (a / 2) (midB s) (exp (-(tilt : ℂ) * I)) ''
            TwoStrand.turnBackCores (5 * s / 2) (2 * w) (3 * a / 8))) :
    Nonempty (Fin n₄) := by
  subst hs
  have hs0 := hS.s_pos
  have hδ0 := hS.δ_pos
  -- the point of the line `far` at the height `0` is a core point of the third band
  obtain ⟨x₀, hx₀⟩ := exists_core_eq_chart_farPos hg hε hε' hδ' hS hc hplane
    (y := 0) (by rw [abs_zero]; exact hδ0.le)
  have hmem : pt 0 (farPos (1 / (20 * (g : ℝ)))) ∈
      cyl (Icc (-δ) δ) (16 * (1 / (20 * (g : ℝ)))) := by
    refine ⟨⟨by simp only [pt_apply_zero]; linarith, by simp only [pt_apply_zero]; exact hδ0.le⟩,
      ?_⟩
    rw [cx_pt, norm_farPos hs0.le]
    linarith
  -- it lies in neither tube, the chart being injective on the cylinder
  have hout : c (pt 0 (farPos (1 / (20 * (g : ℝ))))) ∉
      c '' (tubeA (1 / (20 * (g : ℝ))) a ∪ tubeB (1 / (20 * (g : ℝ))) a) := by
    rintro ⟨q, hq, hqc⟩
    have hqZ : q ∈ twistBall (1 / (9 * (g : ℝ))) (4 + ε) := by
      rcases hq with hq | hq
      · exact hS.subset (tubeA_subset_cyl hs0.le ha.le hδ.le hq)
      · exact hS.subset (tubeB_subset_cyl hs0.le ha.le hδ.le hq)
    have hq0 : q = pt 0 (farPos (1 / (20 * (g : ℝ)))) := by
      rw [← hS.chart.symm_apply q hqZ, hqc, hS.chart.symm_apply _ (hS.subset hmem)]
    rcases hq with hq | hq
    · have h := hq.1.2
      rw [hq0, pt_apply_zero] at h
      linarith
    · have h := hq.1.1
      rw [hq0, pt_apply_zero] at h
      linarith
  obtain ⟨i, -, -⟩ := (hcores _).2 (Or.inl ⟨⟨2, x₀, hx₀⟩, hout⟩)
  exact ⟨i⟩

/-- **The third band alone.**  The third band of the three bands across the bridge is a band
family by itself, and the framed link it sweeps out has the class of the lift of the round
annulus about the hole `1`. -/
theorem exists_framedLink_far_band (hg : 2 ≤ g) (hε : 0 < ε) {w : ℝ} (hw : 0 < w)
    (hw' : w ≤ 1 / (100 * g)) {β : Fin 3 → ℝ × ℝ → handleNbhd hg ε}
    (hβ : IsBandFamily (𝓡 3) β)
    (hplane : Subtype.val '' Skein.band β 2 = tripleBand g w 2)
    {N₂ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN₂ : Subtype.val '' (N₂ : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5))
    (R : Type*) [CommRing R] (A : Rˣ) :
    IsBandFamily (𝓡 3) (fun _ : Fin 1 => β 2) ∧
      ∃ F : FramedLink (𝓡 3) (handleNbhd hg ε),
        (F : Set (handleNbhd hg ε)) = bandSet (fun _ : Fin 1 => β 2) ∧
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            R A F =
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
            R A N₂ := by
  have hb : IsBandFamily (𝓡 3) (fun _ : Fin 1 => β 2) :=
    hβ.reindex (σ := fun _ : Fin 1 => (2 : Fin 3)) (Function.injective_of_subsingleton _)
  refine ⟨hb, ⟨bandSet (fun _ : Fin 1 => β 2), 1, _, hb, rfl⟩, rfl, ?_⟩
  have hset : bandSet (fun _ : Fin 1 => β 2) = Skein.band β 2 := by
    rw [bandSet_eq_iUnion]
    exact iUnion_const _
  have hF : Subtype.val '' ((⟨bandSet (fun _ : Fin 1 => β 2), 1, _, hb, rfl⟩ :
      FramedLink (𝓡 3) (handleNbhd hg ε)) : Set (handleNbhd hg ε)) = tripleBand g w 2 := by
    rw [← hplane, ← hset]
    rfl
  exact (SkeinModule.mk_eq_of_isotopic _ R A
    (isotopicB_bridge_far hg hw hw' (defect_nonpos_subset_handleSet hg hε) hN₂ hF)).symm

end Surface.StandardModel
