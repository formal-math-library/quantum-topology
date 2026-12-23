/-
The bridge twist on the annuli round the first two holes.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTwoStrand
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeWindows
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeCaps

/-!
# The bridge twist on the annuli round the first two holes

The two round annuli `v` about the holes `0` and `1` of the standard handlebody cross the bridge
between the two holes once each.  The bridge twist turns the bridge once about its axis, so it
twists the two strands of `v` about each other by a full turn, and the two-strand relation of
the skein module expresses the class of the twisted link by the class of `v` and the class of
the link obtained by turning the two strands back, which is the annulus `u` round both holes.

* `Surface.StandardModel.map_bridgeTwist_mk_holeAnnuli`: the bridge twist sends `[v]` to
  `A⁸ [v] + (A⁶ - A²) [u]`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g : ℕ} {ε : ℝ}

/-- **The bridge twist on the annuli round the first two holes.**  Let `Nv` be a framed link of
the neighbourhood of the handlebody whose carrier is the lift to the upper sheet of the two
round annuli about the holes `0` and `1`, and `Nu` one whose carrier is the lift of the annulus
round both holes.  If `A⁴ - 1` and `A⁴ + 1` are units, the bridge twist sends the class of
`Nv` to `A⁸ [Nv] + (A⁶ - A²) [Nu]`. -/
theorem map_bridgeTwist_mk_holeAnnuli (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {Nu Nv : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hNu : Subtype.val '' (Nu : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g)
    (hNv : Subtype.val '' (Nv : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnuli g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A Nv) =
      (A : R) ^ 8 • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nv +
        ((A : R) ^ 6 - (A : R) ^ 2) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Nu := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hU : Surface.standard g ⊆ (handleNbhd hg ε : Set (EuclideanSpace ℝ (Fin 3))) :=
    standard_subset_handleSet hg hε
  -- the ovals with their windows and the capped ovals
  obtain ⟨K, hK, hΩ, hKset, t₁, c₁, t₂, c₂, hwin₁, hwin₂⟩ := exists_bridgeOvals_windows hg
  obtain ⟨Ke, hKe, hΩe, hKeset, hiso⟩ := exists_bridgeCaps hg
  obtain ⟨N, hN⟩ := exists_framedLink_opens_sheet hK hΩ (U := handleNbhd hg ε)
    fun i p => sheet_mem_of_standard_subset hU (hΩ i p)
  obtain ⟨Ne, hNe⟩ := exists_framedLink_opens_sheet hKe hΩe (U := handleNbhd hg ε)
    fun i p => sheet_mem_of_standard_subset hU (hΩe i p)
  -- the windows are not constant
  have hδ0 : (0 : ℝ) < 1 / (10 * g) := by positivity
  have h0mem : (0 : ℝ) ∈ Icc (-(1 / (10 * (g : ℝ)))) (1 / (10 * g)) :=
    ⟨by linarith, hδ0.le⟩
  have hδmem : (1 / (10 * (g : ℝ))) ∈ Icc (-(1 / (10 * (g : ℝ)))) (1 / (10 * g)) :=
    ⟨by linarith, le_rfl⟩
  have hsmem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hc₁ : c₁ ≠ 0 := by
    rintro rfl
    have ha := hwin₁ 0 h0mem 0 hsmem
    have hb := hwin₁ _ hδmem 0 hsmem
    rw [zero_mul] at ha hb
    have h' := congrArg Complex.im (ha.symm.trans hb)
    simp only at h'
    linarith
  have hc₂ : c₂ ≠ 0 := by
    rintro rfl
    have ha := hwin₂ 0 h0mem 0 hsmem
    have hb := hwin₂ _ hδmem 0 hsmem
    rw [zero_mul] at ha hb
    have h' := congrArg Complex.im (ha.symm.trans hb)
    simp only at h'
    linarith
  -- the three steps
  have h1 : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
      R A Nv = SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
        (handleNbhd hg ε)) R A N :=
    SkeinModule.mk_eq_of_isotopic _ R A
      (isotopicB_holeAnnuli_ovalBand hg hU hNv (hKset ▸ hN))
  have h2 : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
      R A Ne = SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens
        (handleNbhd hg ε)) R A Nu :=
    SkeinModule.mk_eq_of_isotopic _ R A (hiso hU hNe hNu).isotopic
  have h3 := map_bridgeTwist_mk_eq_of_turnBacks hg hε hε' A hA₁ hA₂
    (h := 3 / (20 * g)) (w := 1 / (800 * g)) (μ := 1 / (400 * g)) (δ := 1 / (10 * g))
    (ρ := 1 / (5 * g)) (by positivity)
    (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    (by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hg0 hg0, mul_pos (mul_pos hg0 hg0) hg0])
    le_rfl le_rfl
    (by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith)
    (by positivity)
    (by
      rw [show 2 * ((1 : ℝ) / (800 * g)) = 1 / (400 * g) by field_simp; ring])
    (by
      rw [show 40 * ((1 : ℝ) / (400 * g)) = 40 / (400 * g) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    (by
      rw [show 35 * ((1 : ℝ) / (400 * g)) = 35 / (400 * g) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith)
    hK hΩ (i₁ := 1) (i₂ := 0) (e₁ := -1) (e₂ := 1) hc₁ (by norm_num) hc₂ (by norm_num)
    hwin₁ hwin₂ (fun h => absurd h (by decide))
    (fun z hz hy hx => abs_sub_le_of_mem_bandSet_ovalBand hg (hKset ▸ hz) hy hx)
    hKe hΩe (hKset ▸ hKeset) hN hNe
  rw [h1, h3, h2]
  simp only [Units.val_pow_eq_pow_val]

end Surface.StandardModel
