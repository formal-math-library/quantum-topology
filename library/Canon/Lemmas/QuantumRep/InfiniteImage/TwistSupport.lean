/-
Framed links off the supports of the neck and bridge twists.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Twists
import Canon.Lemmas.QuantumRep.InfiniteImage.ModelAnnuli
import Canon.Lemmas.Skein.Functoriality

/-!
# Links off the supports of the twists

The neck twist and the bridge twist of the neighbourhood `handleNbhd hg ε` of the standard
handlebody are the identity off the closed bands `neckBand g` and `bridgeBand g`.  Hence they fix
every framed link which does not meet the band, and the induced maps of the Kauffman bracket
skein module fix its class.  The annulus `u` round the holes `0` and `1` does not meet the bridge
band and the annuli `v` round each of the two holes do not meet the neck band.

## Main statements

* `Surface.StandardModel.map_neckTwist_mk_of_forall_notMem`,
  `Surface.StandardModel.map_bridgeTwist_mk_of_forall_notMem`: the class of a framed link off the
  support of a twist is fixed.
* `Surface.StandardModel.map_bridgeTwist_mk_neckAnnulus`: the bridge twist fixes the class of `u`.
* `Surface.StandardModel.map_neckTwist_mk_holeAnnuli`: the neck twist fixes the class of `v`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein

variable {g : ℕ} {ε : ℝ} {R : Type*} [CommRing R]

/-- A diffeomorphism of an oriented manifold which fixes every point of a framed link fixes the
class of the link in the skein module. -/
theorem map_mk_of_forall_eq {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (F : U ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ U)
    (hF : ((Manifold.Orientation.euclidean 3).restrictOpens U).Preserves
      ((Manifold.Orientation.euclidean 3).restrictOpens U) F) (A : Rˣ)
    {N : FramedLink (𝓡 3) U} (hN : ∀ q ∈ (N : Set U), F q = q) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens U)
        ((Manifold.Orientation.euclidean 3).restrictOpens U) R A F
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A N) =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A N := by
  refine SkeinModule.map_mk_of_coe_eq F.contMDiff F.injective hF ?_
  ext q
  constructor
  · intro hq
    exact ⟨q, hq, hN q hq⟩
  · rintro ⟨p, hp, rfl⟩
    rw [hN p hp]
    exact hp

/-- The neck twist fixes the class of every framed link off the neck band. -/
theorem map_neckTwist_mk_of_forall_notMem (hg : 2 ≤ g) (hε : 0 < ε) (A : Rˣ)
    {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : ∀ q ∈ (N : Set (handleNbhd hg ε)), (q : EuclideanSpace ℝ (Fin 3)) ∉ neckBand g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N :=
  map_mk_of_forall_eq _ (preserves_neckTwist hg hε) A
    fun q hq => neckTwist_of_notMem hg hε (hN q hq)

/-- The bridge twist fixes the class of every framed link off the bridge band. -/
theorem map_bridgeTwist_mk_of_forall_notMem (hg : 2 ≤ g) (hε : 0 < ε)
    (hε' : ε ≤ 1 / (3 * g)) (A : Rˣ) {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : ∀ q ∈ (N : Set (handleNbhd hg ε)),
      (q : EuclideanSpace ℝ (Fin 3)) ∉ bridgeBand g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N :=
  map_mk_of_forall_eq _ (preserves_bridgeTwist hg hε hε') A
    fun q hq => bridgeTwist_of_notMem hg hε hε' (hN q hq)

/-- The lift to the upper sheet of the annulus of `u` does not meet the bridge band. -/
theorem sheet_notMem_bridgeBand_of_mem_neckAnnulus (hg : 2 ≤ g) {w : ℂ}
    (hw : w ∈ neckAnnulus g) : sheet g 1 w ∉ bridgeBand g := by
  rintro ⟨h1, h2⟩
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hρ : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  have e0 : sheet g 1 w 0 = w.re := by simp [sheet]
  have e1 : sheet g 1 w 1 = w.im := by simp [sheet]
  rw [e1] at h1
  rw [e0] at h2
  have h3 : |w.im| ≤ holeRadius g := by
    refine h1.trans ?_
    rw [hρ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h4 := le_abs_re_sub_of_mem_neckAnnulus (by omega : 0 < g) hw h3
  have h5 : (8 : ℝ) / (9 * g) < 5 * holeRadius g := by
    rw [hρ, show 5 * (1 / (3 * (g : ℝ))) = 5 / (3 * g) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- The lift to the upper sheet of the annuli of `v` does not meet the neck band. -/
theorem sheet_notMem_neckBand_of_mem_holeAnnuli (hg : 2 ≤ g) {w : ℂ}
    (hw : w ∈ holeAnnuli g) : sheet g 1 w ∉ neckBand g := by
  intro h
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
  have hρ : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  have e0 : sheet g 1 w 0 = w.re := by simp [sheet]
  have h1 : |w.re - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := by
    have h' : |sheet g 1 w 0 - neckCentre g| ≤ 1 / (6 * (g : ℝ)) := h
    rwa [e0] at h'
  have h4 := le_abs_re_sub_of_mem_holeAnnuli hg hw
  have h5 : (1 : ℝ) / (6 * g) < 8 / 5 * holeRadius g := by
    rw [hρ, show 8 / 5 * (1 / (3 * (g : ℝ))) = 8 / (15 * g) by ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **The bridge twist fixes the class of `u`**: a framed link of the neighbourhood which is the
lift to the upper sheet of the annulus round the holes `0` and `1`. -/
theorem map_bridgeTwist_mk_neckAnnulus (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    (A : Rˣ) {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' neckAnnulus g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N := by
  refine map_bridgeTwist_mk_of_forall_notMem hg hε hε' A fun q hq => ?_
  have h : (q : EuclideanSpace ℝ (Fin 3)) ∈ sheet g 1 '' neckAnnulus g :=
    hN ▸ mem_image_of_mem _ hq
  obtain ⟨w, hw, hwq⟩ := h
  rw [← hwq]
  exact sheet_notMem_bridgeBand_of_mem_neckAnnulus hg hw

/-- **The neck twist fixes the class of `v`**: a framed link of the neighbourhood which is the
lift to the upper sheet of the two annuli round the hole `0` and round the hole `1`. -/
theorem map_neckTwist_mk_holeAnnuli (hg : 2 ≤ g) (hε : 0 < ε) (A : Rˣ)
    {N : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' holeAnnuli g) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (neckTwist hg hε)
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N := by
  refine map_neckTwist_mk_of_forall_notMem hg hε A fun q hq => ?_
  have h : (q : EuclideanSpace ℝ (Fin 3)) ∈ sheet g 1 '' holeAnnuli g :=
    hN ▸ mem_image_of_mem _ hq
  obtain ⟨w, hw, hwq⟩ := h
  rw [← hwq]
  exact sheet_notMem_neckBand_of_mem_holeAnnuli hg hw

end Surface.StandardModel
