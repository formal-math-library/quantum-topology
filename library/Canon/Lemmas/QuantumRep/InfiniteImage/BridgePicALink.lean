/-
The link with the turn-backs of the strips `out` and `inn` across the bridge is a multiple of
the annulus about the hole `1`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePicA
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePicAFar
import Canon.Lemmas.Skein.TripleTwistCarrier

/-!
# The link with the turn-backs of `out` and `inn` is a multiple of `v₂`

In the setting of the three strands across the bridge (`Skein.TripleTwist.IsTripleSetting`, with
the chart of the bridge arm and the three planar bands of
`Surface.StandardModel.exists_isTripleSetting_bridge`), the framed link `K₂` which shows the
picture with the turn-backs of the strips `out` and `inn` (`Skein.TripleTwist.picA`) has, in the
skein module of the neighbourhood of the handlebody, a class which is a multiple of the class of
the lift `v₂` of the round annulus about the hole `1`: the loop of `out` and `inn` lies in a ball
(`Surface.StandardModel.exists_far_picA`), and the remaining band `far` is isotopic to `v₂`
(`Surface.StandardModel.mk_far_picA`).

## Main statements

* `Surface.StandardModel.exists_mk_picA_eq_smul`: the class of `K₂` is a multiple of the class
  of `v₂`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- **The link with the turn-backs of `out` and `inn` is a multiple of `v₂`.**  In the setting
of the three strands across the bridge, with the chart given by the model chart of the bridge arm
and the bands given by the three planar bands, let `K₂` be a framed link which is the outside
part of the links together with the picture with the turn-backs of `out` and `inn` over the zone
of height `1 / (12 g)`, and `N₂` a framed link whose carrier is the lift to the upper sheet of
the round annulus about the hole `1`.  Then the class of `K₂` in the skein module of the
neighbourhood of the handlebody is a multiple of the class of `N₂`. -/
theorem exists_mk_picA_eq_smul (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hws : 32 * w ≤ 1 / (20 * g)) (hδ : 1 / (12 * g) < δ) (hδ' : δ ≤ 1 / (10 * g))
    {c : EuclideanSpace ℝ (Fin 3) → handleNbhd hg ε}
    {c' : handleNbhd hg ε → EuclideanSpace ℝ (Fin 3)} {O : Set (handleNbhd hg ε)}
    {β : Fin 3 → ℝ × ℝ → handleNbhd hg ε}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β (1 / (20 * g)) w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hplane : ∀ i, Subtype.val '' Skein.band β i =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
        starAnnulus (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)))
    {K₂ N₂ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hK₂ : (K₂ : Set (handleNbhd hg ε)) = O ∪ c '' picA (1 / (20 * g)) w (1 / (12 * g)) δ)
    (hN₂ : Subtype.val '' (N₂ : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5))
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ x : R,
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A K₂ =
        x • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N₂ := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  have hw := hS.w_pos
  have ha : (0 : ℝ) < 1 / (12 * g) := by positivity
  -- the framed link of the three bands
  obtain ⟨K, hK⟩ : ∃ K : FramedLink (𝓡 3) (handleNbhd hg ε),
      (K : Set (handleNbhd hg ε)) = bandSet β :=
    ⟨⟨bandSet β, 3, β, hS.isPicture.isBandFamily, rfl⟩, rfl⟩
  have hKO : (K : Set (handleNbhd hg ε)) =
      O ∪ c '' triPic w δ (fun k _ => pos (1 / (20 * g)) k) fun _ _ => 0 :=
    hK.trans hS.isPicture.bandSet_eq
  have hK₂' : Subtype.val '' (K₂ : Set (handleNbhd hg ε)) =
      (Subtype.val '' (K : Set (handleNbhd hg ε)) \
          bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' picA (1 / (20 * g)) w (1 / (12 * g)) δ := by
    rw [hK₂]
    exact hS.image_val_union hc hKO (picA_subset_cyl hS.s_pos hw hws ha.le hδ.le)
  -- the loop lies in a ball, and the band `far` alone is `v₂`
  obtain ⟨S, hSv, x, hx⟩ := exists_far_picA hg hε hw hws ha hδ hδ' hK hplane hK₂' R A
  refine ⟨x, ?_⟩
  rw [hx, mk_far_picA hg hε hε' hw hws ha hδ hδ' hS.isPicture.isBandFamily hK hplane
    (hS.image_val_inter hc hKO) (by rw [hSv, hK₂']) hN₂ R A]

end Surface.StandardModel
