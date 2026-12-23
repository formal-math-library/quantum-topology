/-
The bridge twist on the three annuli of the middle link of the block of the level ten.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFinger
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePicALink
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTripleB
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTripleAxis
import Canon.Lemmas.Skein.TripleTwist
import Canon.Lemmas.Skein.TripleTwistCarrier

/-!
# The bridge twist on three strands

The middle link of the three-dimensional block of the standard handlebody is the lift `N₁` of the
round annuli `v₁`, `v₁'` about the hole `0` and `v₂` about the hole `1`; all three cross the
bridge.  The bridge twist turns the three strands once about the axis of the bridge arm, and the
class of the twisted link is computed by the full twist of three strands
(`Skein.TripleTwist.IsTripleSetting.exists_mk_tripleTwist`): a combination of the classes of
`N₁` and of four links with turn-backs.  Two of these are the lift `N₀` of the annulus round
both holes and of `v₁`, the two others are multiples of the lift `N₂` of `v₂`.  Hence the bridge
twist sends the class of `N₁` to `-A¹⁵ [N₁] + (A⁵ - A¹³) [N₀]` plus a multiple of `[N₂]`.

## Main statements

* `Surface.StandardModel.image_val_eq_of_isTripleSetting_bridge`: the carrier in `ℝ³` of a link
  showing a picture in the cylinder of the chart of the bridge arm.
* `Surface.StandardModel.exists_map_bridgeTwist_mk_blockOne`: the bridge twist on the class of
  the middle link of the block.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- The carrier in `ℝ³` of a framed link which shows a picture in the cylinder of the chart of
the bridge arm and is, outside, the link of the three strands across the bridge: the three bands
of the bridge triple outside the image of the cylinder, together with the image of the
picture. -/
theorem image_val_eq_of_isTripleSetting_bridge (hg : 2 ≤ g)
    {w δ : ℝ} {c : EuclideanSpace ℝ (Fin 3) → handleNbhd hg ε}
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
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P ⊆ cyl (Icc (-δ) δ) (16 * (1 / (20 * g))))
    {L : FramedLink (𝓡 3) (handleNbhd hg ε)} (hL : (L : Set (handleNbhd hg ε)) = O ∪ c '' P) :
    Subtype.val '' (L : Set (handleNbhd hg ε)) =
      ((⋃ i, tripleBand g w i) \
          bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' P := by
  rw [hL, hS.image_val_union hc hS.isPicture.bandSet_eq hP, bandSet_eq_iUnion, image_iUnion]
  simp_rw [hplane]
  rfl

/-- **The bridge twist on the three annuli.**  Let `N₁` be a framed link of the neighbourhood of
the handlebody whose carrier is the lift to the upper sheet of the two round annuli about the
hole `0` and the round annulus about the hole `1`, `N₀` one whose carrier is the lift of the
annulus round both holes and of the inner annulus about the hole `0`, and `N₂` one whose carrier
is the lift of the annulus about the hole `1`.  If `A⁴ - 1` and `A⁴ + 1` are units, the bridge
twist sends the class of `N₁` to `-A¹⁵ [N₁] + (A⁵ - A¹³) [N₀]` plus a multiple of `[N₂]`. -/
theorem exists_map_bridgeTwist_mk_blockOne (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {N₀ N₁ N₂ : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (h0 : Subtype.val '' (N₀ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (neckAnnulus g ∪ holeAnnulus g 0 (6 / 5) (7 / 5)))
    (h1 : Subtype.val '' (N₁ : Set (handleNbhd hg ε)) =
      sheet g 1 '' (holeAnnulus g 0 (6 / 5) (7 / 5) ∪ holeAnnulus g 0 (8 / 5) (9 / 5) ∪
        holeAnnulus g 1 (6 / 5) (7 / 5)))
    (h2 : Subtype.val '' (N₂ : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5)) :
    ∃ x : R, SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
          N₁) =
      (-(A : R) ^ 15) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₁ +
        ((A : R) ^ 5 - (A : R) ^ 13) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₀ +
        x • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N₂ := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  set o := (Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε) with ho
  -- the sizes
  set w : ℝ := 1 / (2240 * g) with hwdef
  set δ : ℝ := 1 / (10 * g) with hδdef
  have hw : 0 < w := by positivity
  have hws : 112 * w ≤ 1 / (20 * g) := by
    rw [hwdef, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hwa : 560 * w ≤ 3 * (1 / (12 * g)) := by
    rw [hwdef, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hδ : 1 / (12 * (g : ℝ)) < δ := by
    rw [hδdef, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hs0 : (0 : ℝ) < 1 / (20 * g) := by positivity
  have ha0 : (0 : ℝ) < 1 / (12 * g) := by positivity
  -- the three strands through the bridge
  obtain ⟨c, c', O, β, K, KT, hS, hc, -, -, hKO, hiso, hKT, hKT', hplane, hcore⟩ :=
    exists_isTripleSetting_bridge hg hε hε' hw (by linarith) hδ.le le_rfl h1
  -- the full twist of three strands
  obtain ⟨K₂, K₃, K₄, K₅, hK₂, hK₃, hK₄, hK₅, hrel⟩ := hS.exists_mk_tripleTwist R A hA₁ hA₂
    ha0 hδ (by linarith) hwa hKO hKT'
  -- the four links with turn-backs
  obtain ⟨x₂, hx₂⟩ := exists_mk_picA_eq_smul hg hε hε' (by linarith) hδ le_rfl hS hc hplane
    hK₂ h2 R A
  obtain ⟨x₄, hx₄⟩ := exists_mk_picAB_eq_smul hg hε hε' (by linarith) hwa hδ le_rfl hS hc hplane
    hcore hK₄ h2 R A
  have hx₃ := mk_eq_of_image_val_eq_picB hg hε hε' hw (by linarith) hwa hδ le_rfl
    (image_val_eq_of_isTripleSetting_bridge hg hS hc hplane
      (picB_subset_cyl hs0 hw (by linarith) ha0.le hδ.le) hK₃) h0 A hA₁ hA₂
  have hx₅ := mk_eq_of_image_val_eq_picAxis hg hε hε' hw hwa hδ le_rfl
    (image_val_eq_of_isTripleSetting_bridge hg hS hc hplane
      (picAxis_subset_cyl hs0 hw (by linarith)) hK₅) h0 A hA₁ hA₂
  -- the twisted link
  have hmap : SkeinModule.map o o R A (bridgeTwist hg hε hε') (SkeinModule.mk o R A N₁) =
      SkeinModule.mk o R A KT := by
    rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
    exact SkeinModule.map_mk_of_coe_eq (bridgeTwist hg hε hε').contMDiff
      (bridgeTwist hg hε hε').injective (preserves_bridgeTwist hg hε hε') hKT
  refine ⟨((((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * ((A ^ 8 : Rˣ) : R) ^ 2 *
      (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R))) * x₂ +
    ((((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * ((A ^ 8 : Rˣ) : R) *
      (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) ^ 2) * x₄, ?_⟩
  rw [hmap, hrel, hx₂, hx₃, hx₄, hx₅, SkeinModule.mk_eq_of_isotopic o R A hiso]
  -- the coefficients
  have hμ : (((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) * (A : R) ^ 9 = -1 := by
    have h1 : ((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) * (-(A ^ 3)) ^ (3 : ℤ) = 1 := by
      rw [← zpow_add]
      simp
    have h2 := congrArg (fun u : Rˣ => (u : R)) h1
    simp only [Units.val_mul, Units.val_one] at h2
    have h3 : (((-(A ^ 3)) ^ (3 : ℤ) : Rˣ) : R) = -(A : R) ^ 9 := by
      rw [zpow_ofNat]
      push_cast
      ring
    rw [h3] at h2
    linear_combination -h2
  set m : R := (((-(A ^ 3)) ^ (-3 : ℤ) : Rˣ) : R) with hm
  have e1 : m * ((A ^ 8 : Rˣ) : R) ^ 3 = -(A : R) ^ 15 := by
    push_cast
    linear_combination (A : R) ^ 15 * hμ
  have e2 : m * ((A ^ 8 : Rˣ) : R) ^ 2 * (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) +
      (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) * ((-(A ^ 3) : Rˣ) : R) =
      (A : R) ^ 5 - (A : R) ^ 13 := by
    push_cast
    linear_combination ((A : R) ^ 13 - (A : R) ^ 9) * hμ
  rw [e1, ← e2]
  module

end Surface.StandardModel
