/-
The bridge twist on a planar picture with two vertical strips: the two-strand relation.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePassage
import Canon.Lemmas.Skein.TwoStrand.Twist

/-!
# The bridge twist and the two-strand relation

The bridge twist of the standard handlebody turns the bridge between the holes `0` and `1` once
about its axis.  In the model chart of the bridge arm a planar picture which crosses the bridge
in two vertical strips is the straight pair of the two-strand lemma of the skein module, and
its image under the bridge twist is the twisted pair.

* `Surface.StandardModel.map_bridgeTwist_mk_eq_of_turnBacks`: for such a picture `K` and a
  picture `Ke` which is `K` with the rectangle of the bridge removed and the planar turn-backs
  put in, the bridge twist sends the class of the lift of `K` to `A⁸` times itself plus
  `A⁶ - A²` times the class of the lift of `Ke`.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.TwoStrand

variable {g : ℕ} {ε : ℝ}

/-- **The bridge twist on a planar picture with two vertical strips.**  Let `K` be a family of
bands of the region of the sheets which crosses the rectangle `|y| ≤ δ`, `|x - x₀| < 1 / g` in
the two vertical strips `||x - x₀| - h| ≤ w`, parametrised affinely as lengthwise windows of the
bands `i₁` and `i₂` (showing the same side if `i₁ = i₂`), and `Ke` a family of bands of the
region of the sheets which sweeps out the picture `K` with the rectangle `|y| ≤ δ`,
`|x - x₀| ≤ ρ` removed and the planar turn-backs `(x₀ + p 1, p 0)`, `p` in
`Skein.TwoStrand.turnBacks h w μ δ`, put in.  If `A⁴ - 1` and `A⁴ + 1` are units, the bridge
twist sends the class of the lift `N` of `K` to the upper sheet to `A⁸ [N] + (A⁶ - A²) [Ne]`,
`Ne` the lift of `Ke`. -/
theorem map_bridgeTwist_mk_eq_of_turnBacks (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {R : Type*} [CommRing R] (A : Rˣ) (hA₁ : IsUnit ((A : R) ^ 4 - 1))
    (hA₂ : IsUnit ((A : R) ^ 4 + 1)) {h w μ δ ρ : ℝ} (hw : 0 < w)
    (hwh : w < h) (hρ : h + w < ρ) (hρ' : ρ ≤ 1 / (5 * g)) (hδ : δ ≤ 1 / (10 * g))
    (hδ' : 1 / (12 * g) < δ) (hμ : 0 < μ) (hμw : μ ≤ 2 * w) (hμh : 40 * μ ≤ h)
    (hμδ : 35 * μ ≤ δ) {n : ℕ} {K : Fin n → ℝ × ℝ → ℂ}
    (hK : IsBandFamily 𝓘(ℝ, ℂ) K) (hΩ : ∀ i p, K i p ∈ sheetRegion g)
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₁ (t₁ + c₁ * t, e₁ * s) = ⟨neckCentre g + (h + w * s), t⟩)
    (hwin₂ : ∀ t ∈ Icc (-δ) δ, ∀ s ∈ Icc (-1 : ℝ) 1,
      K i₂ (t₂ + c₂ * t, e₂ * s) = ⟨neckCentre g + (-h + w * s), t⟩)
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hbox : ∀ z ∈ bandSet K, |z.im| ≤ δ → |z.re - neckCentre g| < 1 / g →
      |(|z.re - neckCentre g|) - h| ≤ w)
    {m : ℕ} {Ke : Fin m → ℝ × ℝ → ℂ} (hKe : IsBandFamily 𝓘(ℝ, ℂ) Ke)
    (hΩe : ∀ i p, Ke i p ∈ sheetRegion g)
    (hKeK : bandSet Ke = bandSet K \ {z | |z.im| ≤ δ ∧ |z.re - neckCentre g| ≤ ρ} ∪
      (fun p : EuclideanSpace ℝ (Fin 3) => (⟨neckCentre g + p 1, p 0⟩ : ℂ)) ''
        turnBacks h w μ δ)
    {N Ne : FramedLink (𝓡 3) (handleNbhd hg ε)}
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) = sheet g 1 '' bandSet K)
    (hNe : Subtype.val '' (Ne : Set (handleNbhd hg ε)) = sheet g 1 '' bandSet Ke) :
    SkeinModule.map ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A
        (bridgeTwist hg hε hε')
        (SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
          R A N) =
      ((A ^ 8 : Rˣ) : R) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A N +
        (((A ^ 6 : Rˣ) : R) - ((A ^ 2 : Rˣ) : R)) • SkeinModule.mk
          ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A Ne := by
  have hg0 : (0 : ℝ) < g := by positivity
  refine map_bridgeTwist_mk_eq_of_bandSet_eq hg hε hε' A hw hwh hρ.le hρ' hδ hδ'.le
    (fun p hp => ⟨hp.1, hp.2.2.1,
      (abs_le_of_mem_turnBacks hμ hμw (by linarith) hp).trans hρ.le⟩)
    hK hΩ he₁ he₂ hwin₁ hwin₂ hbox ?_ hKe hΩe hKeK hN hNe
  intro L LT β hβ hL hw1 hw2 hin hinT hout
  obtain ⟨Le, n', β', -, -, hLe, -, hmk⟩ :=
    SkeinModule.exists_mk_twistedPair_eq_opens (handleNbhd hg ε) R A hA₁ hA₂
      (isOpen_twistBall (1 / (9 * (g : ℝ))) (4 + ε)) (contDiffOn_bridgeModelChart hg hε hε')
      (mapsTo_bridgeModelChart hg hε hε')
      (fun p hp => det_fderiv_bridgeModelChart_pos hg hε hε' hp)
      (injOn_bridgeModelChart hg hε hε') hw hwh hρ (by positivity) hδ' hμ hμw hμh hμδ
      (cylinder_subset_twistBall hg hε hδ (by linarith) hρ') hβ hL hc₁ he₁ hc₂ he₂ hw1 hw2
      hside hin hinT hout
  exact ⟨Le, hLe, hmk⟩

end Surface.StandardModel
