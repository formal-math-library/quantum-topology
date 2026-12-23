/-
The pictures in the box of the members of a skein triple of the strip.
-/
import Canon.Lemmas.Skein.BigonStrip.Sign
import Canon.Lemmas.Skein.BigonStrip.Move
import Canon.Lemmas.Skein.BigonStrip.AffineChart
import Canon.Lemmas.Skein.BigonStrip.AffineCores
import Canon.Lemmas.Skein.BigonStrip.BoxModels
import Canon.Lemmas.Skein.BigonStrip.StdCores
import Canon.Lemmas.Skein.BigonPictureRound
import Canon.Lemmas.Skein.BigonPictureScaleA
import Canon.Lemmas.Skein.BigonPictureScaleB
import Canon.Lemmas.Skein.BigonBoxValue

/-!
# The pictures of a skein triple in the box

The bracket of the stated tangles of the strip is computed in the box.  This file puts the three
members of a skein triple in the position in which the box reads the skein relation.

## Main results

* `Skein.Bigon.exists_isSkeinPicture`: the members of a skein triple have values of a bracket
  which are the values of framed tangles of the box that are, over the square of one chart, the
  crossing and its two smoothings at every scale.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open scoped Manifold ContDiff
open Set Skein.KRel

noncomputable section

namespace Skein

namespace Bigon

variable {R : Type*} [CommRing R] {w : Rˣ} {b : Bool}
  {kb : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) → R}

/-- **The pictures of a skein triple in the box.**  The members of a skein triple of stated
tangles of the strip have values of a bracket which are the values of framed tangles of the box
with the following pictures in one chart: the crossing, and, at every scale `u`, the two
smoothings with a round profile, the three being the same framed set off the column over the
square of half side `2 u`; there is room above the chart.

The parametrisations of the members are standing upward in a ball of the triple
(`exists_isStandingTriple`); one interior diffeotopy makes the ball affine with a column free of
the cores (`exists_diffeotopy_affine_cores`) and carries the standing triple along; the box
models of the collars are exact pictures in the chart of the affine ball; chart shears change
the scale and the profile of the smoothings. -/
theorem exists_isSkeinPicture (hkb : IsBracket w b kb) {Tp TA TB : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : StatedTangle.IsSkeinTriple orientation Tp TA TB) :
    ∃ (s t : List ℤˣ) (f g : ℝ → ℝ) (Z₀ κ : ℝ) (m : ℝ → ℝ) (a c : ℕ) (Bp : FramedTangleB a c),
      IsRoundAbs m ∧ IsPictureChart Bp.width Bp.height f g Z₀ κ ∧
      Z₀ + 7 / 2 * κ < Bp.height ∧ kb Tp = boxValue w b Bp s t ∧
      ∀ u ∈ Ioc (0 : ℝ) 1, ∃ (aA cA aB cB : ℕ) (BA : FramedTangleB aA cA)
        (BB : FramedTangleB aB cB), kb TA = boxValue w b BA s t ∧ kb TB = boxValue w b BB s t ∧
          IsSkeinPicture f g Z₀ κ m u Bp BA BB := by
  obtain ⟨φ₀, n, m, c₀, a₀, σ, hc₀, hφ₀, eTp, eTA, eTB, hst₀⟩ := exists_isStandingTriple h
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- no point of a core in the ball is on the top or the bottom face of the ball
  have hrib : ∀ k, ∀ q ∈ stdRibbon k, |q 2| < 3 := by
    intro k q hq
    have h01 : ∀ x : ℝ, |Real.smoothTransition x| ≤ 1 := fun x => by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
      exact Real.smoothTransition.le_one x
    fin_cases k
    · rcases hq with ⟨-, hq⟩ | ⟨-, hq⟩
      · have h1 := h01 (1 - q 0 * q 0)
        have h2 := abs_sub_abs_le_abs_sub (q 2) (Real.smoothTransition (1 - q 0 * q 0))
        linarith
      · have h1 := h01 (1 - q 1 * q 1)
        have h2 := abs_sub_abs_le_abs_sub (q 2) (-Real.smoothTransition (1 - q 1 * q 1))
        rw [abs_neg, sub_neg_eq_add] at h2
        linarith
    · exact lt_of_le_of_lt hq.1 (by norm_num)
    · exact lt_of_le_of_lt hq.1 (by norm_num)
  have hface : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ q ∈ standardBall,
      core (c₀ k) (a₀ k) x s = φ₀ q → |q 2| < 3 := by
    intro k x s hs q hq hcq
    have hmem : core (c₀ k) (a₀ k) x s ∈ bandSystemSet (c₀ k) (a₀ k) := by
      have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
      rcases x with i | j
      · exact Or.inl ⟨i, s, 0, abs_le.2 h0, rfl⟩
      · exact Or.inr (mem_iUnion.2 ⟨j, (s, 0), ⟨hs, h0⟩, rfl⟩)
    have h2 : φ₀ q ∈ bandSystemSet (c₀ k) (a₀ k) ∩ φ₀ '' standardBall :=
      ⟨hcq ▸ hmem, q, hq, rfl⟩
    rw [hst₀.1 k] at h2
    obtain ⟨q', ⟨hq'r, hq'b⟩, hqq⟩ := h2
    exact hφ₀.2.2 hq'b hq hqq ▸ hrib k q' hq'r
  obtain ⟨Θ, x₀, y₀, h₀, ρ, hΘ, hφ, haff, hfree₀⟩ :=
    exists_diffeotopy_affine_cores hc₀ hφ₀ hface
  have hc : ∀ k, IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) (fun i => Θ 1 ∘ c₀ k i) (fun j => Θ 1 ∘ a₀ k j) :=
    fun k => (hc₀ k).comp_diffeotopy hΘ h11
  have hst := hst₀.comp_diffeotopy hΘ hc₀
  have hkb0 : kb Tp = kb (StatedTangle.ofParam (hc 0) (σ 0)) := by
    rw [eTp]
    exact hkb.1 _ _ (isotopicB_ofParam_comp_diffeotopy hΘ (hc₀ 0) (σ 0))
  have hkb1 : kb TA = kb (StatedTangle.ofParam (hc 1) (σ 1)) := by
    rw [eTA]
    exact hkb.1 _ _ (isotopicB_ofParam_comp_diffeotopy hΘ (hc₀ 1) (σ 1))
  have hkb2 : kb TB = kb (StatedTangle.ofParam (hc 2) (σ 2)) := by
    rw [eTB]
    exact hkb.1 _ _ (isotopicB_ofParam_comp_diffeotopy hΘ (hc₀ 2) (σ 2))
  obtain ⟨s, t, ξ, B, hξ, hball, hwh, hval, hpic, hout, hmid⟩ :=
    exists_boxModels_of_isStandingTriple hkb hφ hc hst
  -- the cores of the three members after the diffeotopy, and their free column
  have hcore : ∀ k (x : Fin (n k) ⊕ Fin (m k)) (s : ℝ),
      core (fun i => Θ 1 ∘ c₀ k i) (fun j => Θ 1 ∘ a₀ k j) x s = Θ 1 (core (c₀ k) (a₀ k) x s) := by
    intro k x s
    cases x <;> rfl
  have hfree : ∀ k, ∀ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
        p = core (fun i => Θ 1 ∘ c₀ k i) (fun j => Θ 1 ∘ a₀ k j) x s},
      |(p.1.1 : ℝ) - x₀| ≤ 5 / 2 * ρ → |p.1.2 - y₀| ≤ 5 / 2 * ρ →
      p ∈ (Θ 1 ∘ φ₀) '' standardBall := by
    rintro k p ⟨x, s, hs, rfl⟩ hx hy
    rw [hcore] at hx hy ⊢
    obtain ⟨q, hq, hq'⟩ := hfree₀ k x s hs hx hy
    exact ⟨q, hq, by rw [← hq']; rfl⟩
  have hmid' : ∀ k, ∀ q ∈ (B k).framing, 1 / 3 + ξ / 3 ≤ q.1.2.2 → q.1.2.2 ≤ 2 / 3 - ξ / 3 →
      ∃ p ∈ {p | ∃ x, ∃ s ∈ coreDom (n := n k) (m := m k) x,
        p = core (fun i => Θ 1 ∘ c₀ k i) (fun j => Θ 1 ∘ a₀ k j) x s},
        q.1 = boxMap (collarPt p) := by
    intro k q hq h1 h2
    obtain ⟨x, s, hs, hqx⟩ := hmid k q hq h1 h2
    exact ⟨_, ⟨x, s, hs, rfl⟩, hqx⟩
  -- the exact pictures in the chart of the affine ball
  have hP : ∀ k, ∀ x ∈ stdCore k, |x.2.2| ≤ 3 := by
    intro k x hx
    have h01 : ∀ y : ℝ, |hill y| ≤ 1 := fun y => by
      rw [hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    fin_cases k
    · rcases hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · rw [hx]; linarith [h01 x.1]
      · rw [hx, abs_neg]; linarith [h01 x.2.1]
    · rw [show x.2.2 = 0 from hx.1]; norm_num
    · rw [show x.2.2 = 0 from hx.1]; norm_num
  have hex : ∀ k, IsExactPictureOn (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3) (ρ / 3) (1 / 4)
      (boxRot '' stdCore k) (B k) := fun k =>
    isExactPictureOn_of_affine hφ haff hball (hP k) (hpic k) (hmid' k) (hfree k)
  have hchart := isPictureChart_affine haff
  obtain ⟨e0, eA, eB, -⟩ := boxRot_image_stdCore
  have hoff : ∀ k, EqOff (B 0) (B k)
      (pictureColumn (affF y₀ ρ) ((x₀ + 1) / 3) (ρ / 3) 2) := fun k =>
    eqOff_of_affine haff (by rw [(hwh 0).1, (hwh k).1]) (by rw [(hwh 0).2, (hwh k).2])
      (hpic 0) (hpic k) (hout k) (fun x _ hx => stdCore_iff_off k hx)
  have hc0 : IsPictureChart (B 0).width (B 0).height (affF y₀ ρ) (affG h₀ ρ) ((x₀ + 1) / 3)
      (ρ / 3) := by
    rw [(hwh 0).1, (hwh 0).2]; exact hchart
  have hl : (0 : ℝ) < 1 / 4 := by norm_num
  obtain ⟨mr, hm⟩ := exists_isRoundAbs
  -- room above the chart (for the position lemma on the box side)
  have hroom : (x₀ + 1) / 3 + 7 / 2 * (ρ / 3) < (B 0).height := by
    have hq : ∀ k, |(!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) k| ≤ 3 := by
      intro k
      fin_cases k <;> simp
    have h1 := (haff.2 _ hq).1
    have h2 : (((Θ 1 ∘ φ₀) !₂[(3 : ℝ), 3, 0]).1.1 : ℝ) ≤ 1 := ((Θ 1 ∘ φ₀) _).1.1.2.2
    have h3 : (!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) 0 = 3 := rfl
    have h4 : (!₂[(3 : ℝ), 3, 0] : EuclideanSpace ℝ (Fin 3)) 1 = 3 := rfl
    rw [h1, h3, h4] at h2
    rw [(hwh 0).2]
    linarith [haff.1]
  refine ⟨s, t, affF y₀ ρ, affG h₀ ρ, (x₀ + 1) / 3, ρ / 3, mr, _, _, B 0, hm, hc0, hroom, ?_,
    ?_⟩
  · rw [hkb0, hval 0]
  · intro u hu
    obtain ⟨BA', hisoA, hpA, hoA⟩ := exists_through_scale hc0 hm hl (e0 ▸ hex 0) (eA ▸ hex 1)
      (hoff 1) hu
    obtain ⟨BB', hisoB, hpB, hoB⟩ := exists_turn_scale hc0 hm hl (e0 ▸ hex 0) (eB ▸ hex 2)
      (hoff 2) hu
    refine ⟨_, _, _, _, BA', BB', ?_, ?_,
      (e0 ▸ hex 0 : IsExactPictureOn _ _ _ _ _ crossCore (B 0)).isPictureOn hl hchart.2.2.2.1,
      hpA, hpB, hoA, hoB⟩
    · rw [hkb1, hval 1]
      exact boxValue_eq_of_freeEndIsotopic w b hisoA.isotopic.freeEndIsotopic s t
    · rw [hkb2, hval 2]
      exact boxValue_eq_of_freeEndIsotopic w b hisoB.isotopic.freeEndIsotopic s t

end Bigon

end Skein
