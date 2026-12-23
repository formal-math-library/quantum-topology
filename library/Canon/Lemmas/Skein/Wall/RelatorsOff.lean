/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.Basic
import Canon.Lemmas.Skein.Wall.Moves
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.Wall.BallOff
import Canon.Lemmas.Skein.Wall.IsotopicTrans
import Canon.Lemmas.Skein.Wall.TransverseParam
import Canon.Lemmas.Skein.Wall.TripleParam
import Canon.Lemmas.Skein.Wall.VerticalPosition

/-!
# The picture of a skein triple under a map which fixes its ball

Let the three members of a skein triple of stated tangles be parametrised by bands, with the
ball `φ`, and let `Φ` be an injective map of the thickened surface which fixes the points of
the ball.  If new parametrisations sweep the images under `Φ` of the old tangles without a set
`R` which does not meet the ball, coincide with the old ones at the parameters of the points of
the ball, and have the same ends, then the new tangles form a skein triple with the same ball;
the parametrisation of the first one which carries the ribbons of the crossing is the one which
crosses the wall vertically.
This is how the picture of a skein relation survives a move of its members into vertical
position at a wall, the ball being off the wall: parametrisations of the three members which
run along each other outside the ball are put in vertical position at the wall all at once,
relative to the ball (`Skein.KRel.exists_isWallVertical_of_runsAlong`).

## Main results

* `Skein.image_diff_inter_eq_of_injective`, `Skein.image_diff_diff_eq_of_injective`: the parts
  inside and outside a set of fixed points of the image of a set under an injective map.
* `Skein.IsCrossStrip.of_eq_of_mem`, `Skein.IsArcCrossStrip.of_eq_of_mem`: a ribbon of a picture
  which is a lengthwise piece of a band is one of every parametrisation which agrees with the
  given one at the parameters of the points of the ball.
* `Skein.StatedTangle.isSkeinTripleOff_ofParam_of_image`: the new tangles form a skein triple
  off the wall.
* `Skein.StatedTangle.exists_isSkeinTripleOff_of_runsAlong`: three parametrisations with the
  picture of a skein triple in a ball off the wall, which run along each other outside the
  ball, are isotopic to the members of a skein triple off the wall which are transverse to the
  wall.
* `Skein.StatedTangle.exists_isSkeinTripleOff`: the members of a skein triple are isotopic to the
  members of a skein triple off the wall which are transverse to the wall.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

section Image

variable {α : Type*} {Φ : α → α} {B R : Set α}

/-- The part inside a set `B` of fixed points of the image under an injective map of a set
without a set `R` which does not meet `B` is the part of the set inside `B`. -/
theorem image_diff_inter_eq_of_injective (hΦ : Injective Φ) (hfix : ∀ x ∈ B, Φ x = x)
    (hR : Disjoint R B) (X : Set α) : Φ '' (X \ R) ∩ B = X ∩ B := by
  ext y
  constructor
  · rintro ⟨⟨x, ⟨hxX, -⟩, rfl⟩, hyB⟩
    have hx : Φ x = x := hΦ (hfix _ hyB)
    rw [hx] at hyB ⊢
    exact ⟨hxX, hyB⟩
  · rintro ⟨hyX, hyB⟩
    exact ⟨⟨y, ⟨hyX, fun hyR => disjoint_left.1 hR hyR hyB⟩, hfix y hyB⟩, hyB⟩

/-- The part outside a set `B` of fixed points of the image of a set under an injective map is
the image of the part of the set outside `B`. -/
theorem image_diff_diff_eq_of_injective (hΦ : Injective Φ) (hfix : ∀ x ∈ B, Φ x = x)
    (X : Set α) : Φ '' (X \ R) \ B = Φ '' ((X \ B) \ R) := by
  ext y
  constructor
  · rintro ⟨⟨x, ⟨hxX, hxR⟩, rfl⟩, hyB⟩
    exact ⟨x, ⟨⟨hxX, fun hxB => hyB (by rw [hfix x hxB]; exact hxB)⟩, hxR⟩, rfl⟩
  · rintro ⟨x, ⟨⟨hxX, hxB⟩, hxR⟩, rfl⟩
    refine ⟨⟨x, ⟨hxX, hxR⟩, rfl⟩, fun hyB => hxB ?_⟩
    have hx : Φ x = x := hΦ (hfix _ hyB)
    rw [hx] at hyB
    exact hyB

end Image

section Strip

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M} {ρ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {B : Set M}

/-- A ribbon of a standard picture which is a lengthwise piece of a closed band is a lengthwise
piece of the band of every family which agrees with the given one at the parameters whose
points lie in a set containing the ribbon. -/
theorem IsCrossStrip.of_eq_of_mem {n : ℕ} {b b' : Fin n → ℝ × ℝ → M} (h : IsCrossStrip b φ ρ)
    (hρ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, φ (ρ p) ∈ B)
    (hb : ∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1, b i (s, t) ∈ B → b' i (s, t) = b i (s, t)) :
    IsCrossStrip b' φ ρ := by
  obtain ⟨i, t₀, c, e, hc, he, h⟩ := h
  refine ⟨i, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  have hes : e * s ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  rw [hb i _ _ hes (by rw [h t ht s hs]; exact hρ (t, s) ⟨ht, hs⟩)]
  exact h t ht s hs

/-- A ribbon of a standard picture which is a lengthwise piece of a band with ends is a
lengthwise piece of the band of every family which agrees with the given one at the parameters
whose points lie in a set containing the ribbon. -/
theorem IsArcCrossStrip.of_eq_of_mem {m : ℕ} {a a' : Fin m → ℝ × ℝ → M}
    (h : IsArcCrossStrip a φ ρ)
    (hρ : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, φ (ρ p) ∈ B)
    (ha : ∀ j, ∀ p ∈ bandRect, a j p ∈ B → a' j p = a j p) : IsArcCrossStrip a' φ ρ := by
  obtain ⟨j, t₀, c, e, hc, he, h⟩ := h
  refine ⟨j, t₀, c, e, hc, he, fun t ht s hs => ?_⟩
  obtain ⟨h0, h1, heq⟩ := h t ht s hs
  have hes : e * s ∈ Icc (-1 : ℝ) 1 :=
    abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs)
  refine ⟨h0, h1, ?_⟩
  rw [ha j _ ⟨⟨h0, h1⟩, hes⟩ (by rw [heq]; exact hρ (t, s) ⟨ht, hs⟩)]
  exact heq

end Strip

namespace StatedTangle

open KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- **A skein triple under a map which fixes its ball.**  Let three systems of bands form the
picture of a skein triple in the ball `φ`, off the wall over `W`, the two ribbons of the
crossing being lengthwise pieces of bands of the first one.  Let `Φ` be an injective map which
fixes the points of the ball and `R` a set which does not meet the ball.  Then parametrisations
of tangles which sweep the images under `Φ` of the three systems without `R`, with the same
ends, the first of which crosses the wall vertically and agrees with the given one at the
parameters of the points of the ball, give a skein triple off the wall. -/
theorem isSkeinTripleOff_ofParam_of_image {o : Manifold.Orientation I S} {W X : Set S}
    {L : Type*} {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφW : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' W)) {n m : Fin 3 → ℕ}
    {c c' : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a a' : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    {σ : ∀ k, Fin (m k) → Bool → L}
    (hover : IsCrossStrip (c 0) φ overRibbon ∨ IsArcCrossStrip (a 0) φ overRibbon)
    (hunder : IsCrossStrip (c 0) φ underRibbon ∨ IsArcCrossStrip (a 0) φ underRibbon)
    (hp : bandSystemSet (c 0) (a 0) ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hA : bandSystemSet (c 1) (a 1) ∩ φ '' standardBall =
      φ '' (ribbonASmoothing ∩ standardBall))
    (hB : bandSystemSet (c 2) (a 2) ∩ φ '' standardBall =
      φ '' (ribbonBSmoothing ∩ standardBall))
    (houtA : bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c 1) (a 1) \ φ '' standardBall)
    (houtB : bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c 2) (a 2) \ φ '' standardBall)
    (heA : bandEnds (a 0) (σ 0) = bandEnds (a 1) (σ 1))
    (heB : bandEnds (a 0) (σ 0) = bandEnds (a 2) (σ 2)) {Φ : S × ℝ → S × ℝ}
    {R : Set (S × ℝ)} (hΦ : Injective Φ) (hfix : ∀ x ∈ φ '' standardBall, Φ x = x)
    (hR : Disjoint R (φ '' standardBall)) (hc' : ∀ k, IsTangleParam I X (c' k) (a' k))
    (hvc : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (c' 0 i p).1 ∈ W →
      IsVerticalCrossing I W (c' 0 i) p)
    (hva : ∀ j, ∀ p ∈ bandRect, (a' 0 j p).1 ∈ W → IsVerticalCrossing I W (a' 0 j) p)
    (hends : ∀ k, bandEnds (a' k) (σ k) = bandEnds (a k) (σ k))
    (hset : ∀ k, bandSystemSet (c' k) (a' k) = Φ '' (bandSystemSet (c k) (a k) \ R))
    (hcB : ∀ i s, ∀ t ∈ Icc (-1 : ℝ) 1, c 0 i (s, t) ∈ φ '' standardBall →
      c' 0 i (s, t) = c 0 i (s, t))
    (haB : ∀ j, ∀ p ∈ bandRect, a 0 j p ∈ φ '' standardBall → a' 0 j p = a 0 j p) :
    IsSkeinTripleOff o W (ofParam (hc' 0) (σ 0)) (ofParam (hc' 1) (σ 1))
      (ofParam (hc' 2) (σ 2)) := by
  have hover' : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, φ (overRibbon p) ∈ φ '' standardBall :=
    fun p hp => mem_image_of_mem φ (overRibbon_mem_standardBall hp)
  have hunder' : ∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      φ (underRibbon p) ∈ φ '' standardBall :=
    fun p hp => mem_image_of_mem φ (underRibbon_mem_standardBall hp)
  refine ⟨φ, hφ, hφW, ⟨n 0, m 0, c' 0, a' 0, hc' 0, rfl, hvc, hva, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hover.imp (fun h => h.of_eq_of_mem hover' hcB) fun h => h.of_eq_of_mem hover' haB
  · exact hunder.imp (fun h => h.of_eq_of_mem hunder' hcB) fun h => h.of_eq_of_mem hunder' haB
  · show bandSystemSet (c' 0) (a' 0) ∩ φ '' standardBall = _
    rw [hset 0, image_diff_inter_eq_of_injective hΦ hfix hR, hp]
  · show bandSystemSet (c' 1) (a' 1) ∩ φ '' standardBall = _
    rw [hset 1, image_diff_inter_eq_of_injective hΦ hfix hR, hA]
  · show bandSystemSet (c' 2) (a' 2) ∩ φ '' standardBall = _
    rw [hset 2, image_diff_inter_eq_of_injective hΦ hfix hR, hB]
  · show bandSystemSet (c' 0) (a' 0) \ φ '' standardBall =
      bandSystemSet (c' 1) (a' 1) \ φ '' standardBall
    rw [hset 0, hset 1, image_diff_diff_eq_of_injective hΦ hfix,
      image_diff_diff_eq_of_injective hΦ hfix, houtA]
  · show bandSystemSet (c' 0) (a' 0) \ φ '' standardBall =
      bandSystemSet (c' 2) (a' 2) \ φ '' standardBall
    rw [hset 0, hset 2, image_diff_diff_eq_of_injective hΦ hfix,
      image_diff_diff_eq_of_injective hΦ hfix, houtB]
  · show bandEnds (a' 0) (σ 0) = bandEnds (a' 1) (σ 1)
    rw [hends 0, hends 1, heA]
  · show bandEnds (a' 0) (σ 0) = bandEnds (a' 2) (σ 2)
    rw [hends 0, hends 2, heB]

/-- **Vertical position of a skein triple relative to its ball.**  Let three parametrisations
of boundary tangles form the picture of a skein triple in the ball `φ`, off the wall over `W`,
the two ribbons of the crossing being lengthwise pieces of bands of the first one.  If the ball
contains every transversal of the bands which it meets, and the three parametrisations run
along each other at the parameters whose core point is outside the ball and not over the
boundary, then the three tangles are isotopic to the members of a skein triple off the wall
which are transverse to the wall. -/
theorem exists_isSkeinTripleOff_of_runsAlong [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
    (hφ : IsOrientedBall (thickenedOrientation o) φ)
    (hφW : Disjoint (φ '' standardBall) (Prod.fst ⁻¹' W)) {n m : Fin 3 → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → S × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → S × ℝ}
    (σ : ∀ k, Fin (m k) → Bool → ℤˣ) (hc : ∀ k, IsTangleParam I (I.boundary S) (c k) (a k))
    (hover : IsCrossStrip (c 0) φ overRibbon ∨ IsArcCrossStrip (a 0) φ overRibbon)
    (hunder : IsCrossStrip (c 0) φ underRibbon ∨ IsArcCrossStrip (a 0) φ underRibbon)
    (hp : bandSystemSet (c 0) (a 0) ∩ φ '' standardBall = φ '' (ribbonCrossing ∩ standardBall))
    (hA : bandSystemSet (c 1) (a 1) ∩ φ '' standardBall =
      φ '' (ribbonASmoothing ∩ standardBall))
    (hB : bandSystemSet (c 2) (a 2) ∩ φ '' standardBall =
      φ '' (ribbonBSmoothing ∩ standardBall))
    (houtA : bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c 1) (a 1) \ φ '' standardBall)
    (houtB : bandSystemSet (c 0) (a 0) \ φ '' standardBall =
      bandSystemSet (c 2) (a 2) \ φ '' standardBall)
    (heA : bandEnds (a 0) (σ 0) = bandEnds (a 1) (σ 1))
    (heB : bandEnds (a 0) (σ 0) = bandEnds (a 2) (σ 2))
    (hball : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t ∈ Icc (-1 : ℝ) 1,
      Sum.elim (c k) (a k) x (s, t) ∈ φ '' standardBall →
      ∀ t' ∈ Icc (-1 : ℝ) 1, Sum.elim (c k) (a k) x (s, t') ∈ φ '' standardBall)
    (hrun : ∀ k l x, ∀ s ∈ coreDom (n := n k) (m := m k) x,
      core (c k) (a k) x s ∉ φ '' standardBall →
      (core (c k) (a k) x s).1 ∉ I.boundary S → RunsAlongAt (c k) (a k) (c l) (a l) x s) :
    ∃ Tp' TA' TB' : StatedSurfaceTangle I S, IsSkeinTripleOff o W Tp' TA' TB' ∧
      (ofParam (hc 0) (σ 0)).IsotopicB Tp' ∧ (ofParam (hc 1) (σ 1)).IsotopicB TA' ∧
      (ofParam (hc 2) (σ 2)).IsotopicB TB' ∧
      Tp'.IsWallTransverse W ∧ TA'.IsWallTransverse W ∧ TB'.IsWallTransverse W := by
  -- the ball is closed, and its shadow is closed and off the wall
  have hBc : IsCompact (φ '' standardBall) := isCompact_standardBall.image hφ.1.continuous
  have hQ : IsClosed (Prod.fst '' (φ '' standardBall) : Set S) :=
    (hBc.image continuous_fst).isClosed
  have hQW : Disjoint (Prod.fst '' (φ '' standardBall) : Set S) W := by
    rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hyW
    exact disjoint_left.1 hφW hy hyW
  -- vertical position at the wall, relative to the ball
  obtain ⟨Φ, R, c', a', hΦ, hfix, hR, hpipe⟩ := exists_isWallVertical_of_runsAlong hE o hW hc hQ
    hQW hBc.isClosed (fun y hy => mem_image_of_mem Prod.fst hy) hball hrun
  choose h' hv hiso hends hset hcB haB using hpipe
  exact ⟨ofParam (h' 0) (σ 0), ofParam (h' 1) (σ 1), ofParam (h' 2) (σ 2),
    isSkeinTripleOff_ofParam_of_image hφ hφW hover hunder hp hA hB houtA houtB heA heB hΦ
      (fun x hx => hfix x (Or.inl (mem_image_of_mem Prod.fst hx))) hR h' (hv 0).1 (hv 0).2.1
      (fun k => hends k (σ k)) hset (hcB 0) (haB 0),
    hiso 0 (σ 0), hiso 1 (σ 1), hiso 2 (σ 2), (hv 0).isWallTransverse (h' 0) (σ 0),
    (hv 1).isWallTransverse (h' 1) (σ 1), (hv 2).isWallTransverse (h' 2) (σ 2)⟩

/-- **Skein triples off the wall.**  The members of a skein triple of stated tangles are isotopic to
the members of a skein triple whose ball does not meet the wall over the wall curve `W` and
whose members are transverse to the wall. -/
theorem exists_isSkeinTripleOff [T2Space S] [SecondCountableTopology S]
    (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I S) {W : Set S}
    (hW : IsWallCurve I W) {Tp TA TB : StatedSurfaceTangle I S} (h : IsSkeinTriple o Tp TA TB) :
    ∃ Tp' TA' TB' : StatedSurfaceTangle I S, IsSkeinTripleOff o W Tp' TA' TB' ∧
      Tp.IsotopicB Tp' ∧ TA.IsotopicB TA' ∧ TB.IsotopicB TB' ∧
      Tp'.IsWallTransverse W ∧ TA'.IsWallTransverse W ∧ TB'.IsWallTransverse W := by
  -- the ball is moved off the wall
  obtain ⟨Tp₁, TA₁, TB₁, φ, hφ, hφW, hpar, hp, hA, hB, houtA, houtB, heA, heB, hip, hiA, hiB⟩ :=
    h.exists_isotopicB_ball_off_wall o hW
  -- parametrisations of the three members which run along each other outside the ball
  obtain ⟨n, m, c, a, σ, hc, rfl, rfl, rfl, hover, hunder, hball, hrun⟩ :=
    exists_param_runsAlong_of_isSkeinTriple hφ hpar hp hA hB houtA houtB heA heB
  -- vertical position at the wall, relative to the ball
  obtain ⟨Tp', TA', TB', hoff, h0, h1, h2, ht⟩ := exists_isSkeinTripleOff_of_runsAlong hE o hW
    hφ hφW σ hc hover hunder hp hA hB houtA houtB heA heB hball hrun
  exact ⟨Tp', TA', TB', hoff, hip.trans h0, hiA.trans h1, hiB.trans h2, ht⟩

end StatedTangle

end Skein
