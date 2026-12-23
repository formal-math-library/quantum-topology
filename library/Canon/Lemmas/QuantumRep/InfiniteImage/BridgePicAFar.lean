/-
Helper lemmas for the infinite image of the quantum representations: the far band of the picture
with the turn-backs of `out` and `inn` in the bridge arm, taken alone.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeFar
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePicA
import Canon.Lemmas.Skein.TubeRotation

/-!
# The far band of the picture with the turn-backs of `out` and `inn`

The three bands of the bridge triple `K` cross the bridge arm in the static triple of strips
`out`, `far`, `inn`.  When the strips `out` and `inn` are replaced by their turn-backs
(`Skein.TripleTwist.picA`), the resulting link falls into a loop, which lies in a ball, and the
band of `far`, whose strip is tilted over the zone `B` but otherwise unchanged.  This file
treats the second part: the framed link which is the part of the new link beyond the plane
`x = x₀ + ρ / 5` is the band of `far` with its strip tilted, it is joined to the third band of
`K` by the turn of a thin tube about the line of `far`, and so it has the class of the round
annulus `v₂`.

## Main results

* `Skein.TripleTwist.triPic_inter_le`, `Skein.TripleTwist.picA_inter_le`: the part of a picture
  of three strips, and of the picture with the turn-backs of `out` and `inn`, on the side of
  `far` of a line between the strips.
* `Surface.StandardModel.sheetChart_boxBend_colScale_apply_zero`: the first coordinate of the model
  chart of the bridge arm.
* `Surface.StandardModel.mk_far_picA`: the far band of the picture with the turn-backs of `out`
  and `inn` has the class of `v₂`.
-/

open Set Function QuantumRep.InfiniteImage
open Complex (I exp)
open scoped Manifold ContDiff

noncomputable section

namespace Skein.TripleTwist

open StripTube

variable {s w δ a τ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}

/-- The second coordinate of a point of a strip of half-width `w` is within `w` of the real
part of the centre line. -/
theorem abs_sub_re_le_of_mem_strip (hw : 0 ≤ w) {q₀ : ℝ → ℂ} {φ₀ : ℝ → ℝ}
    (hp : p ∈ StripTube.strip q₀ fun y => exp (φ₀ y * I) * w) : |p 1 - (q₀ (p 0)).re| ≤ w :=
  (Complex.abs_re_le_norm (cx p - q₀ (p 0))).trans (norm_cx_sub_le_of_mem hw hp)

/-- The part of a picture of three strips beyond a line `re = τ` of the cross-sections which
has the second strip on its far side and the other two on its near side: the second strip. -/
theorem triPic_inter_le {q : Fin 3 → ℝ → ℂ} {φ : Fin 3 → ℝ → ℝ} (hw : 0 ≤ w)
    (h0 : ∀ y, (q 0 y).re + w < τ) (h1 : ∀ y, τ ≤ (q 1 y).re - w)
    (h2 : ∀ y, (q 2 y).re + w < τ) :
    triPic w δ q φ ∩ {p | τ ≤ p 1} =
      (StripTube.strip (q 1) fun y => exp (φ 1 y * I) * w) ∩ slab (Icc (-δ) δ) := by
  ext p
  constructor
  · rintro ⟨hp, hτ⟩
    obtain ⟨hJ, k, hk⟩ := mem_triPic.1 hp
    have hk' := abs_le.1 (abs_sub_re_le_of_mem_strip hw hk)
    have hτ' : τ ≤ p 1 := hτ
    fin_cases k
    · exact absurd (h0 (p 0)) (by simp only [Fin.zero_eta] at hk'; linarith [hk'.2])
    · exact ⟨hk, hJ⟩
    · exact absurd (h2 (p 0)) (by simp only [Fin.reduceFinMk] at hk'; linarith [hk'.2])
  · rintro ⟨hk, hJ⟩
    have hk' := abs_le.1 (abs_sub_re_le_of_mem_strip hw hk)
    exact ⟨mem_triPic.2 ⟨hJ, 1, hk⟩, show τ ≤ p 1 by linarith [h1 (p 0), hk'.1]⟩

/-- The real parts of the static positions of the three strips. -/
theorem re_pos (s : ℝ) :
    (pos s 0).re = -(3 * s) ∧ (pos s 1).re = 3 * s ∧ (pos s 2).re = 0 := by
  simp [pos, outPos, farPos, innPos]

/-- The part of the static triple beyond a line between the strips `inn` and `far`: the strip
`far`. -/
theorem triPic_pos_inter_le (hw : 0 < w) (hτ : w < τ) (hτ' : τ ≤ 3 * s - w) :
    triPic w δ (fun k _ => pos s k) (fun _ _ => 0) ∩ {p | τ ≤ p 1} =
      (StripTube.strip (fun _ => farPos s) fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ) := by
  obtain ⟨e0, e1, e2⟩ := re_pos s
  rw [triPic_inter_le hw.le (τ := τ)]
  · have e : (fun _ : ℝ => exp (((0 : ℝ) : ℂ) * I) * (w : ℂ)) = fun _ => (w : ℂ) := by
      funext y
      simp
    rw [e]
    rfl
  · intro y
    rw [e0]
    linarith
  · intro y
    rw [e1]
    linarith
  · intro y
    rw [e2]
    linarith

/-- The part of the picture with the turn-backs of `out` and `inn` beyond a line between the
strips `inn` and `far`: the strip `far`, its band tilted over the zone `B`. -/
theorem picA_inter_le (hw : 0 < w) (hws : 32 * w ≤ s) (hτ : w < τ)
    (hτ' : τ ≤ 3 * s - w) :
    picA s w a δ ∩ {p | τ ≤ p 1} =
      (StripTube.strip (fun _ => farPos s) fun y => exp (pairAngle a 1 1 0 0 1 y * I) * w) ∩
        slab (Icc (-δ) δ) := by
  obtain ⟨e0, e1, e2⟩ := re_pos s
  have h0 : ∀ y, (pairPos s 0 0 0 y).re + w < τ := fun y => by
    rw [pairPos_zero, e0]
    linarith
  have h1 : ∀ y, τ ≤ (pairPos s 0 0 1 y).re - w := fun y => by
    rw [pairPos_zero, e1]
    linarith
  have h2 : ∀ y, (pairPos s 0 0 2 y).re + w < τ := fun y => by
    rw [pairPos_zero, e2]
    linarith
  have key := triPic_inter_le (δ := δ) (φ := pairAngle a 1 1 0 0) hw.le h0 h1 h2
  ext p
  constructor
  · rintro ⟨hp | hp, hτp⟩
    · have h := key.subset ⟨hp.1, hτp⟩
      exact ⟨mem_strip_of_eq (pairPos_zero s 1 (p 0)) rfl h.1, h.2⟩
    · obtain ⟨⟨r, hr, hpr⟩, -, -⟩ := mem_aff_image_turnBacks (y₀ := -(a / 2)) (z₀ := midA s)
        (ε := exp (tilt * I)) (by linarith : 0 < 2 * w) le_rfl
        (by linarith : 9 * (2 * w) ≤ 5 * s / 2) hp
      have h3 : p 1 = -(3 * s) / 2 + 3 / 5 * r := by
        have h := congrArg Complex.re hpr
        rw [exp_tilt] at h
        simpa [midA, cx] using h
      have hr' := abs_le.1 hr
      have hτp' : τ ≤ p 1 := hτp
      exfalso
      linarith [hr'.2]
  · rintro ⟨hk, hJ⟩
    have hk1 : p ∈ StripTube.strip (pairPos s 0 0 1)
        fun y => exp (pairAngle a 1 1 0 0 1 y * I) * w :=
      mem_strip_of_eq (pairPos_zero s 1 (p 0)).symm rfl hk
    have hmem := key.superset ⟨hk1, hJ⟩
    refine ⟨Or.inl ⟨hmem.1, fun hT => ?_⟩, hmem.2⟩
    have h3 := norm_cx_sub_le_of_mem hw.le hk
    have h4 := le_norm_farPos_sub_midA s
    have h5 := norm_sub_le_norm_sub_add_norm_sub (farPos s) (cx p) (midA s)
    rw [norm_sub_rev (farPos s) (cx p)] at h5
    have h6 : ‖cx p - midA s‖ ≤ 7 * s / 2 := hT.2
    linarith

end Skein.TripleTwist

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.StripTube Skein.TripleTwist

variable {g : ℕ} {ε : ℝ}

/-- The first coordinate of a point of a sheet with the columns rescaled and the central box
bent is the first coordinate of the point of the plane below it. -/
theorem sheetChart_boxBend_colScale_apply_zero (g : ℕ) (κ u : ℝ) (f : ℝ → ℝ) (u' : ℝ) (z : ℂ)
    (ℓ : ℝ) : sheetChart g (boxBend g κ u (colScale f u' (z, ℓ))) 0 = z.re := by
  have h : planeProj (sheetChart g (boxBend g κ u (colScale f u' (z, ℓ)))) =
      (colScale f u' (z, ℓ)).1 := by
    rw [sheetChart, planeProj_sheet, boxBend_fst]
  have h' := congrArg Complex.re h
  exact h'

/-- **The bands `out` and `inn` lie before the plane.**  The points of the star-shaped annuli of
the two bands about the hole `0` lie less than `16ρ/5` from the centre of the hole `0`, measured
along the real axis. -/
theorem re_lt_of_mem_loop (hg : 0 < g) {w : ℝ} (hw : 0 ≤ w) (hw' : w < 1 / 5 * holeRadius g)
    {i : Fin 3} (hi : i ≠ 2) {z : ℂ}
    (hz : z ∈ starAnnulus (tripleCentre g i)
      (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
      (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i))) :
    z.re < sideCentre g 1 + 16 / 5 * holeRadius g := by
  have hρ := holeRadius_pos hg
  obtain ⟨σ, r, h1, h2, rfl⟩ := hz
  fin_cases i
  · have h1' : bulge 1 (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w) σ ≤ r := h1
    have h2' : r ≤ bulge 1 (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w) σ := h2
    have hr0 : 0 ≤ r :=
      le_trans (by positivity) ((le_bulge abs_one (by positivity) (by linarith) σ).trans h1')
    have h3 := side_mul_re_sub_le (g := g) abs_one
      (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g)
      (by linarith : 7 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g + w) hr0 h2'
    have h4 : tripleCentre g ⟨0, by norm_num⟩ = (sideCentre g 1 : ℂ) := rfl
    rw [h4]
    linarith
  · have h1' : bulge 1 (8 / 5 * holeRadius g) (3 * holeRadius g - w) σ ≤ r := h1
    have h2' : r ≤ bulge 1 (9 / 5 * holeRadius g) (3 * holeRadius g + w) σ := h2
    have hr0 : 0 ≤ r :=
      le_trans (by positivity) ((le_bulge abs_one (by positivity) (by linarith) σ).trans h1')
    have h3 := side_mul_re_sub_le (g := g) abs_one
      (by positivity : (0 : ℝ) ≤ 9 / 5 * holeRadius g)
      (by linarith : 9 / 5 * holeRadius g ≤ 3 * holeRadius g + w) hr0 h2'
    have h4 : tripleCentre g ⟨1, by norm_num⟩ = (sideCentre g 1 : ℂ) := rfl
    rw [h4]
    linarith
  · exact absurd rfl hi

/-- **The far band of the picture with the turn-backs of `out` and `inn` is `v₂`.**  Let `K` be
the framed link of the three bands `β` across the bridge, which shows the static triple of
strips in the model cylinder, and let `S` be a framed link which is the part beyond the plane at
the distance `16ρ/5` from the centre of the hole `0` of the set which is `K` outside the image
of the model cylinder and the picture with the turn-backs of `out` and `inn` inside.  Then `S`
has the class of the round annulus `v₂` about the hole `1` in the skein module of the
neighbourhood: it is the band of `far` with its strip tilted over the zone `B`, and the turn of
a thin tube about the line of `far` makes the strip straight again. -/
theorem mk_far_picA (hg : 2 ≤ g) (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ a : ℝ} (hw : 0 < w) (hws : 32 * w ≤ 1 / (20 * g)) (ha : 0 < a) (haδ : a < δ)
    (hδ' : δ ≤ 1 / (10 * g))
    {K S N : FramedLink (𝓡 3) (handleNbhd hg ε)} {β : Fin 3 → ℝ × ℝ → handleNbhd hg ε}
    (hβ : IsBandFamily (𝓡 3) β)
    (hK : (K : Set (handleNbhd hg ε)) = bandSet β)
    (hplane : ∀ i, Subtype.val '' Skein.band β i =
      (fun z : ℂ => sheetChart g (boxBend g (1 / 2) 1
        (colScale (bridgeFactor g) 1 (z, tripleLevel g i)))) ''
        starAnnulus (tripleCentre g i)
          (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)))
    (hin : Subtype.val '' (K : Set (handleNbhd hg ε)) ∩
        bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g))) =
      bridgeModelChart g '' triPic w δ (fun k _ => pos (1 / (20 * g)) k) fun _ _ => 0)
    (hS : Subtype.val '' (S : Set (handleNbhd hg ε)) =
      ((Subtype.val '' (K : Set (handleNbhd hg ε)) \
          bridgeModelChart g '' cyl (Icc (-δ) δ) (16 * (1 / (20 * g)))) ∪
        bridgeModelChart g '' picA (1 / (20 * g)) w a δ) ∩
        {q | sideCentre g 1 + 16 / 5 * holeRadius g ≤ q 0})
    (hN : Subtype.val '' (N : Set (handleNbhd hg ε)) =
      sheet g 1 '' holeAnnulus g 1 (6 / 5) (7 / 5)) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε)) R A S =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens (handleNbhd hg ε))
        R A N := by
  classical
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  have hg2 : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hρ := holeRadius_pos hg0
  have hρg : holeRadius g = 1 / (3 * (g : ℝ)) := rfl
  set s : ℝ := 1 / (20 * g) with hsdef
  have es : s = 3 / 20 * holeRadius g := by rw [hsdef, hρg]; field_simp
  have hs0 : 0 < s := by positivity
  have hs1 : 16 * s ≤ 1 := by
    rw [hsdef, mul_one_div, div_le_one (by positivity)]
    linarith
  have e5 : 1 / (5 * (g : ℝ)) = 4 * s := by rw [hsdef]; field_simp; norm_num
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    rw [e]
    linarith
  set Z := twistBall (1 / (9 * (g : ℝ))) (4 + ε) with hZdef
  set C := cyl (Icc (-δ) δ) (16 * s) with hCdef
  set P := triPic w δ (fun k _ => pos s k) (fun _ _ => 0) with hPdef
  set B₂ : Set (EuclideanSpace ℝ (Fin 3)) := Subtype.val '' Skein.band β 2 with hB₂def
  have hT : sideCentre g 1 + 16 / 5 * holeRadius g = neckCentre g + 4 / 3 * s := by
    rw [es]
    unfold sideCentre
    ring
  rw [hT] at hS
  -- the chart
  have hCZ : C ⊆ Z := by
    rw [hCdef, cyl_Icc_eq_cylinder δ (by positivity)]
    exact cylinder_subset_twistBall_of_le_one hg hε hδ' (by positivity) hs1
  have hχi : InjOn (bridgeModelChart g) Z := injOn_bridgeModelChart hg hε hε'
  have hχ0 : ∀ p : EuclideanSpace ℝ (Fin 3), p 0 ∈ Icc (-δ) δ → |p 1| ≤ 3 * s + w →
      bridgeModelChart g p 0 = neckCentre g + p 1 := fun p h0 h1 =>
    congrArg Complex.re (planeProj_bridgeModelChart hg ((abs_le.2 h0).trans hδ')
      (by rw [e5]; linarith))
  -- the sides of the plane
  have hfar : ∀ q ∈ B₂, neckCentre g + 4 / 3 * s ≤ q 0 := by
    intro q hq
    rw [hB₂def, hplane 2] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [sheetChart_boxBend_colScale_apply_zero, ← hT]
    exact le_re_of_mem_far hg0 hw.le (by linarith) hz
  have hloop : ∀ i : Fin 3, i ≠ 2 → ∀ q ∈ Subtype.val '' Skein.band β i,
      q 0 < neckCentre g + 4 / 3 * s := by
    intro i hi q hq
    rw [hplane i] at hq
    obtain ⟨z, hz, rfl⟩ := hq
    rw [sheetChart_boxBend_colScale_apply_zero, ← hT]
    exact re_lt_of_mem_loop hg0 hw.le (by linarith) hi hz
  have hKU : Subtype.val '' (K : Set (handleNbhd hg ε)) = ⋃ i, Subtype.val '' Skein.band β i := by
    rw [hK, bandSet_eq_iUnion, image_iUnion]
  have hB₂K : B₂ ⊆ Subtype.val '' (K : Set (handleNbhd hg ε)) := by
    rw [hKU]
    exact subset_iUnion (fun i => Subtype.val '' Skein.band β i) 2
  have hKfar : ∀ q ∈ Subtype.val '' (K : Set (handleNbhd hg ε)),
      neckCentre g + 4 / 3 * s ≤ q 0 → q ∈ B₂ := by
    intro q hq hqT
    rw [hKU, mem_iUnion] at hq
    obtain ⟨i, hi⟩ := hq
    by_cases h2 : i = 2
    · subst h2
      exact hi
    · exact absurd hqT (not_le.2 (hloop i h2 q hi))
  -- the two pictures beyond the plane
  set F₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (StripTube.strip (fun _ => farPos s) fun _ => (w : ℂ)) ∩ slab (Icc (-δ) δ) with hF₀def
  set F : Set (EuclideanSpace ℝ (Fin 3)) :=
    (StripTube.strip (fun _ => farPos s) fun y => exp (pairAngle a 1 1 0 0 1 y * I) * w) ∩
      slab (Icc (-δ) δ) with hFdef
  have hPF : P ∩ {p | 4 / 3 * s ≤ p 1} = F₀ :=
    triPic_pos_inter_le hw (by linarith) (by linarith)
  have hAF : picA s w a δ ∩ {p | 4 / 3 * s ≤ p 1} = F :=
    picA_inter_le hw hws (by linarith) (by linarith)
  have hP1 : ∀ p ∈ P, p 0 ∈ Icc (-δ) δ ∧ |p 1| ≤ 3 * s + w := by
    intro p hp
    obtain ⟨hJ, k, hk⟩ := mem_triPic.1 hp
    have h1 := abs_le.1 (abs_sub_re_le_of_mem_strip hw.le hk)
    obtain ⟨e0, e1, e2⟩ := re_pos s
    refine ⟨hJ, abs_le.2 ?_⟩
    fin_cases k
    · simp only [Fin.zero_eta, e0] at h1
      constructor <;> linarith [h1.1, h1.2]
    · simp only [Fin.mk_one, e1] at h1
      constructor <;> linarith [h1.1, h1.2]
    · simp only [Fin.reduceFinMk, e2] at h1
      constructor <;> linarith [h1.1, h1.2]
  have hA1 : ∀ p ∈ picA s w a δ, p 0 ∈ Icc (-δ) δ ∧ |p 1| ≤ 3 * s + w := by
    intro p hp
    refine ⟨(picA_subset_cyl hs0 hw hws ha.le haδ.le hp).1, abs_le.2 ?_⟩
    rcases picA_cases hs0 hw hws ha hp with ⟨h, h'⟩ | ⟨-, h, h'⟩
    · constructor <;> linarith
    · constructor <;> linarith
  have hPC : P ⊆ C :=
    triPic_subset_cyl hw.le (by linarith) fun k y => (norm_pos_le hs0.le k).trans (by linarith)
  have hF₀P : F₀ ⊆ P := fun p hp => (hPF.superset hp).1
  -- the link `S` as a set
  have hSset : Subtype.val '' (S : Set (handleNbhd hg ε)) =
      (B₂ \ bridgeModelChart g '' C) ∪ bridgeModelChart g '' F := by
    rw [hS]
    ext q
    constructor
    · rintro ⟨⟨hqK, hqC⟩ | ⟨p, hp, rfl⟩, hqT⟩
      · exact Or.inl ⟨hKfar q hqK hqT, hqC⟩
      · have hqT' : neckCentre g + 4 / 3 * s ≤ bridgeModelChart g p 0 := hqT
        rw [hχ0 p (hA1 p hp).1 (hA1 p hp).2] at hqT'
        exact Or.inr ⟨p, hAF.subset ⟨hp, by show 4 / 3 * s ≤ p 1; linarith⟩, rfl⟩
    · rintro (⟨hq, hqC⟩ | ⟨p, hp, rfl⟩)
      · exact ⟨Or.inl ⟨hB₂K hq, hqC⟩, hfar q hq⟩
      · obtain ⟨hpA, hpT⟩ := hAF.superset hp
        have hpT' : 4 / 3 * s ≤ p 1 := hpT
        refine ⟨Or.inr ⟨p, hpA, rfl⟩, ?_⟩
        show neckCentre g + 4 / 3 * s ≤ bridgeModelChart g p 0
        rw [hχ0 p (hA1 p hpA).1 (hA1 p hpA).2]
        linarith
  -- the band of `far` in the cylinder
  have hB₂C : ∀ p ∈ C, (bridgeModelChart g p ∈ B₂ ↔ p ∈ F₀) := by
    intro p hpC
    constructor
    · intro hq
      have hqP : bridgeModelChart g p ∈ bridgeModelChart g '' P := by
        rw [← hin]
        exact ⟨hB₂K hq, p, hpC, rfl⟩
      obtain ⟨p', hp', e⟩ := hqP
      have hpp : p' = p := hχi (hCZ (hPC hp')) (hCZ hpC) e
      rw [hpp] at hp'
      have hqT := hfar _ hq
      rw [hχ0 p (hP1 p hp').1 (hP1 p hp').2] at hqT
      exact hPF.subset ⟨hp', by show 4 / 3 * s ≤ p 1; linarith⟩
    · intro hp
      obtain ⟨hpP, hpT⟩ := hPF.superset hp
      have hpT' : 4 / 3 * s ≤ p 1 := hpT
      have hqK : bridgeModelChart g p ∈ Subtype.val '' (K : Set (handleNbhd hg ε)) := by
        have h : bridgeModelChart g p ∈ bridgeModelChart g '' P := ⟨p, hpP, rfl⟩
        rw [← hin] at h
        exact h.1
      refine hKfar _ hqK ?_
      rw [hχ0 p (hP1 p hpP).1 (hP1 p hpP).2]
      linarith
  -- the third band as a framed link
  have hσ : Injective fun _ : Fin 1 => (2 : Fin 3) := fun i j _ => Subsingleton.elim i j
  set S' : FramedLink (𝓡 3) (handleNbhd hg ε) :=
    ⟨bandSet fun _ : Fin 1 => β 2, 1, fun _ => β 2, hβ.reindex hσ, rfl⟩ with hS'def
  have hS'c : (S' : Set (handleNbhd hg ε)) = Skein.band β 2 := by
    show bandSet (fun _ : Fin 1 => β 2) = _
    rw [bandSet_eq_iUnion]
    exact iUnion_const (ι := Fin 1) (Skein.band β 2)
  have hS'v : Subtype.val '' (S' : Set (handleNbhd hg ε)) = B₂ := by rw [hS'c]
  have iso₁ : N.IsotopicB S' :=
    isotopicB_bridge_far hg hw hw100 (defect_nonpos_subset_handleSet hg hε) hN
      (hS'v.trans (hplane 2))
  -- the turn of the tube about the line of `far`
  have hφe : pairAngle a 1 1 0 0 1 = fun y => -(tilt * bumpB a y) := by
    funext y
    simp [pairAngle]
  have hφ : ContDiff ℝ ∞ (pairAngle a 1 1 0 0 1) := by
    rw [hφe]
    exact (contDiff_const.mul (contDiff_bumpB a)).neg
  have hφ0 : ∀ y, y ∉ Icc (-δ) δ → pairAngle a 1 1 0 0 1 y = 0 := by
    intro y hy
    rw [hφe]
    rcases le_or_gt y 0 with h | h
    · show -(tilt * bumpB a y) = 0
      rw [bumpB_of_le ha h, mul_zero, neg_zero]
    · have h' : a ≤ y := by
        by_contra hlt
        exact hy ⟨by linarith, by linarith⟩
      show -(tilt * bumpB a y) = 0
      rw [bumpB_of_ge ha h', mul_zero, neg_zero]
  have hstrip : tubeRot (farPos s) (pairAngle a 1 1 0 0 1) ''
      (StripTube.strip (fun _ => farPos s) fun _ => (w : ℂ)) =
      StripTube.strip (fun _ => farPos s) fun y => exp (pairAngle a 1 1 0 0 1 y * I) * w := by
    rw [tubeRot_image_strip]
    simp only [sub_self, mul_zero, add_zero]
  have hrot : tubeRot (farPos s) (pairAngle a 1 1 0 0 1) '' F₀ = F := by
    rw [hF₀def, hFdef, ← hstrip]
    ext p
    constructor
    · rintro ⟨p', ⟨hp', hJ⟩, rfl⟩
      exact ⟨⟨p', hp', rfl⟩, hJ⟩
    · rintro ⟨⟨p', hp', rfl⟩, hJ⟩
      exact ⟨p', ⟨hp', hJ⟩, rfl⟩
  set Y : Set (EuclideanSpace ℝ (Fin 3)) :=
    {p | p ∈ Z ∧ p ∉ C ∧ bridgeModelChart g p ∈ B₂} with hYdef
  have hX : ∀ p ∈ F₀, p 0 ∈ Icc (-δ) δ ∧ ‖cx p - farPos s‖ ≤ 2 * s := by
    rintro p ⟨⟨t, ht, htp⟩, hJ⟩
    refine ⟨hJ, ?_⟩
    rw [htp, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw]
    nlinarith [abs_nonneg t]
  have hY : ∀ p ∈ Y, p 0 ∈ Icc (-δ) δ → 13 * s ≤ ‖cx p - farPos s‖ := by
    rintro p ⟨-, hpC, -⟩ hJ
    have h1 : 16 * s < ‖cx p‖ := by
      by_contra hle
      exact hpC ⟨hJ, not_lt.1 hle⟩
    have h2 := norm_sub_norm_le (cx p) (farPos s)
    rw [norm_farPos hs0.le] at h2
    linarith
  have hL : Subtype.val '' (S' : Set (handleNbhd hg ε)) ∩ bridgeModelChart g '' Z =
      bridgeModelChart g '' (Y ∪ F₀) := by
    rw [hS'v]
    ext q
    constructor
    · rintro ⟨hq, p, hpZ, rfl⟩
      by_cases hpC : p ∈ C
      · exact ⟨p, Or.inr ((hB₂C p hpC).1 hq), rfl⟩
      · exact ⟨p, Or.inl ⟨hpZ, hpC, hq⟩, rfl⟩
    · rintro ⟨p, ⟨hpZ, hpC, hq⟩ | hp, rfl⟩
      · exact ⟨hq, p, hpZ, rfl⟩
      · exact ⟨(hB₂C p (hPC (hF₀P hp))).2 hp, p, hCZ (hPC (hF₀P hp)), rfl⟩
  have hL' : Subtype.val '' (S : Set (handleNbhd hg ε)) =
      (Subtype.val '' (S' : Set (handleNbhd hg ε)) \ bridgeModelChart g '' Z) ∪
        bridgeModelChart g '' (Y ∪ tubeRot (farPos s) (pairAngle a 1 1 0 0 1) '' F₀) := by
    rw [hS'v, hrot, hSset]
    ext q
    constructor
    · rintro (⟨hq, hqC⟩ | ⟨p, hp, rfl⟩)
      · by_cases hqZ : q ∈ bridgeModelChart g '' Z
        · obtain ⟨p, hpZ, rfl⟩ := hqZ
          exact Or.inr ⟨p, Or.inl ⟨hpZ, fun hpC => hqC ⟨p, hpC, rfl⟩, hq⟩, rfl⟩
        · exact Or.inl ⟨hq, hqZ⟩
      · exact Or.inr ⟨p, Or.inr hp, rfl⟩
    · rintro (⟨hq, hqZ⟩ | ⟨p, ⟨hpZ, hpC, hq⟩ | hp, rfl⟩)
      · exact Or.inl ⟨hq, fun ⟨p, hpC, e⟩ => hqZ ⟨p, hCZ hpC, e⟩⟩
      · refine Or.inl ⟨hq, ?_⟩
        rintro ⟨p', hp'C, e⟩
        exact hpC (hχi (hCZ hp'C) hpZ e ▸ hp'C)
      · exact Or.inr ⟨p, hp, rfl⟩
  have iso₂ : S'.BandIsotopic S :=
    bandIsotopic_tubeRot_opens (handleNbhd hg ε) (isOpen_twistBall _ _)
      (contDiffOn_bridgeModelChart hg hε hε') (mapsTo_bridgeModelChart hg hε hε')
      (fun p hp => det_fderiv_bridgeModelChart_pos hg hε hε' hp) hχi
      (by linarith : -δ ≤ δ) hCZ (by positivity : (0 : ℝ) < 2 * s)
      (by linarith : 2 * s < 13 * s)
      (by rw [norm_farPos hs0.le]; linarith : ‖farPos s‖ + 13 * s ≤ 16 * s) hφ hφ0 hX
      (fun p hp => hp.1) hY hL hL'
  exact (SkeinModule.mk_eq_of_isotopic _ R A iso₂.isotopic).symm.trans
    (SkeinModule.mk_eq_of_isotopic _ R A iso₁).symm

end Surface.StandardModel
