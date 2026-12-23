/-
Helper lemmas for the infinite image of the quantum representations: where the middle curves of
the three bands across the bridge are, in the model chart of the bridge arm and in a tube chart
round the hole `0`.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgePair
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTriplePicture
import Canon.Lemmas.QuantumRep.InfiniteImage.BridgeTube

/-!
# The middle curves of the three bands across the bridge

The three bands across the bridge of the standard handlebody
(`Surface.StandardModel.exists_isTripleSetting_bridge`) are the strands `out`, `inn` and `far`
of the full twist of three strands.  The retraction of the finger of the third link of the
bridge moves middle curves of bands in charts, and this file says where the middle curves of
the three bands are in the two charts it uses.

## Main statements

* `Surface.StandardModel.exists_core_eq_chart_farPos`: in the model chart of the bridge arm the
  line of the strand `far` consists of points of the middle curve of the third band.
* `Surface.StandardModel.core_mem_tube_lines`: a point of a tube chart round the hole `0` which
  is a point of a middle curve of one of the three bands lies on one of the two lines of the
  chart which are the middle curves of the first and of the second band.
-/

open Set Function QuantumRep.InfiniteImage
open scoped Manifold ContDiff

noncomputable section

namespace Surface.StandardModel

open Skein Skein.PlanarAnnuli Skein.CircleBand Skein.TripleTwist Skein.StripTube

variable {g : ℕ} {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {β : Fin 3 → ℝ × ℝ → U}

/-- **The line of the strand `far` is the middle curve of the third band.**  In a setting of the
full twist of three strands whose chart is the model chart of the bridge arm on the slab
`Surface.twistBall (1 / (9 g)) (4 + ε)` and whose bands sweep out the three bands of the bridge
triple, the image under the chart of every point of the line `far` at a height `|y| ≤ δ` is a
point of the middle curve of the third band. -/
theorem exists_core_eq_chart_farPos (hg : 2 ≤ g) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / (3 * g))
    {w δ : ℝ} (hδ' : δ ≤ 1 / (10 * g)) {c : EuclideanSpace ℝ (Fin 3) → U}
    {c' : U → EuclideanSpace ℝ (Fin 3)} {O : Set U}
    (hS : IsTripleSetting c c' (twistBall (1 / (9 * g)) (4 + ε)) O β (1 / (20 * g)) w δ)
    (hc : ∀ p ∈ twistBall (1 / (9 * g)) (4 + ε),
      (c p : EuclideanSpace ℝ (Fin 3)) = bridgeModelChart g p)
    (hplane : ∀ i, Subtype.val '' Skein.band β i = tripleBand g w i) {y : ℝ} (hy : |y| ≤ δ) :
    ∃ x, β 2 (x, 0) = c (pt y (farPos (1 / (20 * g)))) := by
  have hg0 : 0 < g := by omega
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg0
  set s : ℝ := 1 / (20 * g) with hsdef
  have hs0 : 0 < s := hS.s_pos
  have hw0 : 0 < w := hS.w_pos
  have hδ0 : 0 < δ := hS.δ_pos
  have hw100 : w ≤ 1 / (100 * (g : ℝ)) := by
    have e : (1 : ℝ) / (100 * g) = s / 5 := by rw [hsdef]; field_simp; norm_num
    have := hS.w_le
    rw [e]
    linarith
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  -- the point of the line lies in the domain of the chart
  have hmem : pt y (farPos s) ∈ cyl (Icc (-δ) δ) (16 * s) := by
    refine ⟨⟨hy1, hy2⟩, ?_⟩
    rw [cx_pt, norm_farPos hs0.le]
    linarith
  have hZ := hS.subset hmem
  have hrot : !₂[y, -(0 : ℝ), 3 * s] ∈ twistBall (1 / (9 * (g : ℝ))) (4 + ε) := by
    have h := rotAxis_mem_twistBall (Real.pi / 2) hZ
    rw [rotAxis_pi_div_two] at h
    have e : !₂[pt y (farPos s) 0, -pt y (farPos s) 2, pt y (farPos s) 1] =
        !₂[y, -(0 : ℝ), 3 * s] := by
      ext j
      fin_cases j <;> simp [pt, farPos]
    rwa [e] at h
  -- it is a point of the third band
  have hband : (c (pt y (farPos s)) : EuclideanSpace ℝ (Fin 3)) ∈ tripleBand g w 2 := by
    have e : (c (pt y (farPos s)) : EuclideanSpace ℝ (Fin 3)) =
        bridgeChartSymm g !₂[y, -(0 : ℝ), 3 * s] := by
      rw [hc _ hZ, bridgeModelChart_apply]
      congr 1
      ext j
      fin_cases j <;> simp [pt, farPos]
    rw [e]
    refine ((disjoint_tripleBand_and_mem_iff hg hε hε' hw0 hw100).2 2 _ hrot ?_).2 ⟨?_, ?_⟩
    · show |y| ≤ 1 / (10 * (g : ℝ))
      exact hy.trans hδ'
    · show -(0 : ℝ) = 0
      exact neg_zero
    · show |3 * s - 3 / (20 * (g : ℝ))| ≤ w
      have e3 : 3 * s - 3 / (20 * (g : ℝ)) = 0 := by rw [hsdef]; ring
      rw [e3, abs_zero]
      exact hw0.le
  rw [← hplane 2] at hband
  obtain ⟨_, ⟨⟨x, t⟩, ⟨-, ht⟩, rfl⟩, hxt⟩ := hband
  -- the window of the strand `far`
  obtain ⟨ι, α, κ, e, -, -, hwin⟩ := hS.window 1
  have hx₀ : (y + δ) / (2 * δ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) (by linarith)
    · rw [div_le_one (by linarith)]
      linarith
  have h1 := hwin _ hx₀ 0 ⟨by norm_num, by norm_num⟩
  have e1 : -δ + (δ - -δ) * ((y + δ) / (2 * δ)) = y := by
    field_simp
    ring
  rw [e1, mul_zero] at h1
  have e2 : pos s 1 + ((0 : ℝ) : ℂ) * (w : ℂ) = farPos s := by
    rw [Complex.ofReal_zero, zero_mul, add_zero]
    rfl
  rw [e2] at h1
  -- the band of the window is the third band
  have h2 : β ι (α + κ * ((y + δ) / (2 * δ)), 0) = β 2 (x, t) :=
    h1.trans (Subtype.ext hxt.symm)
  have h3 := (hS.isPicture.isBandFamily.2.2.2.1 ι 2 _ 0 x t (by rw [abs_zero]; exact zero_le_one)
    (abs_le.2 ht) h2).1
  rw [h3] at h1
  exact ⟨_, h1⟩

/-- **The middle curves of the bands inside the tube.**  Let the middle curves of three bands
`β` be the middle curves of the three bands of the bridge triple of half-width `w`, and let `T`
be a map of the tube `Surface.StandardModel.bridgeTube g` which is injective up to the period
`2 / (5 g)` in the height, whose values have a first coordinate less than `x₀ + 1 / (30 g)`,
and which carries the lines `p 1 = -3 / (20 g)`, `p 2 = 0` and `p 1 = 0`, `p 2 = 1 / (5 g)` onto
the middle curves of the first and of the second band.  Then a point of the tube whose image is
a point of a middle curve of one of the three bands lies on one of the two lines. -/
theorem core_mem_tube_lines (hg : 0 < g) {w : ℝ} (hw : 0 < w) (hw' : w ≤ 1 / (100 * g))
    (hcore : ∀ i x, ∃ σ : ℝ, (β i (x, 0) : EuclideanSpace ℝ (Fin 3)) =
      sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g i) (bulge (tripleSide i) (tripleInner g i) (tripleNear g w i))
          (bulge (tripleSide i) (tripleOuter g i) (tripleFar g w i)) (σ, 0), tripleLevel g i))))
    {T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hinj : ∀ p ∈ bridgeTube g, ∀ q ∈ bridgeTube g, T p = T q →
      ∃ k : ℤ, q = p + EuclideanSpace.single 0 (k * (2 / (5 * (g : ℝ)))))
    (hside : ∀ p ∈ bridgeTube g, T p 0 < neckCentre g + 1 / (30 * g))
    (hout : T '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 0) (bulge (tripleSide 0) (tripleInner g 0) (tripleNear g w 0))
          (bulge (tripleSide 0) (tripleOuter g 0) (tripleFar g w 0)) (σ, 0), tripleLevel g 0))))
    (hinn : T '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} =
      range fun σ : ℝ => sheetChart g (boxBend g (1 / 2) 1 (colScale (bridgeFactor g) 1
        (ringBand (tripleCentre g 1) (bulge (tripleSide 1) (tripleInner g 1) (tripleNear g w 1))
          (bulge (tripleSide 1) (tripleOuter g 1) (tripleFar g w 1)) (σ, 0), tripleLevel g 1))))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ bridgeTube g) {i : Fin 3} {t : ℝ}
    (h : (β i (t, 0) : EuclideanSpace ℝ (Fin 3)) = T p) :
    (p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0) ∨ (p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))) := by
  have hgr : (0 : ℝ) < g := Nat.cast_pos.2 hg
  have hρ := holeRadius_pos hg
  have c3 : 1 / (100 * (g : ℝ)) = 3 / 100 * holeRadius g := by unfold holeRadius; field_simp
  rw [c3] at hw'
  -- a point of the tube with the image of a point `q` of the tube has the coordinates of `q`
  have key : ∀ q ∈ bridgeTube g, T q = T p → p 1 = q 1 ∧ p 2 = q 2 := by
    intro q hq hqp
    obtain ⟨k, hk⟩ := hinj q hq p hp hqp
    rw [hk]
    constructor <;> simp
  obtain ⟨σ, hσ⟩ := hcore i t
  rw [h] at hσ
  fin_cases i
  · -- the first band: the line `out`
    have hmem : T p ∈ T '' {p | p 1 = -(3 / (20 * (g : ℝ))) ∧ p 2 = 0} := by
      rw [hout]
      exact ⟨σ, hσ.symm⟩
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hmem
    have hqT : q ∈ bridgeTube g := by
      refine mem_bridgeTube_iff.2 ⟨?_, ?_⟩
      · rw [hq1]
        unfold holeRadius
        have e : 3 / (20 * (g : ℝ)) < 1 / 2 * (1 / (3 * g)) := by
          rw [div_lt_iff₀ (by positivity)]
          field_simp
          norm_num
        linarith
      · rw [hq1]
        have : 0 < 3 / (20 * (g : ℝ)) := by positivity
        linarith
    obtain ⟨e1, e2⟩ := key q hqT hq
    exact Or.inl ⟨e1.trans hq1, e2.trans hq2⟩
  · -- the second band: the line `inn`
    have hmem : T p ∈ T '' {p | p 1 = 0 ∧ p 2 = 1 / (5 * (g : ℝ))} := by
      rw [hinn]
      exact ⟨σ, hσ.symm⟩
    obtain ⟨q, ⟨hq1, hq2⟩, hq⟩ := hmem
    have hqT : q ∈ bridgeTube g := by
      refine mem_bridgeTube_iff.2 ⟨?_, ?_⟩
      · rw [hq1]
        linarith
      · rw [hq1]
        linarith
    obtain ⟨e1, e2⟩ := key q hqT hq
    exact Or.inr ⟨e1.trans hq1, e2.trans hq2⟩
  · -- the third band stays on the far side
    exfalso
    have hlt := hside p hp
    rw [hσ] at hlt
    have hr₁ : 6 / 5 * holeRadius g ≤
        bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w) σ :=
      le_bulge (by rw [abs_neg, abs_one]) (by positivity) (by linarith) σ
    have hr₁₂ : bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w) σ <
        bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w) σ :=
      bulge_lt_bulge (by linarith) (by linarith) σ
    have hmid := ringRadius_mem_Icc
      (r₁ := bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w))
      (r₂ := bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w)) hr₁₂.le
      (t := 0) (by rw [abs_zero]; exact zero_le_one)
    have h3 := side_mul_re_sub_le (g := g) (e := -1) (by rw [abs_neg, abs_one])
      (by positivity : (0 : ℝ) ≤ 7 / 5 * holeRadius g)
      (by linarith : 7 / 5 * holeRadius g ≤ 51 / 20 * holeRadius g + w)
      (by linarith [hmid.1] : (0 : ℝ) ≤ ringRadius
        (bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w))
        (bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w)) (σ, 0)) hmid.2
    have h4 : (ringBand (tripleCentre g 2)
        (bulge (tripleSide 2) (tripleInner g 2) (tripleNear g w 2))
        (bulge (tripleSide 2) (tripleOuter g 2) (tripleFar g w 2)) (σ, 0)).re =
        ((sideCentre g (-1) : ℂ) + (ringRadius
          (bulge (-1) (6 / 5 * holeRadius g) (51 / 20 * holeRadius g - w))
          (bulge (-1) (7 / 5 * holeRadius g) (51 / 20 * holeRadius g + w)) (σ, 0) : ℂ) *
            curve σ).re := rfl
    have h5 : 1 / (30 * (g : ℝ)) = 1 / 10 * holeRadius g := by unfold holeRadius; ring
    have hlt' : (ringBand (tripleCentre g 2)
        (bulge (tripleSide 2) (tripleInner g 2) (tripleNear g w 2))
        (bulge (tripleSide 2) (tripleOuter g 2) (tripleFar g w 2)) (σ, 0)).re <
        neckCentre g + 1 / (30 * g) := hlt
    rw [h4, h5] at hlt'
    unfold sideCentre at h3 hlt'
    linarith

end Surface.StandardModel
